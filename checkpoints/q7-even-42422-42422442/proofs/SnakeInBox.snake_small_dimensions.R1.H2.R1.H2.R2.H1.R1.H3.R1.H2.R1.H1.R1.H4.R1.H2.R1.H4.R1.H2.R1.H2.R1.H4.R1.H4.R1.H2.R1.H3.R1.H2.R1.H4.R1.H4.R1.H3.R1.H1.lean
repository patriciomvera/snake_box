import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s40817 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523849851) (lf 96767761121328) (lf 57349)) (node (lf 8191210140627843104910) (lf 11275624488) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105015911211163) (lf 7084387488397454164012) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777863) (lf 950363986388828202) (lf 1777863) (lf 1777863))) (node (node (lf 40134926082057) (lf 3227913) (lf 936838887815708708) (lf 40134926082057)) (node (lf 57728185999399) (lf 83572547584016) (lf 57728185999399) (lf 57728185999399)) (node (lf 12819325087) (lf 109964048269376) (lf 12819325087) (lf 12819325087)) (node (lf 1810637) (lf 950367286131720252) (lf 1810637) (lf 1810637))) (node (node (lf 10671497359) (lf 3277113) (lf 1062946276330897456) (lf 10671497359)) (node (lf 15906349229) (lf 9297915701458217795608) (lf 15906349229) (lf 15906349229)) (node (lf 99135164195684672269221896) (lf 116007603994632) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274567) (lf 8707601867903835865096) (lf 7047274567) (lf 7047274567))) (node (node (lf 2080579607) (lf 3178861) (lf 2080579607) (lf 2080579607)) (node (lf 12685041829) (lf 105563719991326) (lf 12685041829) (lf 12685041829)) (node (lf 131405532717199) (lf 116009886548010) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135037413930401964) (lf 8781496933888400261134) (lf 1135037413930401964) (lf 1135037413930401964)))) (node (node (node (lf 1138823) (lf 8389566573) (lf 103364830920760) (lf 1138823)) (node (lf 106113677861009) (lf 1008913531397734458) (lf 106113677861009) (lf 106113677861009)) (node (lf 1423205656265465914) (lf 123156845821996) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 5973385241) (lf 116010288349232) (lf 5973385241) (lf 5973385241))) (node (node (lf 110511187435657) (lf 3326229) (lf 8781713118765142343716) (lf 110511187435657)) (node (lf 128104984289447) (lf 9297915697060171284496) (lf 128104984289447) (lf 128104984289447)) (node (lf 4362575929) (lf 9298167925027583557696) (lf 4362575929) (lf 4362575929)) (node (lf 1013431976714764448) (lf 1044957721847988286) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 10035389090457605750792) (lf 3178821) (lf 8707709977384637136946) (lf 10035389090457605750792)) (node (lf 16040583339) (lf 7379562404179991855128) (lf 16040583339) (lf 16040583339)) (node (lf 8560262142083443769540) (lf 950340894765252622) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621353597059760168) (lf 6936777487219280986120) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 31337759285257) (lf 3309941) (lf 31337759285257) (lf 31337759285257)) (node (lf 1499191) (lf 94569274638376) (lf 1499191) (lf 1499191)) (node (lf 53331750395921) (lf 134155385176180) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911055) (lf 8781388850795878055956) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1122437) (lf 8523800687) (lf 936856485370658884) (lf 1122437)) (node (lf 10773348923200854310916) (lf 13423108168) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559213) (lf 113261912113206) (lf 12953559213) (lf 12953559213)) (node (lf 680011) (lf 1098994319367241776) (lf 680011) (lf 680011))) (node (node (lf 10403045515) (lf 3309861) (lf 9002857875967457067046) (lf 10403045515)) (node (lf 90068884532266470469812234) (lf 7822284257551779889168) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1663171) (lf 9372081008709192351820) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1071984269629177960) (lf 1925351) (lf 1925351))) (node (node (lf 97317584773257) (lf 3359055) (lf 8781505966376422457404) (lf 97317584773257)) (node (lf 35737416572945) (lf 9298167903037351002136) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535388921925) (lf 1004417075643023374) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960523) (lf 7674728314962298044424) (lf 7449960523) (lf 7449960523))) (node (node (lf 1302683) (lf 878304191582781456) (lf 1302683) (lf 1302683)) (node (lf 1107989974220161190) (lf 7379562412976084877352) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1008921229322158224) (lf 1062965521542905892) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13724936101522781798484) (lf 765702107344224292) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 10134560903) (lf 211114554818624) (lf 765702100364902436) (lf 10134560903)) (node (lf 15503532199) (lf 1135023667417153620) (lf 15503532199) (lf 15503532199)) (node (lf 69823216705567) (lf 9298059835337991585850) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056347) (lf 122608163455032) (lf 2056347) (lf 2056347))) (node (node (lf 1679533) (lf 3244337) (lf 7231970447087142141994) (lf 1679533)) (node (lf 59926672416805) (lf 9371954874934276915216) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670172895966150788) (lf 122606955683882) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 792721504474628104) (lf 7315693605) (lf 7315693605))) (node (node (lf 1243006692703223812) (lf 3375457) (lf 8707800059272789360708) (lf 1243006692703223812)) (node (lf 864788446778294416) (lf 94568603549726) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 15906513101) (lf 116008409301012) (lf 15906513101) (lf 15906513101)) (node (lf 13429788191944845590604) (lf 1098966279539032078) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1810593) (lf 1135014318682636312) (lf 1810593) (lf 1810593)) (node (lf 34638710399003) (lf 113260972589096) (lf 34638710399003) (lf 34638710399003)) (node (lf 134704470204565) (lf 950373881725190182) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089207) (lf 846768000148668454) (lf 2089207) (lf 2089207))))) (node (node (node (node (lf 548869) (lf 17114833147) (lf 936845490254381104) (lf 548869)) (node (lf 10805829777) (lf 1008913530458210348) (lf 10805829777) (lf 10805829777)) (node (lf 7010609527555859234970) (lf 105564659515436) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023635) (lf 950373881993625642) (lf 2023635) (lf 2023635))) (node (node (lf 79791760605869319544422404) (lf 3162383) (lf 7231970443788607258660) (lf 79791760605869319544422404)) (node (lf 57727649128485) (lf 6862900443329807499280) (lf 57727649128485) (lf 57727649128485)) (node (lf 17114325175) (lf 112163071557696) (lf 17114325175) (lf 17114325175)) (node (lf 778319) (lf 1044951124644003900) (lf 778319) (lf 778319))) (node (node (lf 13892706443) (lf 3178813) (lf 8560136023695180660784) (lf 13892706443)) (node (lf 11879669903) (lf 7822194189957278826520) (lf 11879669903) (lf 11879669903)) (node (lf 128107132035271) (lf 1004407179635572744) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 7674593206973476683784) (lf 6912794663) (lf 6912794663))) (node (node (lf 3691241495) (lf 3342701) (lf 3691241495) (lf 3691241495)) (node (lf 16443138213) (lf 9371873817837565493278) (lf 16443138213) (lf 16443138213)) (node (lf 8781650092566125297806) (lf 122607493185586) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438324303) (lf 747685509006147604) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 1204363) (lf 68727329366077) (lf 127554087092280) (lf 1204363)) (node (lf 319523) (lf 1144021520219095098) (lf 319523) (lf 319523)) (node (lf 106115557187757) (lf 7379535399074901999670) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101272277) (lf 846773493344731184) (lf 15101272277) (lf 15101272277))) (node (node (lf 7379382255801213173892) (lf 3473689) (lf 6936768496512700645414) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 94567664025616) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115691323553) (lf 8265069196502723313736) (lf 106115691323553) (lf 106115691323553)) (node (lf 876645) (lf 1099000917376532542) (lf 876645) (lf 876645))) (node (node (lf 11879456911) (lf 3293509) (lf 936852081955274808) (lf 11879456911)) (node (lf 16040386703) (lf 9298023787849274884120) (lf 16040386703) (lf 16040386703)) (node (lf 8560262142083443769480) (lf 950352989393338382) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621353596925313064) (lf 936823494652919816) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 10330573028832560988168) (lf 3187075) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 34638307680295) (lf 7600878305864728363048) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085573325) (lf 950356289404665892) (lf 123709085573325) (lf 123709085573325)) (node (lf 7852679219) (lf 8707628896098669903892) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1220741) (lf 140204578889967) (lf 1098992669026058320) (lf 1220741)) (node (lf 15369314469) (lf 1008918479804039244) (lf 15369314469) (lf 15369314469)) (node (lf 16980091053) (lf 9298167919530025418806) (lf 16980091053) (lf 16980091053)) (node (lf 1810643) (lf 950362887414054962) (lf 1810643) (lf 1810643))) (node (node (lf 1187979) (lf 3227943) (lf 6936768498711723900970) (lf 1187979)) (node (lf 15772000427) (lf 9371810759746200797200) (lf 15772000427) (lf 15772000427)) (node (lf 97926681079912863791333380) (lf 9371954909019137376334) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 1099008065611399276) (lf 1925315) (lf 1925315))) (node (node (lf 7674638256168252850312) (lf 3539279) (lf 8781532987974186729532) (lf 7674638256168252850312)) (node (lf 1369129474381414416) (lf 6346436652957855711262) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 100344827939109294114947140) (lf 1062972117136277518) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 9002947931467330224136) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671579283) (lf 10939924496) (lf 10671579283) (lf 10671579283)) (node (lf 9076653868811560468630) (lf 105564391079976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1745107) (lf 950352991003951142) (lf 1745107) (lf 1745107)) (node (lf 2007283) (lf 846766900637040676) (lf 2007283) (lf 2007283)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 8560054952304818077732) (lf 11208351879)) (node (lf 15503646887) (lf 1144037463741677664) (lf 15503646887) (lf 15503646887)) (node (lf 11732696719620923932702) (lf 9371873833230728282170) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 8389402717) (lf 122608700391480) (lf 8389402717) (lf 8389402717))) (node (node (lf 43431850270731) (lf 3162419) (lf 8781496949281563050026) (lf 43431850270731)) (node (lf 130304007577771) (lf 6198817661073102192664) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893181639) (lf 1004384089891045384) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 936836692550746120) (lf 15906709733) (lf 15906709733))) (node (node (lf 1243039678253408260) (lf 3490145) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 11289920815357227327522) (lf 7600878300367170224158) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8707854109071898132676) (lf 1004410478975811604) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824868412175078228012) (lf 6936723447322287325198) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 990895282853200020) (lf 819741998096760862) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 67624059232299) (lf 9298113868637915480104) (lf 67624059232299) (lf 67624059232299)) (node (lf 9002984002601856041108) (lf 1062965521677123622) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880247) (lf 1098969579281874982) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 548875) (lf 17114816755) (lf 1098975076840013872) (lf 548875)) (node (lf 106113677910161) (lf 878307492667850806) (lf 106113677910161) (lf 106113677910161)) (node (lf 9224218816401005428890) (lf 109962706092076) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826967) (lf 1062965521945559082) (lf 1826967) (lf 1826967))) (node (node (lf 92918464454791) (lf 3457297) (lf 8781496945983028166692) (lf 92918464454791)) (node (lf 31339370061833) (lf 6715371526736136437776) (lf 31339370061833) (lf 31339370061833)) (node (lf 1581121) (lf 113262583201856) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 1062952873400983612) (lf 1827023) (lf 1827023))) (node (node (lf 7600770206283894702214) (lf 3211583) (lf 8707718983484380266544) (lf 7600770206283894702214)) (node (lf 16040468647) (lf 7527091320773662916632) (lf 16040468647) (lf 16040468647)) (node (lf 128107132035269) (lf 936823495659749384) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 6936741458422261956616) (lf 15638257831) (lf 15638257831))) (node (node (lf 12282175639) (lf 3285391) (lf 12282175639) (lf 12282175639)) (node (lf 16443220117) (lf 9371954882630858309662) (lf 16443220117) (lf 16443220117)) (node (lf 44535523156041) (lf 122608298491966) (lf 44535523156041) (lf 44535523156041)) (node (lf 1648378493627318350) (lf 87970862792724) (lf 1648378493627318350) (lf 1648378493627318350)))) (node (node (node (lf 7158066364012550996100) (lf 139104664527037) (lf 882808891795603516) (lf 7158066364012550996100)) (node (lf 1368227) (lf 1008911880586788928) (lf 1368227) (lf 1368227)) (node (lf 1548475) (lf 9297996782744185028662) (lf 1548475) (lf 1548475)) (node (lf 15101272265) (lf 1004410480854859824) (lf 15101272265) (lf 15101272265))) (node (node (lf 1138699) (lf 3440927) (lf 1044926379994841126) (lf 1138699)) (node (lf 8560081976655523119240) (lf 9371765723749927010320) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 869299194305052832) (lf 138551887888456) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 942187) (lf 1062972120760156228) (lf 942187) (lf 942187))) (node (node (lf 114908697059465) (lf 3408201) (lf 1062953972912341048) (lf 114908697059465)) (node (lf 1071953479747289230) (lf 109961363914776) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 7181295691) (lf 950357387439915022) (lf 7181295691) (lf 7181295691)) (node (lf 15638241481) (lf 7231970428395444469768) (lf 15638241481) (lf 15638241481))) (node (node (lf 720660063086346376) (lf 3359103) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015642841255) (lf 7084387486198430908456) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085573265) (lf 950362886474530852) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846348531) (lf 846758097833099284) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 13221666949) (lf 1148555360443547838) (lf 1099009161700474990) (lf 13221666949)) (node (lf 1368103) (lf 1144026468625399884) (lf 1368103) (lf 1368103)) (node (lf 35738356244535) (lf 7379562422871689527354) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827019) (lf 950373882530496562) (lf 1827019) (lf 1827019))) (node (node (lf 13758734475) (lf 3162411) (lf 9002803834970951778346) (lf 13758734475)) (node (lf 1417261) (lf 9371846788543219826704) (lf 1417261) (lf 1417261)) (node (lf 125907840344261) (lf 9298167936022699835476) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 6936615357632695353352) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3422724115) (lf 3473749) (lf 9002947960054632546364) (lf 3422724115)) (node (lf 12953460909) (lf 7379454321087469649950) (lf 12953460909) (lf 12953460909)) (node (lf 12249124504285802504260) (lf 1004392886789505044) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16040943819) (lf 738678309348737038) (lf 16040943819) (lf 16040943819))) (node (node (lf 12550627467) (lf 1144021517400522768) (lf 12550627467) (lf 12550627467)) (node (lf 35737953443865) (lf 8265042157312772997160) (lf 35737953443865) (lf 35737953443865)) (node (lf 1744981) (lf 950357389050527782) (lf 1744981) (lf 1744981)) (node (lf 2072821) (lf 1044925284241702948) (lf 2072821) (lf 2072821)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7010555471708161441828) (lf 7305658333200028598407)) (node (lf 26940786663461) (lf 17046986878) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200686117051) (lf 123157785346106) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101305045) (lf 127558314950712) (lf 15101305045) (lf 15101305045))) (node (node (lf 43432789794823) (lf 3309875) (lf 8707800044979138199594) (lf 43432789794823)) (node (lf 15906218155) (lf 86871619387416) (lf 15906218155) (lf 15906218155)) (node (lf 13893165191) (lf 1004392885984198664) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 6125057697579801018376) (lf 16443613413) (lf 16443613413))) (node (node (lf 10268876933) (lf 3195235) (lf 10268876933) (lf 10268876933)) (node (lf 12550856883) (lf 7379535385880762466334) (lf 12550856883) (lf 12550856883)) (node (lf 61028197556295) (lf 1062965520469164052) (lf 61028197556295) (lf 61028197556295)) (node (lf 130307900154029) (lf 846754799298215950) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10551960982613777399822) (lf 900827138461597726) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 94905178124558541550600218) (lf 9371954888128416448552) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 729111) (lf 1099000915765919782) (lf 729111) (lf 729111)) (node (lf 16443580633) (lf 846770199171924010) (lf 16443580633) (lf 16443580633))))) (node (node (node (node (lf 1138821) (lf 16846250171) (lf 936846589766008882) (lf 1138821)) (node (lf 15100813465) (lf 1144014371850010678) (lf 15100813465) (lf 15100813465)) (node (lf 68723570860077) (lf 9371873825534146887724) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076798002143725928598) (lf 1098994318964588586) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 110512261111943) (lf 3195157) (lf 8707800041680603316260) (lf 110512261111943)) (node (lf 97318121824421) (lf 7600815242275805528080) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356228145) (lf 116561118134336) (lf 35738356228145) (lf 35738356228145)) (node (lf 12986944728738600517712) (lf 1098994320172548156) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 44533509398543) (lf 3375425) (lf 8707908134668730171440) (lf 44533509398543)) (node (lf 12819194023) (lf 7379535382582227583000) (lf 12819194023) (lf 12819194023)) (node (lf 128107668971721) (lf 1062972116733624328) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 7231916385199915925512) (lf 15503777959) (lf 15503777959))) (node (node (lf 12282224791) (lf 3178869) (lf 12282224791) (lf 12282224791)) (node (lf 134153036513428) (lf 6715389554328785485864) (lf 134153036513428) (lf 134153036513428)) (node (lf 44535523123217) (lf 129756533358700) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114718443) (lf 1044923084413141012) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 4630585349) (lf 9335178535360133824700) (lf 1071960076145508412) (lf 4630585349)) (node (lf 10773096719422698307588) (lf 1135012670153392192) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 16980091067) (lf 9371810780636921724982) (lf 16980091067) (lf 16980091067)) (node (lf 14564270233) (lf 1044957720908464176) (lf 14564270233) (lf 14564270233))) (node (node (lf 1171595) (lf 3178789) (lf 7674692302657953431590) (lf 1171595)) (node (lf 1400875) (lf 9297996761853464100880) (lf 1400875) (lf 1400875)) (node (lf 581699) (lf 116561923440716) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 1071979320820219984) (lf 1925349) (lf 1925349))) (node (node (lf 14026940553) (lf 3375437) (lf 7231979464182001549372) (lf 14026940553)) (node (lf 1450033) (lf 113259898847256) (lf 1450033) (lf 1450033)) (node (lf 15772278987) (lf 1004406080526581774) (lf 15772278987) (lf 15772278987)) (node (lf 1049465172316979368) (lf 8781496930589865377800) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 972865490711134344) (lf 3539327) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 135801968418983) (lf 8264979106917989695528) (lf 135801968418983) (lf 135801968418983)) (node (lf 1008921229322191048) (lf 1004410480049553444) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007157) (lf 8560136008302017871892) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2617319431) (lf 8523849825) (lf 6936723459416915230756) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 1135020368882270286) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823350956087) (lf 105565599039546) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056403) (lf 1071979318806954034) (lf 2056403) (lf 2056403))) (node (node (lf 1679505) (lf 3309867) (lf 855777391849963562) (lf 1679505)) (node (lf 33538124898341) (lf 9298086833846011674640) (lf 33538124898341) (lf 33538124898341)) (node (lf 8412670172896167502018) (lf 138553498501216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 7674512142180183867400) (lf 7047258181) (lf 7047258181))) (node (node (lf 7748434236364146507923) (lf 3359067) (lf 8781713131959281877052) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 92369580261406) (lf 12953460881) (lf 12953460881)) (node (lf 15906480331) (lf 1004396185324437524) (lf 15906480331) (lf 15906480331)) (node (lf 9224444023324234301610) (lf 846764700405825550) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1548443) (lf 10200834072) (lf 1548443) (lf 1548443)) (node (lf 1405158271937216536) (lf 112161460944936) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 102762089264516544363790356) (lf 1004406082137194534) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980549845) (lf 765703206855852070) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 40133852209157) (lf 3350935) (lf 9002803831672416895012) (lf 40133852209157)) (node (lf 31339370061863) (lf 6862873421732043227152) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953575583) (lf 139650460008506) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 134154579509304) (lf 14832804045) (lf 14832804045))) (node (node (lf 9961593097067841052678) (lf 3506487) (lf 6936777509209513541680) (lf 9961593097067841052678)) (node (lf 130304812916909) (lf 7084306412609045069848) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120437257) (lf 1004396184519131144) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 6936714436824497684488) (lf 16443547813) (lf 16443547813))) (node (node (lf 1220741) (lf 3228009) (lf 1220741) (lf 1220741)) (node (lf 16308986035) (lf 7527136360068471586846) (lf 16308986035) (lf 16308986035)) (node (lf 100949364644900102929432590) (lf 116009483894820) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127393965) (lf 7231970431693979353102) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 105014166282395) (lf 1135014319085289502) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399648939) (lf 7084369473998944649260) (lf 103916399648939) (lf 103916399648939)) (node (lf 974871) (lf 116009885696042) (lf 974871) (lf 974871)) (node (lf 135256306680024) (lf 1062942981286101034) (lf 135256306680024) (lf 135256306680024)))))) (node (node (node (node (node (lf 90117) (lf 8389615675) (lf 846773497706807344) (lf 90117)) (node (lf 8191210140627843072142) (lf 13087604776) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 138001528610987) (lf 7822257251347178405932) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023641) (lf 1004407181917274154) (lf 2023641) (lf 2023641))) (node (node (lf 79790579942186610048679940) (lf 3260681) (lf 1044925280483213348) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 9297843639466133225488) (lf 57727112241161) (lf 57727112241161)) (node (lf 17114325179) (lf 9298059838636526469184) (lf 17114325179) (lf 17114325179)) (node (lf 2072797) (lf 1004410481660166204) (lf 2072797) (lf 2072797))) (node (node (lf 13892722831) (lf 3309881) (lf 7010609521500759752752) (lf 13892722831)) (node (lf 8707709976289488486564) (lf 9371702677753190219800) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99135754527527676485877768) (lf 122604673761288) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 8781388844198808289288) (lf 7047274535) (lf 7047274535))) (node (node (lf 3691192343) (lf 3195245) (lf 3691192343) (lf 3691192343)) (node (lf 12685041813) (lf 9298023791147809767454) (lf 12685041813) (lf 12685041813)) (node (lf 131405532684431) (lf 122606956314666) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298226494919463764140) (lf 9002857862773317533710) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 1204359) (lf 8389566525) (lf 104464342564920) (lf 1204359)) (node (lf 123708011454617) (lf 12483584058) (lf 123708011454617) (lf 123708011454617)) (node (lf 1423205656064114732) (lf 138550008840236) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 6510288969) (lf 122607358115888) (lf 6510288969) (lf 6510288969))) (node (node (lf 110512261177481) (lf 3375385) (lf 9003074047650059616292) (lf 110512261177481)) (node (lf 128104447402121) (lf 9371702673355143708688) (lf 128104447402121) (lf 128104447402121)) (node (lf 4362575921) (lf 138551351017536) (lf 4362575921) (lf 4362575921)) (node (lf 1013431976714698912) (lf 1062965523287736382) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1225023082331250696) (lf 3195205) (lf 8707718984583891894322) (lf 1225023082331250696)) (node (lf 16040419471) (lf 7822284261949826400280) (lf 16040419471) (lf 16040419471)) (node (lf 7969930299079227113608) (lf 122606285078542) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282128667113555558440) (lf 7674647250169005228040) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10330573011789929414664) (lf 3342709) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638441930803) (lf 6863008542915004121128) (lf 34638441930803) (lf 34638441930803)) (node (lf 53331750363153) (lf 1004393987374891044) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718415) (lf 6936723450620822208532) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 10000343173) (lf 8523735103) (lf 1062957274937262148) (lf 10000343173)) (node (lf 11611218085) (lf 13423370312) (lf 11611218085) (lf 11611218085)) (node (lf 139101174472877) (lf 9371873831031705026614) (lf 139101174472877) (lf 139101174472877)) (node (lf 614427) (lf 1099000916437008432) (lf 614427) (lf 614427))) (node (node (lf 11476787339) (lf 3326245) (lf 7674728331454972461094) (lf 11476787339)) (node (lf 10994736881380117200906) (lf 8265006115321614434320) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1613893) (lf 116562057658446) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 1099005866588143720) (lf 1892547) (lf 1892547))) (node (node (lf 114909770817673) (lf 3408207) (lf 7674728343549600366652) (lf 114909770817673)) (node (lf 11215908654132547092496) (lf 138548666662936) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 59928551710789) (lf 1044951121556996110) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960491) (lf 8560226073697495678984) (lf 7449960491) (lf 7449960491))) (node (node (lf 1269907) (lf 878307490117713936) (lf 1269907) (lf 1269907)) (node (lf 1107989974220161174) (lf 7527136365566029725736) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1008921229187940496) (lf 1062972118612672548) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1675407238955302996) (lf 792723705108496420) (lf 1675407238955302996) (lf 1675407238955302996)))) (node (node (node (lf 11208302727) (lf 3162371) (lf 6936741473815424745508) (lf 11208302727)) (node (lf 100616656707719) (lf 15033720928) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823216672799) (lf 9371846811632964010042) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224371956932425629850) (lf 116011227922488) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 918828891648376964) (lf 3260721) (lf 7674692304856976687146) (lf 918828891648376964)) (node (lf 59927477755949) (lf 138548129792016) (lf 59927477755949) (lf 59927477755949)) (node (lf 1630279) (lf 122607358337072) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 801728703729385480) (lf 7852564549) (lf 7852564549))) (node (node (lf 1243039678253408274) (lf 3408225) (lf 9003056057440805912656) (lf 1243039678253408274)) (node (lf 1466419) (lf 9371720695450234617886) (lf 1466419) (lf 1466419)) (node (lf 14832738501) (lf 122605479067668) (lf 14832738501) (lf 14832738501)) (node (lf 13429788191944845590572) (lf 6272631653468280750094) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1548437) (lf 1144021517937393688) (lf 1548437) (lf 1548437)) (node (lf 67624193466427) (lf 9298086847040151207976) (lf 67624193466427) (lf 67624193466427)) (node (lf 9003002018649834406084) (lf 1004417077253636134) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023655) (lf 882796797167697958) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 90119) (lf 16980599027) (lf 1044931881311469616) (lf 90119)) (node (lf 12953329823) (lf 11544059948) (lf 12953329823) (lf 12953329823)) (node (lf 9224227824150620029098) (lf 9371810775139363586092) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728663) (lf 1004417077522071594) (lf 1728663) (lf 1728663))) (node (node (lf 79791760605869320014209030) (lf 3293455) (lf 7674692301558441803812) (lf 79791760605869320014209030)) (node (lf 31338833158153) (lf 7084261372214724771856) (lf 31338833158153) (lf 31338833158153)) (node (lf 140200551833759) (lf 9298077853035035983936) (lf 140200551833759) (lf 140200551833759)) (node (lf 1040479) (lf 1044957721713770556) (lf 1040479) (lf 1040479))) (node (node (lf 10671480967) (lf 3244349) (lf 8707709976285125509168) (lf 10671480967)) (node (lf 16040468651) (lf 8264916047727113371672) (lf 16040468651) (lf 16040468651)) (node (lf 114912455614601) (lf 950367282642059272) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 8560036922513145774088) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268893331) (lf 3162479) (lf 10268893331) (lf 10268893331)) (node (lf 16443138197) (lf 9371900839435329765406) (lf 16443138197) (lf 16443138197)) (node (lf 8781650092566125265038) (lf 14966587448) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438291535) (lf 765699907515662356) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 1335435) (lf 114852565098911132447113276) (lf 129753110380600) (lf 1335435)) (node (lf 352291) (lf 918841539252813888) (lf 352291) (lf 352291)) (node (lf 12953559227) (lf 7600896327959819272246) (lf 12953559227) (lf 12953559227)) (node (lf 14564368585) (lf 1004406082808283184) (lf 14564368585) (lf 14564368585))) (node (node (lf 7379454313395251101828) (lf 3490073) (lf 8560081975002093977638) (lf 7379454313395251101828)) (node (lf 128104984289417) (lf 9371720687753653223440) (lf 128104984289417) (lf 128104984289417)) (node (lf 869299194305052832) (lf 113263120072776) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 942181) (lf 950373883738456132) (lf 942181) (lf 942181))) (node (node (lf 14026940559) (lf 3342661) (lf 1044938474622779448) (lf 14026940559)) (node (lf 16040583311) (lf 9371810764144247308312) (lf 16040583311) (lf 16040583311)) (node (lf 8560262142083443753096) (lf 1004396184921784334) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257865) (lf 1044909887320424456) (lf 15638257865) (lf 15638257865))) (node (node (lf 88520954929289) (lf 3219847) (lf 88520954929289) (lf 88520954929289)) (node (lf 65425170161703) (lf 100066832859176) (lf 65425170161703) (lf 65425170161703)) (node (lf 114912858316945) (lf 1004399484933111844) (lf 114912858316945) (lf 114912858316945)) (node (lf 111830139851395719213236274) (lf 8781415872393642328084) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1351813) (lf 140204578824383) (lf 1062977066146562152) (lf 1351813)) (node (lf 11611185285) (lf 13691543628) (lf 11611185285) (lf 11611185285)) (node (lf 2072765) (lf 9371954895824997842998) (lf 2072765) (lf 2072765)) (node (lf 1810635) (lf 1004406082942500914) (lf 1810635) (lf 1810635))) (node (node (lf 11611021451) (lf 3260711) (lf 7674638261661448142890) (lf 11611021451)) (node (lf 12550758539) (lf 7822320286348798918672) (lf 12550758539) (lf 12550758539)) (node (lf 97926681115941660810297348) (lf 138552290541646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 1099008066416705644) (lf 1925283) (lf 1925283))) (node (node (lf 1204243) (lf 3244369) (lf 8560226102284798001212) (lf 1204243)) (node (lf 1369129474381381648) (lf 6715371534432717832222) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 12249052440094493458500) (lf 1071979316391034894) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15906726091) (lf 9003074032256896827400) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671579275) (lf 13087408144) (lf 10671579275) (lf 10671579275)) (node (lf 35737953558569) (lf 9298023796645367906344) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728707) (lf 1004396186532397094) (lf 1728707) (lf 1728707)) (node (lf 139104664576213) (lf 855774099891798052) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13355835527) (lf 3227907) (lf 8707628904894762926116) (lf 13355835527)) (node (lf 15503515783) (lf 16912769148) (lf 15503515783) (lf 15503515783)) (node (lf 106115691405495) (lf 116560715481146) (lf 106115691405495) (lf 106115691405495)) (node (lf 6241820749) (lf 116012436029496) (lf 6241820749) (lf 6241820749))) (node (node (lf 17043571204103) (lf 3195187) (lf 9002857878166480322602) (lf 17043571204103)) (node (lf 11611234469) (lf 6862900447727854010392) (lf 11611234469) (lf 11611234469)) (node (lf 15503794375) (lf 116009215262728) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 1044923083607834632) (lf 16443580645) (lf 16443580645))) (node (node (lf 10268876947) (lf 3514795) (lf 10268876947) (lf 10268876947)) (node (lf 11289920813158002606098) (lf 100066161770526) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1695823) (lf 1004417076045676564) (lf 1695823) (lf 1695823)) (node (lf 13429788191944442740780) (lf 6936741461720796839950) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1302559) (lf 878301993499017246) (lf 1302559) (lf 1302559)) (node (lf 34638576115755) (lf 9371900844932887904296) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003002017000365523092) (lf 1062972118746890278) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783975) (lf 792727003643379754) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 548883) (lf 17114816747) (lf 97867272749106) (lf 548883)) (node (lf 123708011454623) (lf 1008913531129298998) (lf 123708011454623) (lf 123708011454623)) (node (lf 1548349) (lf 112161729380396) (lf 1548349) (lf 1548349)) (node (lf 2023623) (lf 1062972119015325738) (lf 2023623) (lf 2023623))) (node (node (lf 110510650499207) (lf 3490065) (lf 9002857874867945439268) (lf 110510650499207)) (node (lf 57728186064937) (lf 6862945479326081286160) (lf 57728186064937) (lf 57728186064937)) (node (lf 35738356260921) (lf 9298086860234290741312) (lf 35738356260921) (lf 35738356260921)) (node (lf 2089183) (lf 1062972120223285308) (lf 2089183) (lf 2089183))) (node (node (lf 1187857) (lf 3244351) (lf 7674728336952530599984) (lf 1187857)) (node (lf 12819243151) (lf 100065759117336) (lf 12819243151) (lf 12819243151)) (node (lf 114912455598217) (lf 1004417075240370184) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 7674611221371986198536) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671546515) (lf 3342703) (lf 10671546515) (lf 10671546515)) (node (lf 16443023509) (lf 138549069316126) (lf 16443023509) (lf 16443023509)) (node (lf 53331750412365) (lf 116011631378500) (lf 53331750412365) (lf 53331750412365)) (node (lf 1648386740300103758) (lf 846764700808478740) (lf 1648386740300103758) (lf 1648386740300103758)))) (node (node (node (lf 1089541) (lf 1139548161054703804) (lf 936852087324147772) (lf 1089541)) (node (lf 1400995) (lf 1008913531800387648) (lf 1400995) (lf 1400995)) (node (lf 16980091067) (lf 9371783759039157452854) (lf 16980091067) (lf 16980091067)) (node (lf 1843417) (lf 950373882396278832) (lf 1843417) (lf 1843417))) (node (node (lf 2885804043) (lf 3473695) (lf 1062940778772758566) (lf 2885804043)) (node (lf 1044928033423917192) (lf 7379535378184181071888) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 106115624206496) (lf 139651399532616) (lf 106115624206496) (lf 106115624206496)) (node (lf 876611) (lf 1098994320709419076) (lf 876611) (lf 876611))) (node (node (lf 97317584773263) (lf 3424585) (lf 936856480001851448) (lf 97317584773263)) (node (lf 1071961176731369614) (lf 9371846792941266337816) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 99740291179273090748661770) (lf 116008006647822) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638241449) (lf 7674692286165279014920) (lf 15638241449) (lf 15638241449))) (node (node (lf 7969714099905612644488) (lf 3383707) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015642841239) (lf 7379535391378320605224) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085556937) (lf 1004406082002976804) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577880243) (lf 936830091722686484) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221798021) (lf 1148555359906676926) (lf 6272640672762163413028) (lf 13221798021)) (node (lf 10846928731713944436742) (lf 13825761358) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 35738356244511) (lf 7600923351756606799930) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056415) (lf 1044951123972915250) (lf 2056415) (lf 2056415))) (node (node (lf 1187973) (lf 3195179) (lf 6936777505910978658346) (lf 1187973)) (node (lf 26941055131685) (lf 112159850332176) (lf 26941055131685) (lf 26941055131685)) (node (lf 125908377215173) (lf 138552693194836) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 7674485120582419595272) (lf 1876069) (lf 1876069))) (node (node (lf 10134659219) (lf 3359063) (lf 8707908141265799938108) (lf 10134659219)) (node (lf 11879686289) (lf 7527028273677414498334) (lf 11879686289) (lf 11879686289)) (node (lf 130306155323595) (lf 950350790772703252) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 747685508603494414) (lf 16040943787) (lf 16040943787))) (node (node (lf 1319067) (lf 878288798956634136) (lf 1319067) (lf 1319067)) (node (lf 11511056563710617518104) (lf 109962437656616) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 64327672045589) (lf 116009617260582) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443547861) (lf 1062939682751217700) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1122313) (lf 3293443) (lf 7674638258362913259556) (lf 1122313)) (node (lf 31338833174565) (lf 17046683715) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575607) (lf 9298167921729048674362) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 129756532932664) (lf 15101305037) (lf 15101305037))) (node (node (lf 9961376916589078724614) (lf 3326259) (lf 8707908131370195288106) (lf 9961376916589078724614)) (node (lf 11879686309) (lf 9371657641756916432920) (lf 11879686309) (lf 11879686309)) (node (lf 1646665) (lf 950350789967396872) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 6272631650169745866760) (lf 15906676933) (lf 15906676933))) (node (node (lf 1253525) (lf 3228003) (lf 1253525) (lf 1253525)) (node (lf 12282388627) (lf 102265185058846) (lf 12282388627) (lf 12282388627)) (node (lf 61028197556239) (lf 1062972117538930708) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127590605) (lf 855761998687174670) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10551960982613777367054) (lf 1008913529518686238) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 94905178115550791936065562) (lf 138549740404776) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 680007) (lf 950356289807319082) (lf 680007) (lf 680007)) (node (lf 135256306680024) (lf 882798996190953514) (lf 135256306680024) (lf 135256306680024))))) (node (node (node (node (lf 1204357) (lf 9372081034555501134010) (lf 1044932980823097394) (lf 1204357)) (node (lf 12953329809) (lf 1144021519950659638) (lf 12953329809) (lf 12953329809)) (node (lf 68723839311917) (lf 8265096202707324796972) (lf 68723839311917) (lf 68723839311917)) (node (lf 1777753) (lf 1099000916034355242) (lf 1777753) (lf 1777753))) (node (node (lf 84122371432581) (lf 3227925) (lf 8781587017975575740452) (lf 84122371432581)) (node (lf 92919941079177) (lf 7822176171160722800656) (lf 92919941079177) (lf 92919941079177)) (node (lf 4362592313) (lf 9298113881832055013440) (lf 4362592313) (lf 4362592313)) (node (lf 123709622460577) (lf 1099000917242314812) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 44533509398537) (lf 3440961) (lf 9003074054247129382960) (lf 44533509398537)) (node (lf 11476983951) (lf 8264979098121896673304) (lf 11476983951) (lf 11476983951)) (node (lf 119311039013001) (lf 1071979315988381704) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266164902) (lf 7674638242969750470664) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12282159239) (lf 3195253) (lf 12282159239) (lf 12282159239)) (node (lf 134152365310100) (lf 6862963506918730334248) (lf 134152365310100) (lf 134152365310100)) (node (lf 53331750412305) (lf 129757338665068) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943823) (lf 1062937482922655764) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 2483200005) (lf 1139544861982818492) (lf 1098981673909780540) (lf 2483200005)) (node (lf 10773348923201055662114) (lf 1135014321366990912) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12953559213) (lf 109963377180726) (lf 12953559213) (lf 12953559213)) (node (lf 1777817) (lf 1062965522348212272) (lf 1777817) (lf 1777817))) (node (node (lf 1269899) (lf 3195173) (lf 8560136018197622521894) (lf 1269899)) (node (lf 10994520700901422022666) (lf 9371783738148436525072) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 614467) (lf 123158993305676) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 1098994321514725456) (lf 1990885) (lf 1990885))) (node (node (lf 11879587985) (lf 3391821) (lf 7674701321951836094524) (lf 11879587985)) (node (lf 35737416605737) (lf 116558433779736) (lf 35737416605737) (lf 35737416605737)) (node (lf 13893197963) (lf 1004407180038225934) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 9002857859474782650376) (lf 1925227) (lf 1925227))) (node (node (lf 972865490711117960) (lf 3342721) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015642742935) (lf 102265856147496) (lf 105015642742935) (lf 105015642742935)) (node (lf 8265082710607389065360) (lf 950373881590972452) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 68727329415253) (lf 8707709960891962720276) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 2617368583) (lf 8523849793) (lf 8560036937906308562980) (lf 2617368583)) (node (lf 10847144912192639614982) (lf 1008922877850550356) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 69823350956063) (lf 9298023806540972556346) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728667) (lf 103359663538232) (lf 1728667) (lf 1728667))) (node (node (lf 13758734481) (lf 3326251) (lf 936842186350592042) (lf 13758734481)) (node (lf 59926403964965) (lf 116557896908816) (lf 59926403964965) (lf 59926403964965)) (node (lf 7822338331541218279556) (lf 139653010145376) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 738678308946083848) (lf 7047258149) (lf 7047258149))) (node (node (lf 1220629) (lf 3391835) (lf 9003074060844199149628) (lf 1220629)) (node (lf 106114751766697) (lf 9297915704756752678942) (lf 106114751766697) (lf 106114751766697)) (node (lf 130306155323589) (lf 950356288330924052) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 855771899660582926) (lf 1941613) (lf 1941613))) (node (node (lf 1319061) (lf 10939990040) (lf 1319061) (lf 1319061)) (node (lf 1531963) (lf 9298077839840896450600) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400632852) (lf 1004407181648838694) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 792724804620124198) (lf 2023543) (lf 2023543)))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 6936777502612443775012) (lf 22541666230281)) (node (lf 26940786663433) (lf 7084234350616960499728) (lf 26940786663433) (lf 26940786663433)) (node (lf 17114341567) (lf 9372080998813587701818) (lf 17114341567) (lf 17114341567)) (node (lf 16980353237) (lf 134155384815672) (lf 16980353237) (lf 16980353237))) (node (node (lf 87420906365067) (lf 3178809) (lf 846773490995888176) (lf 87420906365067)) (node (lf 15906250925) (lf 7822176175558769311768) (lf 15906250925) (lf 15906250925)) (node (lf 48933166948361) (lf 950356287525617672) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 7010501413119470108680) (lf 15369543845) (lf 15369543845))) (node (node (lf 14295408773) (lf 3260777) (lf 14295408773) (lf 14295408773)) (node (lf 16308920467) (lf 7600923336363444011038) (lf 16308920467) (lf 16308920467)) (node (lf 131405666967755) (lf 90170691674148) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135037413930598604) (lf 7674692289463813898254) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 105014166282383) (lf 1144021518340046878) (lf 105014166282383) (lf 105014166282383)) (node (lf 103916399583387) (lf 7822239236948668891180) (lf 103916399583387) (lf 103916399583387)) (node (lf 103367511432038938879508502) (lf 122606955462698) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16510681304) (lf 1071950180540858410) (lf 16510681304) (lf 16510681304)))))) (node (node (node (node (node (lf 155653) (lf 8523833459) (lf 855780696961564720) (lf 155653)) (node (lf 8191210140077751713934) (lf 1144021519011135528) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 102816351084699) (lf 8264979109117012951084) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777815) (lf 950367284923760682) (lf 1777815) (lf 1777815))) (node (node (lf 79791760533807327459983364) (lf 3293449) (lf 1062939679261130788) (lf 79791760533807327459983364)) (node (lf 31339370061861) (lf 9371630615761105649680) (lf 31339370061861) (lf 31339370061861)) (node (lf 140200551866527) (lf 9371846814931498893376) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826911) (lf 950373883201585212) (lf 1826911) (lf 1826911))) (node (node (lf 10671480971) (lf 3359035) (lf 7231970450385677025328) (lf 10671480971)) (node (lf 11879669927) (lf 6862963498122637312024) (lf 11879669927) (lf 11879669927)) (node (lf 99135754527527676485861384) (lf 950362884595482632) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927751) (lf 6494001586253917896712) (lf 7449927751) (lf 7449927751))) (node (node (lf 2080563219) (lf 3244397) (lf 2080563219) (lf 2080563219)) (node (lf 16443220147) (lf 9371810767442782191646) (lf 16443220147) (lf 16443220147)) (node (lf 8781650092566125297862) (lf 116010289201200) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135037413527748780) (lf 8781587005880947834894) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 1335431) (lf 8389501021) (lf 107762877497400) (lf 1335431)) (node (lf 8265006124671624741008) (lf 13087752250) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1423205656265465900) (lf 139649520484396) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 6510288921) (lf 846773492539424816) (lf 6510288921) (lf 6510288921))) (node (node (lf 110512261243017) (lf 3408153) (lf 6936741474914936373286) (lf 110512261243017)) (node (lf 97318121808009) (lf 7822194185559232315408) (lf 97318121808009) (lf 97318121808009)) (node (lf 4362543153) (lf 139650862661696) (lf 4362543153) (lf 4362543153)) (node (lf 1013431976446263456) (lf 1062972120357503038) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 9731956873) (lf 3227973) (lf 855787287454646328) (lf 9731956873)) (node (lf 12819161231) (lf 8265006119719660945432) (lf 12819161231) (lf 12819161231)) (node (lf 8560226109437932765320) (lf 1004392886386851854) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282128667113555558440) (lf 846751500763332616) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10330573028832560988180) (lf 3252619) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339772796967) (lf 7084369471799921393704) (lf 31339772796967) (lf 31339772796967)) (node (lf 12396576851988690042896) (lf 950352990869733412) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1144045712696983758) (lf 6494019607249497178132) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 11074084997) (lf 69826975227967) (lf 1098986071956291652) (lf 11074084997)) (node (lf 125905692598437) (lf 1135017070347386952) (lf 125905692598437) (lf 125905692598437)) (node (lf 16980123837) (lf 116560447045686) (lf 16980123837) (lf 16980123837)) (node (lf 104576584825608356753915930) (lf 116010422566962) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 11476885643) (lf 3162407) (lf 9002947947960004640806) (lf 11476885643)) (node (lf 12550774955) (lf 105562780467216) (lf 12550774955) (lf 12550774955)) (node (lf 46734412161093) (lf 9298113889528636407886) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 1099005867393450088) (lf 1892515) (lf 1892515))) (node (node (lf 114910844559497) (lf 3440975) (lf 8560172059089269456956) (lf 114910844559497)) (node (lf 1369129474381414440) (lf 139648178307096) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 59928820162629) (lf 1044957718626762766) (lf 59928820162629) (lf 59928820162629)) (node (lf 7181262891) (lf 8707800026287440527368) (lf 7181262891) (lf 7181262891))) (node (node (lf 1269899) (lf 1008895936393117712) (lf 1269899) (lf 1269899)) (node (lf 1107986125593821334) (lf 7600923341861002149928) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728595) (lf 1071972720797663268) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 801730904363253796) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 7010528450110397169700) (lf 13355786375)) (node (lf 127005875314855) (lf 15033983072) (lf 127005875314855) (lf 127005875314855)) (node (lf 11732417495893935570974) (lf 8265069188806141919290) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 6510321749) (lf 122608297689144) (lf 6510321749) (lf 6510321749))) (node (node (lf 1171471) (lf 3309873) (lf 8560136020396645777450) (lf 1171471)) (node (lf 59927477723173) (lf 139647641436176) (lf 59927477723173) (lf 59927477723173)) (node (lf 5302198343) (lf 1004380791356112904) (lf 5302198343) (lf 5302198343)) (node (lf 7852564517) (lf 87970057486344) (lf 7852564517) (lf 7852564517))) (node (node (lf 10182981044251920580612) (lf 3440993) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 63225878437907) (lf 6863008537417445982238) (lf 63225878437907) (lf 63225878437907)) (node (lf 15906480325) (lf 950362885400789012) (lf 15906480325) (lf 15906480325)) (node (lf 13429720636300764741676) (lf 6936714440123032567822) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1810581) (lf 878294296917508126) (lf 1810581) (lf 1810581)) (node (lf 33539064487979) (lf 9371873823335123632168) (lf 33539064487979) (lf 33539064487979)) (node (lf 8117540287063797563540) (lf 1044951123167608870) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023607) (lf 936839992696242214) (lf 2023607) (lf 2023607))))) (node (node (node (node (lf 155655) (lf 16980599019) (lf 1062946279820984368) (lf 155655)) (node (lf 15100813471) (lf 13087637548) (lf 15100813471) (lf 15100813471)) (node (lf 9224227824150620029082) (lf 7822320301741961707564) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827015) (lf 1044951123436044330) (lf 1827015) (lf 1827015))) (node (node (lf 79791760605869320014209028) (lf 3375377) (lf 8560136017098110894116) (lf 79791760605869320014209028)) (node (lf 57728185999397) (lf 86871082516496) (lf 57728185999397) (lf 57728185999397)) (node (lf 17114325151) (lf 7822347334334842257472) (lf 17114325151) (lf 17114325151)) (node (lf 778271) (lf 1062952873400885308) (lf 778271) (lf 778271))) (node (node (lf 13892706439) (lf 3277117) (lf 8781496952580097933360) (lf 13892706439)) (node (lf 12819243175) (lf 94568200896536) (lf 12819243175) (lf 12819243175)) (node (lf 128106595147913) (lf 936823494854443016) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 8707610875103090622472) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671562903) (lf 3211631) (lf 10671562903) (lf 10671562903)) (node (lf 12684927125) (lf 123155906297886) (lf 12684927125) (lf 12684927125)) (node (lf 8781650092016033906830) (lf 116011094507580) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503584176538450182222) (lf 792721505279934484) (lf 13503584176538450182222) (lf 13503584176538450182222)))) (node (node (node (lf 1597579) (lf 139105067245805) (lf 134151156957240) (lf 1597579)) (node (lf 417827) (lf 954868685058244672) (lf 417827) (lf 417827)) (node (lf 139101174472891) (lf 8264979114614571089974) (lf 139101174472891) (lf 139101174472891)) (node (lf 1777877) (lf 1004407182319927344) (lf 1777877) (lf 1777877))) (node (node (lf 7379454317793767399558) (lf 3359007) (lf 6936777503711955402790) (lf 7379454317793767399558)) (node (lf 792726454291169416) (lf 6863008529720864587792) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 106115624304816) (lf 9298113886230101524552) (lf 106115624304816) (lf 106115624304816)) (node (lf 876647) (lf 1004417079266902084) (lf 876647) (lf 876647))) (node (node (lf 88520417992841) (lf 3293511) (lf 1062952873400696888) (lf 88520417992841)) (node (lf 855780697633505422) (lf 7822320290746845429784) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1663051) (lf 950356287928270862) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 1062924286098341896) (lf 15638257833) (lf 15638257833))) (node (node (lf 88520954912905) (lf 3391869) (lf 88520954912905) (lf 88520954912905)) (node (lf 93696104730989123407855638) (lf 9297978760649094119464) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085573321) (lf 1004400584444756004) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846332147) (lf 6936768486617095995412) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1613957) (lf 140204310388927) (lf 1099005863165591656) (lf 1613957)) (node (lf 15369347237) (lf 13691805772) (lf 15369347237) (lf 15369347237)) (node (lf 16980091053) (lf 138550679928886) (lf 16980091053) (lf 16980091053)) (node (lf 2056413) (lf 950367285460631602) (lf 2056413) (lf 2056413))) (node (node (lf 1417355) (lf 3309863) (lf 8560081977201117233194) (lf 1417355)) (node (lf 15772115115) (lf 8265042144118633463824) (lf 15772115115) (lf 15772115115)) (node (lf 97926681115943859833552900) (lf 139651802185806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 720654014831771656) (lf 1990851) (lf 1990851))) (node (node (lf 1543675923) (lf 3375445) (lf 8707800054874742849596) (lf 1543675923)) (node (lf 11215908654132547092496) (lf 6862945487022662680606) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 12249124497688531386436) (lf 1098994317085540366) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906726059) (lf 720657313769357326) (lf 15906726059) (lf 15906726059))) (node (node (lf 12550660251) (lf 1135014318145765392) (lf 12550660251) (lf 12550660251)) (node (lf 35737953558553) (lf 9371810772940340330536) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990867) (lf 950356289538883622) (lf 1990867) (lf 1990867)) (node (lf 16980549861) (lf 882795697656070180) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 792723698129174564) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 16913031292) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575611) (lf 9298113878533520130106) (lf 12953575611) (lf 12953575611)) (node (lf 8389369941) (lf 122609505796152) (lf 8389369941) (lf 8389369941))) (node (node (lf 43431850270727) (lf 3227955) (lf 8560145027595900534826) (lf 43431850270727)) (node (lf 130303739125925) (lf 7084261376612771282968) (lf 130303739125925) (lf 130303739125925)) (node (lf 13490512007) (lf 122606285029384) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 1062937482117349384) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268876947) (lf 3539297) (lf 10268876947) (lf 10268876947)) (node (lf 11289920815357025861650) (lf 9371765731446508404766) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 44535523139655) (lf 1044951121959649300) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127639757) (lf 8707628892800135020558) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10551960965571011592206) (lf 864780749256523806) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 34638576050203) (lf 123156577386536) (lf 34638576050203) (lf 34638576050203)) (node (lf 729171) (lf 1071979318001647654) (lf 729171) (lf 729171)) (node (lf 17114783927) (lf 801734202898137130) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114816699) (lf 846774597218435122) (lf 77978150488493595035746308)) (node (lf 10805780625) (lf 12215148598) (lf 10805780625) (lf 10805780625)) (node (lf 35738222026797) (lf 8265069181109560524844) (lf 35738222026797) (lf 35738222026797)) (node (lf 1630359) (lf 1071972721200316458) (lf 1630359) (lf 1630359))) (node (node (lf 92919001325703) (lf 3522833) (lf 8707718976887310499876) (lf 92919001325703)) (node (lf 57727649128457) (lf 7084306408210998558736) (lf 57727649128457) (lf 57727649128457)) (node (lf 35738356260913) (lf 9371873836529263165504) (lf 35738356260913) (lf 35738356260913)) (node (lf 1826975) (lf 1071972722408276028) (lf 1826975) (lf 1826975))) (node (node (lf 26939175854089) (lf 3277119) (lf 8707800048277673082928) (lf 26939175854089)) (node (lf 16040583345) (lf 9297978751853001097240) (lf 16040583345) (lf 16040583345)) (node (lf 128107668906181) (lf 1044957718224109576) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 8707628889501600137224) (lf 16040911015) (lf 16040911015))) (node (node (lf 12282159251) (lf 3482023) (lf 12282159251) (lf 12282159251)) (node (lf 103366039732372) (lf 139648580960286) (lf 103366039732372) (lf 103366039732372)) (node (lf 44535523155985) (lf 116012436684880) (lf 44535523155985) (lf 44535523155985)) (node (lf 1648386740300070990) (lf 882793497827508244) (lf 1648386740300070990) (lf 1648386740300070990)))) (node (node (node (lf 1409359877) (lf 1139548161054572732) (lf 1044938478381236284) (lf 1409359877)) (node (lf 1466531) (lf 12886237248) (lf 1466531) (lf 1466531)) (node (lf 12685107373) (lf 105565330604086) (lf 12685107373) (lf 12685107373)) (node (lf 15101272217) (lf 1004417077924724784) (lf 15101272217) (lf 15101272217))) (node (node (lf 2885902347) (lf 3490079) (lf 7010609516003201613862) (lf 2885902347)) (node (lf 1044931881915957384) (lf 7527109330774125920272) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 106115489988768) (lf 9372081006510169096264) (lf 106115489988768) (lf 106115489988768)) (node (lf 106994141370981130044981282) (lf 1099000917779185732) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10805715081) (lf 3244363) (lf 1062963868517138488) (lf 10805715081)) (node (lf 1071961176731336846) (lf 112160387203096) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 13893214411) (lf 122605076414478) (lf 13893214411) (lf 13893214411)) (node (lf 128108474212521) (lf 8560136001704948105224) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 972865490711134356) (lf 3441023) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 135802505322675) (lf 7527109343968265453608) (lf 135802505322675) (lf 135802505322675)) (node (lf 123709085556881) (lf 950363985986175012) (lf 123709085556881) (lf 123709085556881)) (node (lf 16846315699) (lf 7231970434992514236436) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1105927) (lf 1148553160883421374) (lf 6494001601647080685604) (lf 1105927)) (node (lf 10847144912192706764834) (lf 13826023502) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 69823350956091) (lf 7822284280641524072506) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826971) (lf 1044957721042681906) (lf 1826971) (lf 1826971))) (node (node (lf 11611021445) (lf 3244331) (lf 8707664936990316838954) (lf 11611021445)) (node (lf 33538393350187) (lf 9371864802941729341456) (lf 33538393350187) (lf 33538393350187)) (node (lf 117111478853765) (lf 139652204838996) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 720657313366704136) (lf 7315726437) (lf 7315726437))) (node (node (lf 12013707411) (lf 3424599) (lf 8781695117560772362300) (lf 12013707411)) (node (lf 12953460905) (lf 7600815249972386922526) (lf 12953460905) (lf 12953460905)) (node (lf 14027432139) (lf 1004393986301149204) (lf 14027432139) (lf 14027432139)) (node (lf 16846250155) (lf 765699907113009166) (lf 16846250155) (lf 16846250155))) (node (node (lf 12684894363) (lf 878307490654584856) (lf 12684894363) (lf 12684894363)) (node (lf 1405158271937331240) (lf 9298059825442386935848) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 64327135043605) (lf 122606687027238) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007269) (lf 1071946882005975076) (lf 2007269) (lf 2007269)))) (node (node (node (lf 40133315338247) (lf 3318163) (lf 8560081973902582349860) (lf 40133315338247)) (node (lf 22542605918217) (lf 17047249022) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691372703) (lf 9371954898024021098554) (lf 106115691372703) (lf 106115691372703)) (node (lf 16980386013) (lf 129757338239032) (lf 16980386013) (lf 16980386013))) (node (node (lf 9961593089371192508422) (lf 3359031) (lf 8781713122063677227050) (lf 9961593089371192508422)) (node (lf 130304007577765) (lf 6346436649659320827928) (lf 130304007577765) (lf 130304007577765)) (node (lf 40136939708425) (lf 1004393985495842824) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 6493992579054663139336) (lf 15906676901) (lf 15906676901))) (node (node (lf 14295441557) (lf 3178857) (lf 14295441557) (lf 14295441557)) (node (lf 16308953267) (lf 9371783745845017919518) (lf 16308953267) (lf 16308953267)) (node (lf 100948774286038799349235726) (lf 1098994317488193556) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590573) (lf 936826793187803150) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86441664369572064459407374) (lf 13087522846) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105016045559987) (lf 139649252048936) (lf 105016045559987) (lf 105016045559987)) (node (lf 679959) (lf 1004399485335765034) (lf 679959) (lf 679959)) (node (lf 16510779624) (lf 936842191719497770) (lf 16510779624) (lf 16510779624))))) (node (node (node (node (lf 1335429) (lf 2072701) (lf 1062947379332612146) (lf 1335429)) (node (lf 15100813457) (lf 864793393975787578) (lf 15100813457) (lf 15100813457)) (node (lf 1423172670715281452) (lf 116559775957036) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 6510288981) (lf 950357389721616432) (lf 6510288981) (lf 6510288981))) (node (node (lf 110511187370117) (lf 3277077) (lf 9002947946860493013028) (lf 110511187370117)) (node (lf 128104447402149) (lf 8264898028930557345808) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362592305) (lf 9371900858127027437632) (lf 4362592305) (lf 4362592305)) (node (lf 1013431976714764496) (lf 1004410481794383934) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1225023080250851336) (lf 3506497) (lf 7231970451485188653106) (lf 1225023080250851336)) (node (lf 16040419495) (lf 102264782405656) (lf 16040419495) (lf 16040419495)) (node (lf 128107132035209) (lf 1098994316682887176) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 8560081958509419560968) (lf 1908841) (lf 1908841))) (node (node (lf 6715326495144419672198) (lf 3228021) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098981675118133396) (lf 7084324435803647606824) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 53331750395977) (lf 130856850292846) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452495) (lf 1098966279941685268) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 4630683653) (lf 2089087) (lf 882809991307231294) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 1144021520621748288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581245) (lf 9371846809433940754486) (lf 1581245) (lf 1581245)) (node (lf 761931) (lf 1062972119417978928) (lf 761931) (lf 761931))) (node (node (lf 1400971) (lf 3227941) (lf 8707709970787567370278) (lf 1400971)) (node (lf 10994736881380184383522) (lf 7379562399781945344016) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1614019) (lf 138552156323916) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 1062977069569114216) (lf 1876163) (lf 1876163))) (node (node (lf 14027071633) (lf 3440973) (lf 8560145037491505184828) (lf 14027071633)) (node (lf 26941055115281) (lf 9298113859841822457880) (lf 26941055115281) (lf 26941055115281)) (node (lf 8634004080183119200394) (lf 950367283044712462) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 7231979435594699227144) (lf 7449976939) (lf 7449976939))) (node (node (lf 1269787) (lf 878288798419763216) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 9297996775047603634216) (lf 135802505322663) (lf 135802505322663)) (node (lf 941365585509941392) (lf 1004417077119418404) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1675407238955417700) (lf 8781496937186935144468) (lf 1675407238955417700) (lf 1675407238955417700)))) (node (node (node (lf 4765048839) (lf 8523620417) (lf 8707610890496253411364) (lf 4765048839)) (node (lf 12282306727) (lf 14228414548) (lf 12282306727) (lf 12282306727)) (node (lf 34638576148511) (lf 9371810782835944980538) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056395) (lf 116011093688376) (lf 2056395) (lf 2056395))) (node (node (lf 1417349) (lf 3178801) (lf 1062942977796014122) (lf 1417349)) (node (lf 59927477723179) (lf 123154966773776) (lf 59927477723179) (lf 59927477723179)) (node (lf 8412634141899923931268) (lf 9372081019704308629600) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 747685508200841224) (lf 7852630117) (lf 7852630117))) (node (node (lf 46730922074131) (lf 3440987) (lf 9003083068043453907004) (lf 46730922074131)) (node (lf 106114751766673) (lf 9371702681051725103134) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027432133) (lf 1004399483859370004) (lf 14027432133) (lf 14027432133)) (node (lf 59930162339885) (lf 936836692953399310) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 12684894357) (lf 10201096216) (lf 12684894357) (lf 12684894357)) (node (lf 34638710399027) (lf 9371864816135868874792) (lf 34638710399027) (lf 34638710399027)) (node (lf 134704738771141) (lf 950367284655325222) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800631) (lf 801732003874881574) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 40133852274697) (lf 3178761) (lf 846766893926121508) (lf 40133852274697)) (node (lf 57727649128487) (lf 7822104113566684741648) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200686117023) (lf 7822320312737077985344) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810645) (lf 950363987596787772) (lf 1810645) (lf 1810645))) (node (node (lf 87420906365063) (lf 3211577) (lf 936845484885475376) (lf 87420906365063)) (node (lf 12684992677) (lf 8264898033328603856920) (lf 12684992677) (lf 12684992677)) (node (lf 57729259970569) (lf 1004399483054063624) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 7674584199774221926408) (lf 1892455) (lf 1892455))) (node (node (lf 1745045) (lf 3309929) (lf 1745045) (lf 1745045)) (node (lf 133603213631667) (lf 7822284265248361283614) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858267791) (lf 122606553661476) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135037413930598572) (lf 8560136005003482988558) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 8191075032088930599054) (lf 878304193193394216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 138001394393259) (lf 8264961094718503436332) (lf 138001394393259) (lf 138001394393259)) (node (lf 1777875) (lf 950362886877184042) (lf 1777875) (lf 1777875)) (node (lf 16376463576) (lf 1098971778305130538) (lf 16376463576) (lf 16376463576)))))) (node (node (node (node (node (lf 286725) (lf 8523833403) (lf 882802294725836848) (lf 286725)) (node (lf 10805829785) (lf 1008900885470511148) (lf 10805829785) (lf 10805829785)) (node (lf 138001260109995) (lf 102266124582956) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728711) (lf 1004410480452206634) (lf 1728711) (lf 1728711))) (node (node (lf 79791760605864921497911300) (lf 3326217) (lf 7010609514903689986084) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 6198817656675055681552) (lf 26940786647049) (lf 26940786647049)) (node (lf 12819292319) (lf 8265060184905422045248) (lf 12819292319) (lf 12819292319)) (node (lf 794719) (lf 1004417078730031164) (lf 794719) (lf 794719))) (node (node (lf 113810124955787) (lf 3391803) (lf 7674692308155511570480) (lf 113810124955787)) (node (lf 12819243179) (lf 7084324427007554584600) (lf 12819243179) (lf 12819243179)) (node (lf 128106595147973) (lf 1004406080123928584) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 6936723444023752441864) (lf 7449927719) (lf 7449927719))) (node (node (lf 2080563207) (lf 3260781) (lf 2080563207) (lf 2080563207)) (node (lf 12013838485) (lf 112160789856286) (lf 12013838485) (lf 12013838485)) (node (lf 8191291231262545068174) (lf 122607358967856) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 738678309751390228) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1597575) (lf 8389500989) (lf 114359947362360) (lf 1597575)) (node (lf 303139) (lf 1135014320964337722) (lf 303139) (lf 303139)) (node (lf 12953559227) (lf 7084387493895012302902) (lf 12953559227) (lf 12953559227)) (node (lf 5973286937) (lf 950362887279837232) (lf 5973286937) (lf 5973286937))) (node (node (lf 6198790635083801870468) (lf 3424537) (lf 792724797640802342) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 8264916043329066860560) (lf 128104984289445) (lf 128104984289445)) (node (lf 11806208975238779568176) (lf 112163608428616) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843877) (lf 1071979319612260414) (lf 843877) (lf 843877))) (node (node (lf 10805715087) (lf 3260741) (lf 882808885621522488) (lf 10805715087)) (node (lf 16040583335) (lf 105563317338136) (lf 16040583335) (lf 16040583335)) (node (lf 8560262138234951729288) (lf 1004393985898496014) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621353597059530792) (lf 855758700152291336) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 84628054252196339615170568) (lf 3449251) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638441930791) (lf 7527091329569755938856) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912858317001) (lf 1004396186398179364) (lf 114912858317001) (lf 114912858317001)) (node (lf 1990771) (lf 6936741465019331723284) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13221568645) (lf 115457101795695841518534718) (lf 1071971071261786192) (lf 13221568645)) (node (lf 11342749829) (lf 1144024269602144328) (lf 11342749829) (lf 11342749829)) (node (lf 1548461) (lf 123157516910646) (lf 1548461) (lf 1548461)) (node (lf 1827037) (lf 122607492333618) (lf 1827037) (lf 1827037))) (node (node (lf 13624500363) (lf 3211559) (lf 792726996664057898) (lf 13624500363)) (node (lf 11611234443) (lf 9298023783451228373008) (lf 11611234443) (lf 11611234443)) (node (lf 46734143692805) (lf 123159127523406) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990891) (lf 1071986468652433516) (lf 1990891) (lf 1990891))) (node (node (lf 114910844690577) (lf 3457359) (lf 8707746011679214305340) (lf 114910844690577)) (node (lf 1369121227708629008) (lf 9372080980121890029592) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 59929625468997) (lf 1062965520066510862) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040960235) (lf 8781587002582412951560) (lf 16040960235) (lf 16040960235))) (node (node (lf 1532059) (lf 1008913528579162128) (lf 1532059) (lf 1532059)) (node (lf 1107989974220062870) (lf 8265006128515753967656) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 696403) (lf 1071979317867429924) (lf 696403) (lf 696403)) (node (lf 16443662549) (lf 90170691354660) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10134610055) (lf 3195139) (lf 7674611236765148987428) (lf 10134610055)) (node (lf 12282290311) (lf 1135030264486920288) (lf 12282290311) (lf 12282290311)) (node (lf 11732696719620923932726) (lf 113262180548666) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 6510321741) (lf 116011630624824) (lf 6510321741) (lf 6510321741))) (node (node (lf 17043571204107) (lf 3326257) (lf 8707709972986590625834) (lf 17043571204107)) (node (lf 11879686315) (lf 9372080975723843518480) (lf 11879686315) (lf 11879686315)) (node (lf 98531217785703672605851654) (lf 950340894362599432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 846764700003172360) (lf 6778560549) (lf 6778560549))) (node (node (lf 1243039678052057092) (lf 3473761) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11289668611578869858322) (lf 7084369466302363254814) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 15906611405) (lf 1004407180440879124) (lf 15906611405) (lf 15906611405)) (node (lf 13429788191944845393964) (lf 8707601871202370748430) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1810621) (lf 819744752982736926) (lf 1810621) (lf 1810621)) (node (lf 33539064422427) (lf 116559507521576) (lf 33539064422427) (lf 33539064422427)) (node (lf 9003002018649834406036) (lf 1044957720237375526) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783987) (lf 1044926383753330726) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 155659) (lf 16980598971) (lf 1071953479075741744) (lf 155659)) (node (lf 106113677910169) (lf 1144021519279570988) (lf 106113677910169) (lf 106113677910169)) (node (lf 9224227824150619963546) (lf 8265042159511796252716) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2023647) (lf 1044957720505810986) (lf 2023647) (lf 2023647))) (node (node (lf 84122371432583) (lf 3440913) (lf 8707709969688055742500) (lf 84122371432583)) (node (lf 57727112224777) (lf 9371657637358869921808) (lf 57727112224777) (lf 57727112224777)) (node (lf 9371810785588751548574) (lf 8265069192104676802624) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1843423) (lf 1062965523153518652) (lf 1843423) (lf 1843423))) (node (node (lf 13892837519) (lf 3326269) (lf 9002857881465015205936) (lf 13892837519)) (node (lf 11879637135) (lf 7379517368183718068248) (lf 11879637135) (lf 11879637135)) (node (lf 119311039013061) (lf 950373879711924232) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257863) (lf 6494019600652427411464) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268893319) (lf 3244399) (lf 10268893319) (lf 10268893319)) (node (lf 16443220133) (lf 9298167906335885885470) (lf 16443220133) (lf 16443220133)) (node (lf 1712209) (lf 122608164274236) (lf 1712209) (lf 1712209)) (node (lf 1648386740300103782) (lf 801728704534691860) (lf 1648386740300103782) (lf 1648386740300103782)))) (node (node (node (lf 1597587) (lf 139104664527069) (lf 855787294031331388) (lf 1597587)) (node (lf 1351843) (lf 954870336271843392) (lf 1351843) (lf 1351843)) (node (lf 12685107373) (lf 102266795671606) (lf 12685107373) (lf 12685107373)) (node (lf 14564368537) (lf 950367285326413872) (lf 14564368537) (lf 14564368537))) (node (node (lf 7379454317793767399556) (lf 3408159) (lf 846767993437749286) (lf 7379454317793767399556)) (node (lf 1044931881915957412) (lf 100065222246416) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 106115624304800) (lf 123158724870216) (lf 106115624304800) (lf 106115624304800)) (node (lf 942183) (lf 1062965523690389572) (lf 942183) (lf 942183))) (node (node (lf 97316511015049) (lf 3342663) (lf 1071960072789655608) (lf 97316511015049)) (node (lf 1071961176731369638) (lf 8265042148516679974936) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 5302231115) (lf 1004399483456716814) (lf 5302231115) (lf 5302231115)) (node (lf 128108608430249) (lf 7010609499510527197192) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 119307817394313) (lf 3416479) (lf 119307817394313) (lf 119307817394313)) (node (lf 93696104730989123407757334) (lf 9371765736944066543656) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 114912858284177) (lf 122606552809508) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443662515) (lf 8707655917696434176020) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074183301) (lf 1148555360443678942) (lf 1099008062188847212) (lf 11074183301)) (node (lf 8412490009117514285188) (lf 1135019269370642508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564735) (lf 139650191573046) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 1004410480989077554) (lf 1810587) (lf 1810587))) (node (node (lf 1679499) (lf 3326247) (lf 8707655929791062081578) (lf 1679499)) (node (lf 8633913990596238000266) (lf 109960827043856) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 117111747322053) (lf 123159530176596) (lf 117111747322053) (lf 117111747322053)) (node (lf 1597603) (lf 6272532570977943535624) (lf 1597603) (lf 1597603))) (node (node (lf 1812111379) (lf 3391829) (lf 8781587031169715273788) (lf 1812111379)) (node (lf 11879686313) (lf 7084306415907579953182) (lf 11879686313) (lf 11879686313)) (node (lf 12249124504285802504266) (lf 116009215361044) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16846282987) (lf 6936642382528994508814) (lf 16846282987) (lf 16846282987))) (node (node (lf 12550627475) (lf 1144003925214478352) (lf 12550627475) (lf 12550627475)) (node (lf 31339772715033) (lf 7822320299542938452008) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728659) (lf 1004399485067329574) (lf 1728659) (lf 1728659)) (node (lf 16980549845) (lf 936838893184614436) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13356032135) (lf 3260675) (lf 6936768495413189017636) (lf 13356032135)) (node (lf 1384489) (lf 17046683683) (lf 1384489) (lf 1384489)) (node (lf 106115691405471) (lf 9371900854828492554298) (lf 106115691405471) (lf 106115691405471)) (node (lf 8389369933) (lf 127557509644344) (lf 8389369933) (lf 8389369933))) (node (node (lf 43432789811215) (lf 3277107) (lf 8707718980185845383210) (lf 43432789811215)) (node (lf 12684992683) (lf 7379409281792660979736) (lf 12684992683) (lf 12684992683)) (node (lf 15503843527) (lf 950349690455752712) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 1098966279136378888) (lf 15638241445) (lf 15638241445))) (node (node (lf 1220755) (lf 3162467) (lf 1220755) (lf 1220755)) (node (lf 92487031319406406267060242) (lf 7084387480700872769566) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 61028331806735) (lf 1044957719029415956) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639725) (lf 6936768483318561112078) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10551960982613777399830) (lf 878307491057238046) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 94905178124558541550665754) (lf 9298167911833444024360) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 729159) (lf 1098994318696153126) (lf 729159) (lf 729159)) (node (lf 16577896681) (lf 93469226237994) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 1106053) (lf 16846315707) (lf 882803394237464626) (lf 1106053)) (node (lf 12953329817) (lf 13087719478) (lf 12953329817) (lf 12953329817)) (node (lf 68723839311931) (lf 113261241024556) (lf 68723839311931) (lf 68723839311931)) (node (lf 2023575) (lf 1071979318270083114) (lf 2023575) (lf 2023575))) (node (node (lf 110511187370119) (lf 3178773) (lf 7674728330355460833316) (lf 110511187370119)) (node (lf 57728185999369) (lf 7527028265980833103888) (lf 57728185999369) (lf 57728185999369)) (node (lf 4362592317) (lf 8265096213702441074752) (lf 4362592317) (lf 4362592317)) (node (lf 1843297) (lf 1071979319478042684) (lf 1843297) (lf 1843297))) (node (node (lf 44531361898505) (lf 3350935) (lf 9002947953457562779696) (lf 44531361898505)) (node (lf 16040468623) (lf 7084387477402337886232) (lf 16040468623) (lf 16040468623)) (node (lf 128106595131529) (lf 1062965519663857672) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 6936768480020026228744) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671546503) (lf 3424627) (lf 10671546503) (lf 10671546503)) (node (lf 134153036513444) (lf 9372080983420424912926) (lf 134153036513444) (lf 134153036513444)) (node (lf 53331750412361) (lf 122609506451536) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485263) (lf 936836693356052500) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 2483101701) (lf 1139548160517701820) (lf 1062952876890751036) (lf 2483101701)) (node (lf 1351717) (lf 13087801408) (lf 1351717) (lf 1351717)) (node (lf 139100906021037) (lf 9298023804341949300790) (lf 139100906021037) (lf 139100906021037)) (node (lf 1777865) (lf 1044951123838697520) (lf 1777865) (lf 1777865))) (node (node (lf 5033517067) (lf 3522847) (lf 7231970444888118886438) (lf 5033517067)) (node (lf 1044931881915941000) (lf 102264245534736) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 565315) (lf 113263388508236) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1071972723750453328) (lf 1892581) (lf 1892581))) (node (node (lf 11879456905) (lf 3342667) (lf 1071971067906097208) (lf 11879456905)) (node (lf 1071961176328683662) (lf 9298077831044803428376) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 15772262603) (lf 950362884998135822) (lf 15772262603) (lf 15772262603)) (node (lf 15638012073) (lf 8707709954294892953608) (lf 15638012073) (lf 15638012073))) (node (node (lf 972861642219094152) (lf 3506559) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 100617327796375) (lf 7600896320263237877800) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709085524113) (lf 1004407181514620964) (lf 123709085524113) (lf 123709085524113)) (node (lf 9224480056519836713138) (lf 7674692292762348781588) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1006706695) (lf 9408965512754617893054) (lf 747687701855387684) (lf 1006706695)) (node (lf 10847144904496058220550) (lf 1135020366734786638) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 35738356211743) (lf 8265006138411358617658) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728715) (lf 1062965522482430002) (lf 1728715) (lf 1728715))) (node (node (lf 1417361) (lf 3260715) (lf 846770192461004842) (lf 1417361)) (node (lf 59926672416811) (lf 113259361976336) (lf 59926672416811) (lf 59926672416811)) (node (lf 125908377247941) (lf 9372081013107238862932) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 6936642379230459625480) (lf 7852597349) (lf 7852597349))) (node (node (lf 12013723795) (lf 3539287) (lf 9003056046445689634876) (lf 12013723795)) (node (lf 11879653521) (lf 8264898036627138740254) (lf 11879653521) (lf 11879653521)) (node (lf 13758980293) (lf 950352989795991572) (lf 13758980293) (lf 13758980293)) (node (lf 15772246187) (lf 792721504877281294) (lf 15772246187) (lf 15772246187))) (node (node (lf 1269909) (lf 1008913529116033048) (lf 1269909) (lf 1269909)) (node (lf 1405154423445192728) (lf 9371846801737359360040) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 102762974726248130400632900) (lf 950362886608748582) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007253) (lf 1098968479770247204) (lf 2007253) (lf 2007253)))) (node (node (node (lf 40133315338245) (lf 3326211) (lf 8707655926492527198244) (lf 40133315338245)) (node (lf 57727112241189) (lf 1144052856904466556) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200686117047) (lf 138550948364346) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843421) (lf 130856849883192) (lf 1843421) (lf 1843421))) (node (node (lf 9961593097067841052682) (lf 3424567) (lf 9003074050948594499626) (lf 9961593097067841052682)) (node (lf 12685025453) (lf 6862945483724127797272) (lf 12685025453) (lf 12685025453)) (node (lf 57729796874309) (lf 950352988990685192) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 738665109437841416) (lf 16443547845) (lf 16443547845))) (node (node (lf 14295441557) (lf 3211625) (lf 14295441557) (lf 14295441557)) (node (lf 12550824083) (lf 7379562407478526738462) (lf 12550824083) (lf 12550824083)) (node (lf 100949364644900102929465358) (lf 90170691575844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307497500845) (lf 7010609502809062080526) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 88521357615247) (lf 1134996726899245086) (lf 88521357615247) (lf 88521357615247)) (node (lf 105016045559979) (lf 9372080988917983051816) (lf 105016045559979) (lf 105016045559979)) (node (lf 581655) (lf 950357389318963242) (lf 581655) (lf 581655)) (node (lf 16510779608) (lf 1044928582776586282) (lf 16510779608) (lf 16510779608))))) (node (node (node (node (lf 1597573) (lf 8389615725) (lf 1098976176351641650) (lf 1597573)) (node (lf 15101075617) (lf 878307492936286266) (lf 15101075617) (lf 15101075617)) (node (lf 11658900736126696767532) (lf 9298113870836938735660) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 5973385289) (lf 1004400585250062384) (lf 5973385289) (lf 5973385289))) (node (node (lf 92919001391241) (lf 3293461) (lf 8707908128071660404772) (lf 92919001391241)) (node (lf 97318121824393) (lf 92368640737296) (lf 97318121824393) (lf 97318121824393)) (node (lf 35738222010417) (lf 123158187999296) (lf 35738222010417) (lf 35738222010417)) (node (lf 8302034753247350751392) (lf 1004417078864248894) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1225023082331250702) (lf 3547567) (lf 8560136024794692288562) (lf 1225023082331250702)) (node (lf 12819193999) (lf 9371783742546483036184) (lf 12819193999) (lf 12819193999)) (node (lf 128107668906121) (lf 1099000913752653832) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621353597059760200) (lf 8707655911099364409352) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1253401) (lf 3277173) (lf 1253401) (lf 1253401)) (node (lf 134153036398740) (lf 7822194198753371848744) (lf 134153036398740) (lf 134153036398740)) (node (lf 44535388905489) (lf 134154579869812) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114718439) (lf 6936714443421567451156) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 4630814725) (lf 8523833455) (lf 1098982773421408318) (lf 4630814725)) (node (lf 10773348921001831055364) (lf 1008916280780783688) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16980123837) (lf 112162400469046) (lf 16980123837) (lf 16980123837)) (node (lf 761883) (lf 1071979318672736304) (lf 761883) (lf 761883))) (node (node (lf 1663115) (lf 3260709) (lf 8781496947082539794470) (lf 1663115)) (node (lf 10994736873683535806474) (lf 7527136352371890192400) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1630403) (lf 139651667968076) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 1062977070374420584) (lf 1876131) (lf 1876131))) (node (node (lf 14027202705) (lf 3457357) (lf 8707718990081450033212) (lf 14027202705)) (node (lf 35737416605713) (lf 123155503644696) (lf 35737416605713) (lf 35737416605713)) (node (lf 1679437) (lf 1004410478573158414) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 7674701293364533772296) (lf 7315742763) (lf 7315742763))) (node (node (lf 3959676955) (lf 878301992559493136) (lf 3959676955) (lf 3959676955)) (node (lf 855784546461073558) (lf 9371783751342576058408) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1008921229322190992) (lf 1044957720103157796) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1675403390463279188) (lf 747687708834709540) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 9597689991) (lf 8389402689) (lf 6494019616045590200356) (lf 9597689991)) (node (lf 11342766215) (lf 14228676692) (lf 11342766215) (lf 11342766215)) (node (lf 69823216705591) (lf 109963645616186) (lf 69823216705591) (lf 69823216705591)) (node (lf 1663131) (lf 103360468844600) (lf 1663131) (lf 1663131))) (node (node (lf 1679493) (lf 3211569) (lf 7010609518202224869418) (lf 1679493)) (node (lf 33538393350181) (lf 9298167898639304491024) (lf 33538393350181) (lf 33538393350181)) (node (lf 8412670170696942895236) (lf 139654889193596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 765699906710355976) (lf 7315693637) (lf 7315693637))) (node (node (lf 46730922074117) (lf 3318163) (lf 8560226106682844512324) (lf 46730922074117)) (node (lf 106114751733905) (lf 8264916051025648255006) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832771277) (lf 950357387842568212) (lf 14832771277) (lf 14832771277)) (node (lf 68726792233005) (lf 1062937482520002574) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1548449) (lf 13087473688) (lf 1548449) (lf 1548449)) (node (lf 34638710399019) (lf 8265069178910537269288) (lf 34638710399019) (lf 34638710399019)) (node (lf 134705007206597) (lf 1004410480183771174) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023667) (lf 91270202982438) (lf 2023667) (lf 2023667)))) (node (node (node (lf 40134926016521) (lf 3211529) (lf 855774093315080228) (lf 40134926016521)) (node (lf 31338833174537) (lf 8264825971336519286800) (lf 31338833174537) (lf 31338833174537)) (node (lf 12819325111) (lf 8265042170506912530496) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 1004407183125233724) (lf 16980353229) (lf 16980353229))) (node (node (lf 9731956871) (lf 3227961) (lf 1044931877552980016) (lf 9731956871)) (node (lf 15906218149) (lf 92369177608216) (lf 15906218149) (lf 15906218149)) (node (lf 57729796874249) (lf 950357387037261832) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 8560027915313891016712) (lf 7449944167) (lf 7449944167))) (node (node (lf 1237015) (lf 3342697) (lf 1237015) (lf 1237015)) (node (lf 8929061901273685835922) (lf 8265006123018195828766) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405666967695) (lf 122606687879206) (lf 131405666967695) (lf 131405666967695)) (node (lf 1067481769849749676) (lf 8707709957593427836942) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 8191210140627843104918) (lf 878307491728326696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911276715) (lf 100067101294636) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827033) (lf 1004406082405629994) (lf 1827033) (lf 1827033)) (node (lf 2056315) (lf 801737501433020464) (lf 2056315) (lf 2056315)))))))
set_option maxRecDepth 524288 in
private def p40817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e0a913c1df1dd148962e885d51e82488e25e92078aca13828fec4b70dc6175426651f7871e3d228f1c4bd09c21e0c8f8867b0c56179a8edc86511d20daa1f3c22f07ce0b448ed83e705a246c478d822f0d721bd47a282d705c63c4c79980bd08620b3a688c9a911d10f9e1f38f289a1b1f040b38b9f90ea268241dc8ed134a2352419c8330c9a20ea4cfc82308492676035861890f712f427047698e161ce22e9c92707d326444cf43e7a3623c6c5cf8f33093e47f47a4804b23c60bac17f8f131e8a08ac41483e71db20e1c79183e5240e47dc20f43e7a3623c6c5cf8f33093e012c8f182ff23fa3d247a28829049a1b741758f130e7e08ac6888d0d133a17442ea85d31e8212f4270853f0ed226044c1886510d2234446f9207057e0f9c1f480b7016619144ac887b111a04741a4499da3623c6c5cf8f33093e012c8f182ff133948861938f3e933b47f47a48b9f1e663d1441486dd0f862674436890b0849478e8d88f1b045e093c3778f4305262e825cfd1fd1e9246c478d822f1a1e0e3476c8f2900960bf412791c30dde3d047a185d50526478c5cf521f8f5248764938871133e1efa8fed1fd05d647ca90dc9ab11bd486611791daa3fb1be411791db1e2608ac8d88f1b071e3ccc8fe920711a221947948909093e10728fecf1307ca47f24c4c8791311485e4d488c4a42b21b446451b985ae0b8c8dc8f12a4271cfc15e52118ef6483e3a4874b0cc5481e1689206a41b0d14905c8c5135223728f0c3f923c148262518344a40f0af439f82ff1e8948162798726a407231c8e6c9ab11a546c68d891cd061a3cfa8e6d1b1240a480c8e65205845647aa901d1eb23f30f7c1f591e91e4547368e68ed905e646c414c91c31e82480c7a485d50dc608bc025824f0dea3d148fc92051e660e0479187a923fe1efc47489a91331481676c85d50dc63ca424988290f862674436890b084147e637a8f450d6e480c7a491b105323ca411783a1074609b47918069060a0e047698f131e6602cc16e8493105247e420f5203a3620a64900c2f323e708bc37c91daa3d70c1478951b1a3623d248f591f2a3ff05441b351f590621df28f5d1eb1e7e46c47a491f507ba47f61c48f22a3eb3c248f58f3f23ea3c4c7948493074e08a418583091e8e3b4c383805b04b62324436891323f7210c23351f585e63ca48f58f3f1e120e9c8d88f490df208a48e68ed9045e0f7c025824f04de0a9c1c48f431e461c0c0a891f4a3f30aec8fbd1d9121147d61b388eb10d2231c12a51eba3623d248f591f3871e3cca8f5d1b11e921be47848229239a3b641798f29045e0c1c789804b049e0a9c1c48f431e461c0c0a883a507ca0d9c4758869118e09bc8db83131da547761ea91d791d226a447d51b19e120bcc11791b123ae3d0c15391dca3af475c79183811e66208c79486d705021c0c8f58720a3e312f402986fb09b947be2e885d51e8247b625e80530df6137a8f5cf290dae0e9c79f91d71e46473476c897710d2260c4cd87c30f7a17442ea86b11e8212f402986fb09c214fc1c08f330aca3d143b482dd060e3c4a8f0c74d059d46c678491d71e46473476c8f2923c209bc1538f430dae1c0c8f585d10baa3d0425e80530df6137c27983810e4a25ec438890123620f528f5cf0923c20a9c7a18f290dae09bc8eb8f2307023ccc8d883d511fa21a44cd88230f8547a61c08f32a3c718b42f451e185e63ca48e18f410dc647847a187030502478c8f3c8c510ca47964ba8720a3c73ca41408703113f08a412a487590ea227a8f0c2f323bf08bc8eec6ef23b7012c12751d9935223428ebc229239a3b641798f2902a21ea41d2836b11d221944cc91d723863d0437185d50f7d475e79483a504521ea48e68ed902a20dac4758869118e09bc1538f430e0609528eac8c723a726ac47551d1845a003402a836b074209b2295c22d05020e9429551cf82763ba28e6c1db1dd114ae29591cb801a0daa8e4c3051e11471e31591c58cfa179a492c9a51249470e11780530df6093a8e0c985237f269445e51bd8dc200ec12051bb8eae031c16751b987f23cca4b9c86d12e61ad23c2c6710c521a7a3c0c7810d721e128dbc22b00b6095a8dac88d236726cc45651afa36646bc569859115ad46ce5678ca70b2a32aa8d8cf3309423ca28d7c59f0b3232da8d6c0590e06095a2dbc68f0c6216dc34f51ab81fa07f28d4c27d04e23bfa8d3c68f231318cc35041fd838207f228ac6912311141e28a85070c3146967188e2f0c31468e8cb87a4a34310448cfc819102e1b420e5c1cb006114ae38182588a4b14ac3008524a33b12f42f086f709c1466e25e855d0df605f427051998dae1c928cbc7510e9e198a8cac5390cc61d3c2c651938c7206da8c8c1c3038a00c2394c9af129d1c9e39486a70e4d463e29d858ca31b05dc0db518b8d2213a429a85a70b0d10de40782c5086e103a8c4c4e90b15461e274868f0b5a161a8c2c81510a5460e34785b30ce61a728c0c80f107145fe0d4840b915a26cc45141bb916a25ac4db41b1837618140d843fb87f60314167440988161984204517d8e7e1d8a8bdc6ff0e861e428bcc193039208128bbc76d0ee61b428bac76f0eea1b428b9c1cd03fd45c622b916ca2df07040ff516d831207ba8b5c0bb017e198a8b4c22b07be0af28b3c2270479459636f86e72141) (ReplayFast.packedGroup 6 0x20d292dc9a9117208fa92cc8c511a247e292bc0071dfa0b64113916905763d1c05983171da54956356825aa4a7476445c492992be24a2928d2171171493e45c89a911a2001c77e8227062a493691e82bca497089c12052498ab2159c331524789d614a2922c5570cc5490e3818724a443001c77e82e5244148e616c82e51e2648867a280bd0e9a47ba903c05b04b547e61ef82bd05761ab4005825aa3df0b9c16751e390521d8a8f0c4ed0061477625b85d50995476e3a191db05791ff605987fca3b723544d288bd0475472e011837ea2d31d0c8b451b1846a001c77e82d105a60b847898f45017a47828cec1e31db1268e37880071dfa00cc01f803b1e823b6425e85e1240d242e11386e5047521e639e876290d3234446282bd05761ab4005825690cb22f44d2890b08391ff611382d30575141e3888231000e3bf41138d0f1a26090411c86d30dca1b9c1378f491e821ce43f78507076e01b4136442180de09b2008c0512339001e43484211e2600443a18f470d5a3ca40038f3307023c8c43283a324410f9e43c89a2800f46c478d8f29093e21a400886ad0d520f9c14e8f43000e09bc8d892371e3500461f38869053a3d0c00886ff1e8e1ff479991cb23c63cfa3fec3e710d20a747a183811e46004437f8f4723b648823fac7f50c061ff28edc3e71e521084789822b000e09bc8d88f1b093247e41d19243057921962108f1304560e341c78ed91e9205443d491db23dd00468ee8f3307023c8c1f38869053a3d0c2108f130456001c1c6838f1db23d243d486d723de2194468896f057e004435a51ef87ce21a414e8f430dae09bc4ba89990e4a1efc27991eea3bb0f9c434829d1e863ca4003826f23623c6c24f91dd07123d2436b9237868a47de39091e991c225e64d28978a3c70c9c43451cb88423c4c8fc91caa3bb10847898f2307ca472e1f391b11e363ca424f84211e2608ac003826f10db0af491c88d083a31d1c3be41cf83a2073c018486988423c24789822b000e0f9c1378f2910da472c79183a504aa231c43488d311d6478c79983e523ba1ac415e51e388423c4c115838d1db205441b587a923ed472e1f3826f08423c4c1158f09236221b479491cb1e7e0e9c12a88c510ca242478d8499000e0e041c491f9246d472e8d88f291e36472c24f91e8a39721b42108f091e26001c1f3826f07023ccc1c48f4923963d1439f8829246221944848424a397344c11783e723620ad437791cb0e161d1c8f1877d248a1dfc33f83811069491632e880b10961b443d284bf0656161a8e5cf4723623c6c2108f2907ce472c003826f1e263c244368743247248c611588c511a2095c00582bea39746c42528f1a933f127c1a2486d8d5e0f9c2108f091e2608ac137899f23963ccc1c0838d1e463b644368151001648c28e5cf090e0e3d1c35684211e2608ac0039245057a0afc8fc80b323963cfa922d1b11e363ca424f899f07ce09bc921c8d110ca23ec1ea499f88423ca43568f090e0e3d1c1d38f3f1e2608ac003899f10ca234415f80b32395490633f8834933f3ca478483a51e460e0479983891e9224248d88f1b093e001c4cf523f9e8e472e1958ed290db10847848f130456001c1f3826f0d5a1abc15f88d311aa21a44368f29118e23b41d291cb04a548f63a18f46a4772344432923392121072918c36b23aa094a431c863002910861f3826f23623c6c7949231093e12647998f3f071a0e3c1c08ed91e923c8c0a887a9045a48cc78483a506d623ac43488c708420952919cf2923623c6c918849906323cfa918d2331e7e48c411492331e7e3ca400383e704de46c478d831f1da648348dc523990ca23741a252339e520f9c137923310ca231491c92351e1148e691c91e3000e0f9c12e8bfea473113c8f18f29000e46c41d18f23070212b460452379e663d24411841ea467237400383e704de46c41a28f1aa44b0f6c213841d1e65478e12183e6a3bb08a41d28368a37348d402d8f3f0842095a438c867002913863d78f4888cb1bd43be44058452095412b83a900b63cfc18f8ed2800f3ca48d88f1b000e1bd47a282e31e660b5c78986b905a208bc05e82cf07ee3cfc8dc8f2307b61be47a483e704de478c24c83a323b9001e16883e704de46c478d822f1a1e489c79982d505c63c4c7a280bd0e9a0b3c1ed84e11e82001c25b84051e920e4c1c48ed91e523c8c24f822d02a24894784831906363cfc76983a306ce23a447588ef10ca21a443888dd122221bc1a5846501ce03ac00a5225845a0f9c13783a506ce23ac43488c7246a095479f84218e0e0c847a3440585a2489c79991b11e360b8c7a282d51e263ca468780bd0e9a13847a086e3045e0b3c1ed804b07ce09bc689842110ca231447491e31e460e1c203840506ee0ffc76c8f3f244a48d4784825f246600c44bb84c110d2198c4cd85670f8620743c1523584520e9c12a82530e0e016c7a383231da548ce1f3826f053a0c747a18f470dfe1c828f1c22d0f5248cc1b44421a3623c6c24f80bd0e9a08bc16783db1212208c2104007800a001c01e8ed907260e1c7a48f230dc61ea41b688e910ca266441187bc89c3012c25e856509c21e0c0be87d923c548ce1d183a51e7e48c618c8f08a45f02f421881e703b246ec16787550cc548b64cd89ab12ed48ae905834aa453112c0f381d9241e)) (q (ReplayFast.packedGroup 6 0x231c4d489ab117225c42028f490dca1ea411f80090d6910160038efd044e343c68989a30de208fc37392290aca3d021fcc8311e910fde0378f23000e3bf4119830706423c6c7a38707080a23144d488b923f20b7c1708f331e8a0fdc434406f800e3bf41138f2900de3c6c1428865173222e44d488c510da3c241fc8f3f18023c4c18f91b91da530061fc8f3f10da3c244328b99117226a479480071dfa01bc78d82852462499491f4b9d809200c2436c3f91e7e21945cc88b9135223440038efd044e0c64193832524763c4a432c06f1e36001c77e82df23623cca1fccf2900de3c6c24c83f9000e3bf41428235044e219478988691e8a1b84170834507fe08ea434c74d017a0bc416748659e5201bc78d8499000e3bf414282d317322e7445d43ffa43622ea1fccf29000e3bf40378f1b07b60ffc79f849910d23c4c1fc8f3305be21945cc4255874e1c1c12a48699e5201bc78d83db000e3bf4142822705a621b45cc88b91352234443482bb1e1202cc1948ed297f320c4378878290db0ffc79f806f1e36001c77e82d31e5212641ed8285044e3d1c3a1886c973b26ac5cdc8df06892e6679480071dfa01bc78d828523f10ffe1ed8f29000e3bf40378f1b050a089c1ff8f1305a647e445c89a911a2493479480071dfa01bc78d82851e260b4c8fc88b91352089c19388691e110316062866280df08d45cd806f247249c2037c06f060e3c4c5cc91f9117226a4468806f062a48f40038efd044e0c4c9364b9b973201bc0038efd07b60ffc1fa8f131e660b6492791f8973301bc3d9cf29000e3bf4139830d1e111386378883480df1ecc03780071dfa343c68981c7244e3ccc17282d91e8a3c4c2039249239e138479480071dfa089c05e80e3006601347a086e7060a48d478488c504e6496a5a4c49123f52bd618292571e2501be03784910f660f6c57a84271e6621948fc4af587b63ca40038efd04e63c241828f13239223444d4890915e92c1e31b861895eb1244912406f9e7e13847948235000e3bf46878d131736300457a83831e66124c5fc8b9d079e0e9c1468b071e123d0c31d871104da0c44037806d1e8e18643f0884318152bd60038efd09c23cfc5cd8c01233a3d2437287b307b63ca41138ed9073e00ec1fc82411e2622e44d488d123922e745cc8457079a2d2457a818d23b718ec0db51c99e52001c77e822704e63c241878ed301660aea8cecf29046a001c77e838507163ccc2498bf9173a0f3c1d3828d160e3c247a1863b036e1c440c7826c98030dc43d94b9b8f660f6c0038efd044e09bc9348f1317363c249378868973709bc9348f130f660f6c0038efd044e0a847a186db0622476c7a347b39e7e138479482350f6609bc9138f33092648e48fc88b9135223141aa8c0107be499a582c74924911ece8f58f3f09c23ca411a80071dfa089c5cd827323923c24789830f1da602cc3d98f33092648e41ef8b0505760f3c469831113563d1c48891fa8f673ca40038efd04e63c241468f430e221ecc8ce8f450dd21ce431b91cb870a1fda3d9c2350f660ee48e5826c97373cfc270823524423c4c5cd9271a44e3cca5cdd23907be2e6a910cf29246a08d493492211e6623144d488b9000e3bf4113838507063d2476c86e5007608fa937c9a9117247e28f5cf3f046a49bc799923923d649c4789926923933ca40038efd04e64722938c23524723ca424984e1000e3bf41138d0f1a260f7c5cd8273051a3c247a18711061e3b4c05982bb0622234c7a389ab122249c41d091faa4e308d4136802300de01b41bf863b0f6618628f5c355046a49bc79992391e523cfc24984e118020f7c78991eb04de49a68fc88b91352231493451eb9e52138411a91eb2473001c91c8efca3d7124c0038efd173a300413983df23d63c22937c63b070a0e0c3fb8617036d46760038efd1e52089c1398f09061e3b4c93783051e261cfc05982bf11aa269445e91bd233949be0038efd05b647aa936d2631da549ae24d83d2a4d348d47945267a46a3c4a92cc3a107ad48c63a19230a4773d1c76985078e86498a270d2591e120c3c76982e71e2602cc92c8f0905ee3ccc270830d0a0d47e60038efd044e48ea283c2d1000e3bf41138f3f07be0aec46a89a5117a08ec37082fb1e89138679480071dfa0bdc79992591e1247e41738f1305a208d4113828d1e861c441868f3f09260f7c15d88d511a226944d488bd1212141c20f803f05f63d047a284bd0dda20a427086d0a4b30b9c78982d11e52001c77e827324b20c4c769926580b6089c93282570d4e1ab411d925324c5499611388c5118e26a44d588b911a608ec3549262a4b3001c77e827305a2089c79f83a705ee3ccc92c89a9117248ee11d890b04721b847a489a31e8924364c8890ca3f30b9c78982d11e52001c77e82270e760bec17b8f451e661b8491d8f0904e608ec45c89a9118a23448fc8f3f24620c547a3526381660afa918c707246147e61d391f8a4773ca40038efd05ee3ccc17d8f450dc21cec1738f1305a2089c931824100060c3479f849307be48ec160526385a222e44d488d124c602cc1878ed2a4c71cec0038efd044e0afa283c2d11e52001c77e8227048208e436d82731e86141c78452618ce2179a92fc6370e6e1fe212ac22704e6095291ac0071dfa0c141838f091e7e09cc91a525d8d06) (q (ReplayFast.packedGroup 6 0x203c21c8834a44b203c41a4f1b8d2611f40ff866110a1102e0c1845d081522b678d88ac8817189434381bf081607ba910c81310221b4290dc5cd10221eda903c693102a121442b51fb8b9219e42f351f98b92179a8fac4cf0bc547ae374877ca00b408c24f9004a3ab17242f151cf8d0646aa8e4c21d0d4146e63a383a8a36320248d5c44b1069102e20581a4969306045a440af832e13b430c40ad815a005c057519d901219d441a51898e161ba439c4f4986220f1a7a3c71d0ff53d163cc879f0da13d0e3e487d50da13d061b884089e7f1a0c41b4f2986e21032791c63b03693c6e4d9896088eb1a5423a819903fd3c4e0cb91aa9e13086433b81e8931b08645fc49698c42171c4c6491d92d225ac48e4ed98316063c01841718d1e18cc0b849b1936626c2769c3710785343e07d80d30061302e0b981e8980305d40f449a3859a1b420b8c21f134505ae0b8816b0061234634788d097f31a3c33b9188973313a429449ad935e26b25a4c68d08a606fc0f74af586b212ca4d1c6770d41253e4a789af126126362ed81a51227253c4d788a488e320543f0869308e22142468c63311a124460c681b491df1c2c42748eb832206d2474c5c90fa6465c36848d38f8a1f3436848b592d622d2468c6750d41232645689b312311e163478784918b1f843eb88bd8c5a1fda455c6250d3108f601f823c90cf18ac33e85e48f6714ec8c34421810e0fee46289a910f90fe638c87170c310fde3f6885085f31b5c390424184621c64210406f80de3c8c0038efd044e343c68982411e360be41fb82d105a60b8416f8f131e8a3ccc119874d10d20fec1fe924903c63b6401d81510f660fe411f88b9135223a41b687a917f23d221fccd131a1e090478d80071dfa0fdc1708f4505a63c4c16f8f3305a208cc3a683fb10d20ff492486d30dca0fe43c147b384821eca432c96b11550fde1208f1b07ee3cfc0378f23000e3bf479483a3050a12648fc88bb135623f41ea46b3893a0d12202c6a70d521e3a1d4c6e90efd0be61fb8f3f00de3c8c1f58f1304660f7479982ef1a1e344c917424187ee3cfc0378f23000e3bf411382411e921b943d482f907d63c4c184830506163b4c7848f4700b60ea4383825b118a231c4d489ab117223ac1b58005080a08fa17cc06f1e4609047a487a9000e3bf41fb8f3f044e0be478986b31e120c3c4c68ed301660b0c46a89a511da2bd41b446b385f23c4c0378f2304823d243d480071dfa0fdc79f822707520da447789911196235c3598ed3062e3d1c3a1870710c91ace059805b24aa0b0a17cc06f1e4609047a487a9000e3bf41fb8f3f044e0c24182830b1da63c247a383a900b61c1c1b491d504b509060038efd0d66090436986e70dc23d047a282f905d21d342b2877e85f31acc12083f71e7e01bc79180071dfa3c4c1f588671da60c3c78482f9075223544d288bc85f30fdc79f806f1e460fac0038efd0d6609043708f4524ae0be479948bd8d56089c45e486787ee3cfc0378f231e260fac4338f47000e3bf4359822701660b0c46a88d3134a26ac79488c91222210c46848678d66090435383f71e7e01bc79180071dfa089c1858311062e3c4c7848ed307d60ea402d80b304b6480c16146b387ee3cfc0378f23000e3bf4113873b0d5a263478483a90d663d1c185831712263c4c7698f4507d6016c05986f104b6231c4d588d30576495c16891f51e651ace0378f2307ee3cfc4c68f0907521ab4359873b000e3bf411387430e7a3c4c7a2823306120ba44d18ed300b6096c46389ab10ce2d241ed83dd059e3ccc058801502a20e4476c4b49800e3bf4113898d1e121ab40378f2307ee3cfc1d487431e260c24769805b04b6231c4d588eb0d620da24c6c305062248f4789424187ee3cfc0378f230482263457ac3a31e5126361fb8f3f00de3c8c0038efd044e26347a3830b06220c5c7898f091da60fac02d80b3058623544d288c9080a094a4c6c6af07ee3cfc0378f23000e3bf411387071e120c141878f131da60fac05982c311aa269445ec8ed06d109061208f45122622f47a3491387ee3cfc0378f23000e3bf4113830b06220c5c7898f091da6244c1d4805b11aa485412d48bd84823d141fb8f3f00de3c8c0038efd044e22f44d588d312263c4c18483051da63c2402d83a91062096a489c22707d60b6c90948d187ee3cfc0378f23074648d424d8f1307d6119a45ec3f71e7e2634436c8430f1d20c64648843134a263c3c7424193460fdc79f806f1e46001c77e822705f23ccc1ee824105b23c4c184830506163b4c7848f4700b60ea412d88c5119226a44d288b912260b4411f91cf169209bc1b0424180de3c8c0038efd07ee3cfc1ee8227048222e44d488c511a20af457a8f131e120c241d492071da50be617c86f110621df43a487811a1e344c0ec924890cb096c00582c28f67001c4328efc87ef0fdc0038efd0f66219678d82851e511ece3d983f6880b09cc79443f7800e3bf411383f71e120c3418c8327064a3c6c7898f471da60b4c28388d5134a22f48fc43f7800e3bf41fb8f13080a3d1416d8864880b21b42028f3290db0fdc78980071dfa0b644324405880a21961fb8f13000e3bf48fc926511723b4c4d4832b24623d1a202c3f71e2601bc79180071dfa089c16882d31e360c4c18a8ed31e8e1d0c38391b7118a) (ReplayFast.packedGroup 6 0x130c2fb8500a6070104071802101514c06315928aa5ff13a42c352fda54e20d297dd1c90a414be62728574a5ef1c8497ac95512ed4bce378877c9353066c4d452f18c661a72977c48d25a14bb631989918cee2642975c19300614ba631b873723df47bc29352e786e60562972c6f709b94b8e29a8584a5c319dc351434da2ce0ffc1a652df8c8615d296ec19302b14b6e4048852a58f18c434e528f8dda1372931c25d078d48fe33886290d3948be4318896a427202442751ff86e20efa8f7c6130ff1474639b87f4a393184c3fd51bd80a213728d6c25d077d46a6339869c83bb077441a519b89d214828cac6710d4126ee1e7922e9367010c02385e4935f066c4d5c0650c3126a60ca803091d31f1c47449a78d124b1a2f1c5c90bc5269611891d090db1bfc436499b8d2246524cbc04b2335265619d928e93271a1c91f423d8dce08f2057c695015d264634791c890f31b5443c498b846647ba4c1c22924c525fe13d91a8845b08b48ff4971850646b24b7c22b242525ae11391bc83e31a340f842538452094a1b7c22d06dd0dae116836a86d308b41b4436d845a0db21b3c22d06cd095e114825684b708a412d42bf84560afa15dc22b05750b0611582c0857b08ac15e42c384560b0a264c4b70991132e25b84ca899b12dc266423b844e08ea2bac6890ae9176e2e385da8baf171c2eb41f58d1a07d20f6c68d03d907ce34681f2908f1a2c42345798d1215e22bbc6890aed08fe113823e8473089c11c489392d6224a435c9a510d5226e4d2889a9103269444048ff934a23fa4aac9ab12a921c64d5887092bf26ac4cd49239356248a44cc9ab113122ee4d588ba927f26ac4c1493b932a24fa448c99511211eae4d387aa925f269c4974935935e24d249bc9af127524b64d98936920b26cc4824917922e24b243bc91710ed257648b89ba92b7245c4c94959922e25fa495c9171255139e4af84e69117257c445488592be221248ac991122924064c88900913b264444e46b593521ad2431c9a910c5255e4d4898a911326a444447ab932e1eaa35ac96f0d6925564b886b48c8b2574322493792b2191249ac95b0c8917ee4ab85fa925f25542fd4533926a14ca496c9370a65139e49684e690ef24bc273401590ee0052437c86f002921ae4358014a5b31c0c12cc22904b14b5e0c481ef8d1a07ba8fac6250d331a1c34c46798c5619e48fa52d58382081c0c681fea2e31a348b848ef8d2623ba969c63b2541219e2e48866a3fb00f48fe45078456141a789c6951e2507f634a81fca30b1a4c8c2518f8d22463a26cc4bd09b1137e25e84de8f6f17343db41598b9e0562127c22f049d09b6118826c8d471a3c35146a18d1e1a8234fc68f0d3d1a76347869c8bd717242f545e58b9217922f4c5c90bd114f6260853c89b712f426d44dd897a13722c3c6910b0d1a9634786a4859f08cc16745898d2216222c2c6910b09162e348858a8b1b1a442c648578d26215a427c693109d214e34988529dfb001c77e437f846a0dfa101c695040545be34a916ea2e71a548b941ff8d2a07fa100c69504012146349885090ab1a4c42a52b58c624ad223ac20b08e94b464049266a4371f9c90d4869846621a28ddc2332375460e3189182a2f31a548bc52cf806205ac0c581b2a59b3d0c3fa42058d2a08128d8c6830fa246c22f3c62d0bcd4b2e34186370fa2112c3fb87f5106a1f8c39892a68bcf19f42e4817d0bcd4b262758618a58f07b432185748bcf1f5c2f3522f830622ae3128687035248bc45552c58082029a0a1c143015923be3f588eea51719f42e4817d25154b0e939816f02f24b060648030a57f1a442748618a57b09ec85752bb920e22ba95cc50d0c314ade2ea8e40a56b1a3c33985b30d3d03f6377873881f703ec07e8030a56714d4958c6730b5215a2957c68d030207ba956c08122fd4aae45381a8a5534a945ff52a7901a202c3684933934e24ca476c9a511d94a963f292a38fa21fda950c7e50ff54a7e3e887f4878318bc1e043f78d2a122c1fb45d98b8e17622f1c5e323ea134c3bf523b8c5a48ea94ec22f072d4a6e3fd870f0c314a663f087f6923f0e5c48f839890e700544af887287831f641e0516d8d1a118c8b652978b8e056c2ed491f809e093a44ac91f11294a56453888e928326cc4a04433901e10cc949c7d110694a4638587a4a51f0d04554523b8b9248ea8fac5c923e94a3630286170fed499e34987e110a148ee3e7923a8783172433d9266877f0efc30b83c0a5171f642f340ff81fe0522944c19102e606d293fc68f24fd026e04d808f00614a1e34988090fda11dc42851c78b92471a942c6390369241e4d78906a507171c26285d6a503010407148f5936623d293fc6350d41300633e8c00a4fb1e6493b527b838e49ca93cc4e512a726cc4a985faa4ef1f9c3f586d0a38b17248e2527582e649ce341844b03d1251e4ca8946a4df01f40d4526d887e12d2934c695090a45ca933c1770bcd268e8cf89a288eb070423a52618b9a198a4d1c47f081a103c1be89a2a4b71c4439c5257a2d600c292ac80b1069493e3f287f6a44b10b4912524d80fa068a91ec695247948fe31185a30d3148f62379172a47719ec2f352398206462a91ac5c924c122de48f88b6a463198441a48f7934e23da917c965114f269c45352298fc61f7c36852278d06)))) (q (q (ReplayFast.packedGroup 6 0x18ec0bb91fb285a17a2a19c6e90de21fcaa18c5ef0bee1a6445681eea85f1ccc3fc542d8fca06443fc81b72857011c376851709b950a63a686f505da1dfaa13c217095d3cae0ba85e49dff3cac841905b04fe3bfa795cf2b04e60a2c7854f2b9e5609d485854258cf619fc43d54058de61bdc4194f059e0a0a2413e82951de13c16a02828f04ee3c12a02d4051de9508e1cf942182aa0dfaa0fc1390b7d5076094813f0b0d506e13b827d20dd50664048f3ea82f15842df5415835a029a888c025004e49da838d071222242541719086a2230b7c170913ea0e341c488882e52205504e37a824e86b70d6c2565411a3b20af2a07c6d50ec1176e30e85daa1db43b41f583dd21c943b689e83e521d95036091940b912a25b29dcc61d277150262d4869ca80f0b6c7cd540585064152a01c5770fd718f434c4701888a20ca0c9c85310aa1fac91041078c2a064c0cb8587020e00c2273c4b90e02139c4be8722a80319f48ea53c1a782258a320c8b3128e22c434680ef09ca24bc3208574a7ff1e8c8c253fd8c9a193c207453b8a7600c29fdc049009a179207dd3e501f54fe637482b081f703ec0e5d3e5040608040cb81ca9e2749dc42a4d0f83823c4c9f28d0f04014fde910927d90a249f442948ab8b4622aa9fac72327e725644615399a7321c8a9f8c65d0ad14fbe0e68200a7db181430a8526a7d71d7c81b52c181a64b029f4c7dd07594f9e06e8030a5bb4dd426441c983924b729f2c19322dd4f8e0e081e8a7c3086c25853df8e46021c9eec88512f94f6e2bf85bea7b314bc2bb53d78cba214a975c19725d54f560808200a79f19cc9e75329a6521a8478dc6030c0a3c6a994c64f0c9a11f499493d388fa21429e8c041264149e63449278a79f16d435153c98d8e1dfa954d2a903e925a6336896898eb4f2463a53cd85a60b8416f90e6a7970b6416d910aa79311745c853c780a221ea455c07d1155142628c85090c314f16387870d0c314f0e2c3832b0b094f0649b854ea75f1bac9d741a5830606929dfc4c50bb14ef605982baa77711b49c1c2c5081d219e8e688de89ab071c9c1417b89aa05ec43353aba75614829dcc8ad27654ede0618030a75f1ba441953ad88fa4b4297ad2f50e4911963a68464916b302410f88b4a5534c5c2bc4aa58c961a7245acc09154a308458688b5183a086c1058665250e0e845548b61184a4e3c603932f236625844c98c110c6e4aa245acb09271230845868c1d04162d8410d938f116926de03192c4916b060433285c70d0e2aa46128bff180e1f744038463265e06fc45788b1236622d449a892f12c226dc29684e32766211c2c7859b0f0e161460b53ab808e21ea9cfc4c10cc54e664ac8014954b2a945864c1f80fe048260dc47309592a965528c0d97f63082601c46d09592fee612885918452a966048b09154a11dc5fd8c1d04362aa46108c030b463042601d3b312da2254608807d087a4e7a5fdc637141628349cc4aa59812082c9d58b61181211c49d78c1f18362a946068bfb180619a49d6933aa75f302410d8aa9275e2ffa9dac43d09594ece3328698a75f302423893aea76319944c953af980e308c6108c11267619b49d6d1b312c2264a9d5c21b04162c245548b6117fe060431b84710fc21fec603873726762e84458807b079e4aaa9d4c4ad06aa02b29d3c733274b1cb495353a38e661fd29d0c4c522854e7e256833902454e7623d87a310a94e663f29398a7371c2c910539988ee4e5e428885525321fec4098811272b1c2c37586d0a72710f49c25391a442213a96bc45d037e25848d992d69da71814301846b1da54e263e89388a71f1a0c219538d8e5e1cd4368538b84be0ab29c4c8090d06111441a53878e8e1b429c2c35509594e0e40a840ca67303bc99c8576a7031cdc3fd537f859a103a9bec0ef03d94dee3408662a6f32494264532f837e4cba582c5370d0215a40e98b0496134de4584862518354de6310861d16154dde03d89baa6eb24ac461537380f619a44dd4aa584362a929b8c79d0f2e1b429b7c04126554db6401892ca6874d0c0f6536b831e02aa9b4c81510ad4d9e2748584a6cb02540c791daa6c71f7c3db5361809a136a9afc61703694d7602686f709bd4d6e07781f082170814082c105021600c29acc681232207a24d3c4e5134d4d5e3f087fa813f027c0d8535590124d4e3f0884ea6a3180430a81b6a69f1ccc368534d8df621ea9a5c0ef02394d260c581b4a68b251c4b345dba68a176a9a3c5d9268b1ca44b18698a68717dc2ba53418a4614a4376933f809a21ea99ec17303614cee22e81bf25ad4b3e0c792cea673190c0f6533789d216fa99ac79f0f32234a999c7470efd46563149194a663184c2c641ff891607fa997c461255d4cb602684dca613229c984532b8172038a994c61703fd140e27280ef261224cc28153278c621a82992c5f703514c8e02380a8a62b071c21c880f26294c8602f80a8934f03bc4d3531f890a4c6a98ec7d70fed4c6e40a8850a6332144427844f0f0e07cc2bb9317928e22ca98ac837106a198c378874b0efd4c4e2b080e2a52f1ee494b5311a392149a3f4c7e906ea1eda978c67525e14c3e165840ea61b45ac07152e7927e25da4a7c505129e175a0cac19525cd4c2e4979309916225144d353078cee4bc2982c62d24761f3c0ad91d50346) (q (ReplayFast.packedGroup 6 0x371a54cc70715312d5e05e86910d2a0c7c1918db71b8e1254383834511c2485412b805500b204445a9c12519e12a6602d8257242e23749044a87824e35f2078c0d105ce36ac1788dc305de02f4168860f0d26184434a82c501e22a1c6e38321063a36dc6d183c71b5e0e9c5b64a878d261a545ae8db305a21cf45a98da3063236dc24a835b86b62e12078cdab1b8602f4348869301e231a45df8a991b8e1cf45a98da306363494077856f1afa2a1c55d4b538d221a545a94a998d221a4c6348323063a34940778d7d157604d415640f19b8636cc348860f0d2618440788a991b8e0c84191831d1b6e34946d1845d092a016c129921711ba0d0c07783c718852a6605e86910d2a1cf454c8da316a71c1c3c7898f12ae485446e8257068e015402d81130222349254cc6910d260c6418d825d1b6e349422e8c431afa03bc2b78ab1150f04f46de40f19b861a443498be5150e371c39e80f11b460c6c69280ef0ade2a8c6de813d1af92a1e30786930c220c8418e8a871b6d034617580d0950f11741e38bae81e31a4c3488be50d2a2d74383878f131e255c90a88dd04ae227c1a380f123190bf62318ba282ef166c5f040d19b12090c32a86530d1e0bfc17e82f328ae0344715817715322a1c2088e1f07ca2ee254cc6950d1e2d5c3488bdf026a2a740778d2f017251520bbc2ff05e6034471e82fd1c56515c6c482430d22194c34a864702ee2a641c48a871072390c09a882916b62a840778be2953338ac34886550ca6104470f83e528d22edc549813d01b638d42c98bb4950f33f471e8e2b0ca6184432385ff070e0e246ae88391c86388c0db8829152105de17f82f301a238f417e8e2b28ae362412182d10d221a3c30886950bfe34bc09380b90222015402f80691b9e2a1ca368a9702ee2a641d08253118e47345d4896e82ef1a4c0bb8bbe952f1954329868f0c221a542ff841127762a5a54cce2b0caa194c54c844f07be118c2078ba2953333f471586530c22191c2ff8bad07ca216470f83871c4606dc41b8d5d152306845804a8785e634bc05c86950d22049c088805f05fa090c5438b5317ba2a44070818908c62a640f985e723662a6c5f5c96127652f76715868f0c221a542ff8ba715262ea623083e51c5a387c2398a97870e06dc11240d185e60bf417f8d890486518c0688e4b16a62a5c5f58a90974f1954329946e96ab11cc1e34a9796a62a1c348818908c607cc45991b3128e25840708be116aa2a5c54c86670a5e1a642f7857496ab04f40938d410b262f625a9c6910d262f94551813d01b6049ca328bdc950f1a4434a8b55150e04f406d812728ca2d4a548c69115222ea409e80db024e2e9ca32c5931a81392e06882430d1e035c54e40d1a8c6515c17e82ff0486519406881771c961a3c5f64e4b8ca6191c42c883717e52fae329864710ba216441b8c1b179505de0df86910d261a3c30885ff17e22f942cd918d175e05dc4b0896d236622540f881ed023a0f7c1f5818100e6392c5818387036d05de349868f17e2194c32393b317d651ac3128b030fae05da8c6c6930d1e2fc43488be50b3618442ff933b116646cc4488961023a01cc9d98beb28e218948c68b02a8e31a4c3478bf10d222f942cd86530c8e51ae34c8669106e2fda9d9c61d2765034617e82430d22195432986930d1e191c2ff80d117e22f945df859b0822103c1b883870712113c5d791f9031251ac5f540d185fa090c32a86530c1e1a3c2ff80d1177210444fec3890fed034608982fd05fe090c125822f0d221954329860f0d1e18445d6844f08c6103c5db89fd1746166c1e183c706e6099c01880b901a216fc6a0546f86e210425d6cbad28de21645de546f8ca6191c41b4bad8d22195432986470bfe10441b88387071220e48fc885917c62eb45f4859b031251ae30e93b3115a07caa32c24305fe0bf4a365463a8ae0bf417f8d890486518c09a946528d651b634a868f16ae1a4c5ae86530c8e216441b8b5aa8d71a4432986930d1e191c0778be517be216441b8be2a8d31a4434a8b4d01de2edaa32c2fd05fe1a4c3478aa3153a519442e8a94a8c7515c05982fd05fe36241689463092251a40898da106861ab439f874311c223747498ec7242a47648db82bb1bd60f7c1938ea4a8d33624a2b946305fa0bfc12186910d1e519408c8115000e519e07085bea8cb124405982d10caa194c6d0834327761ab439f874311c22a4c749921507be46dca27d44f1d49518e34786110d2a17fc06b822528c305cc0db5457a8ae514aa2fc3a51759515e12186910d1e038406b80cd28ae16fc705545d84ae516e391945992b2233aa2bc6910d2a2a6408c811b1a5633e4a2ac05f02212a66348868f153a2a642c98a96a8a70bac1798df4a8a31954323844703d1513e76383271bd551060598da1a8820d0a6c4c2d105d60bfc17e82f31b06366c6c78d871b16127c39f834511ba237c8ec893f057a0f946c483891b421b748f1544ba89639c471182891b5d513631d87faa897512c71c828d1b55512e14282931b7d512601b9166a88f47043b254458a2647c2a21c743068e510643382bea87f0d1ca1ed20b04ad50ee35386ad0ec9084623c821127a950e6a1c8ca70b2e32daa1cc5930b3a32aaa1bc7470ef550d62c2858d0262170aa16c62d0cf61f3c8ea45e98a2e1bb402384de82ef) (ReplayFast.packedGroup 6 0x34ec18b8ea693d30c541898d4a8f571eac3c549e59c060c5470b47ab85a202cc15f873f05f6513a177cbc31172476490b82d105de1d0c28382bf0016238c3c5c78b06260c34693478b9a760c3c6ed42f7844203c406882d11c5a1e2c1818df505ee22e490b91d90f5638fc193832b1b9e499469747ab8e86141c15f8d2f00160c944718dce8f17088471680f105a20bc471e86e1047622e490b831f06320c846978dcf1c7e0aee02d88e284431954329844f2706088417382ba86b7016c12942bb844203c416882f11c7a1b8411d88b9242e0aec6e7835b074e388a1adc89f04a61c1c02d8e3f064634ba17ec6910d261a543c542bb85a20bc471e86e1047622e4461898912ae02f411982270d221a4c34a831d063638fc69782fd057609744f2835b0f171e2c5c4845f16d11e2e348869308c21174621435b8d2615bc2b98e3506b6118422e80ef1b0e04f4558435b99c638ac22782d10d261a543c58b6d08a20d6a3c5c3e307ba0f8439e86850d2a117c422878b13d21ad43b287630cde20a4322c7ab0c892796370823b1186262446088850d261a544f2884316e927963498d8713ca28140778aad08c62aea502c6910d2631a42318c2a93cb1cf437086910d1e044c09a813d19fa38d401b8057010e15bc3b2859d18c90aee34882bb13ca51a45db8a930ade361c09e8e3493cb38ac348869307ba387c1b989e508c22f9450280ef0062035455149e58d2a27949f342bb8e7a1a5413682bb0dfa1e3c22f8b4b88c22d2a17ece3d0e7a38ac011826704be0aec1ee8e1f06fe1ebc8f18e4285771a4c34a8b4d05fa2efa110c0f101a20b441108e2b060637d41ef82f71172485c8ec91691c7e0af415d86ad001602cc12b8d2f0652373a17bc2270c1a183c30885ff047a08e448591a50076390c2b280111ab9088607882f704412f0e11382d1047a08e411d803700761b6c37286e1178a0bec5e342f785a21a4c34a834f06a20bbc17b88b904761b845e183df17bf2ec45a68bdd88b62efa5e3cd191ae63b2c75885e10bd10bde3a1921723b2141c8b482bf1a72002c18788e31bb10bbe1688dff05f6384c370873d0476230c4c488270ec5088607882d105de0bdc1108e0f0db608ec45c9217062e34ac1888ba91b952a6602d825684430b4454c80e524ca0c4417d82210e7e37aa54cca9905f60c5c6a44bc585f63afa5e1c2fb1d252a66168875b0e7e0c4418b822085ef0b4470b8ec11d2e0bec36d83df1d8e08ec39f8a9885df03c416882f71c2e3a5c17d83df1d8e1cfc37082ee9533504445c42f785a21a44349870b150e1e9418883170e7608847098dcb1a561b8402d823b1172485c12983a71bf508861108d491a721b841ef82ef857a494c11d42218166499415f8deb11aa1b848df823a81e3034432a865301e2369c11082ef1b8e2a646d5834f05ee0d4c18a83171b66103c6db8d2507be51a45494a99950e0ce454c4b578d261a3c5a9cca51946216464f4a878e161a4434987470f490bbe6d382d10d221a3c3a182ef092210ec1a88db3060636ac5438db716ae34940598da102262d4a5abc4910e861a4434a80b9064a368c3838b570226044402a920d04ad2d5e6d08343001650f2543c7870d221a54227916906660cbc8ec80b900d22374088811306850bbe6d386550ca60bbc6db8a871b560d3c17b8db3081e0f7c5dd4a878f0e1a4434a833906660cbc05c8069150e0442177cda705a21a4c34a82ef1b562f0c2238db316ae0f6c1f2848f076236b25e1c2d11b4e0bbc6d184470e0e36ac16886930d2a36cc5ab83db0946123c1d0920d113d0bbe18682ef0e0e368a5abcda70e860b4415e91d911ba48246d94b538232505c6de48e38e0e095a180c0b32885088606b822101a236fc16886550ca60c0421d8351277603745e343018442034434786951785088618080f101a21a44349868f0442238c5ab875b16a62fc45f28aa30b36519c6de4b53869e2a66223830291c7067c168849106a236ac4718dae84430344078819f1b4e0b441a98dab153208845ab4a9982261cfc1a388e111ba22048ec82bf0006002c059808316a63492180c0d11b7e03c416886550ca62a646e1830105f62d5c9dd80dd01ae2f145e3cd7d03b635446d58daf073e0e543d784ad092211cc1bf802311c60d140d088e119e225e490280a8978b05cc10b94508ee31dc436848e391c60f62110c2211af92d5e0688b571b852f0e1128d7c96af0bec6d583011b661a4434786110d2a17fc6d7849f01ba035c06680e116ae2d3c5e38bc5152a2f0c2c980ef1afa36f4692822503b616ec0888097036d2d5e6d58db31b5e127c6df86910d1e1a5415782b704be04446928d7d044a06b4052839f0b761bc46de84dd02322d5c6dc4bb5817204425abc4f715792a666df875b1532111c6d948e3868a24044714a999b4e0b4432a865308260c0c1a7835116ae103c6db8a9907be2ec25abc31505de1bfc6e34a998826369c32a86530d2a103c6db83df08b62d32177c30d062a0c4c6d18dc71a4a46dc901850681e3034416882ef05ce36cc6d580f105922a645ab849f1b5d2eb606b822496af0bc46df82e71b560b241688b569753016c5adc70304ad2d5e6e1834511c225e436a87210d221a4c37e86ff0f4a371a54cca991b460c7418c8dc7108636da54cc6910d262d5c6928a992522))) (q (ReplayFast.packedGroup 6 0x36ac1398dce9ad735ac6d182851ba935ae13c82711b5d35a66ed8d091ab31c446aac06304d935466b182791aa934fe76082931ced347e28388d7121a107c1ef83e51c5a0ec470f4d1b9afe09e46c54d198c1e18441e34d159cf609e46f84ce59a32339468a4d19852a0a447384d13903a1a4c3478d1316ae217c66d4d13903a216c5ab4cf58e7a1d92674c56f22f5339614982951a052eb634786951759338e32a86531e5132a66d98e2b04e23762632cc651d3620847494c2b985609e44138e7498cb209c4118eca9857209c71e4bf180ae021a5f1c35109592f7e32385ff070e0e248fc4bcda4a20aea17bc2f71c56124c7114b6d8f521ef25b2c69516da116c22c845516c92db63498695179a30cc2298b6c979b1a4c34a845108ae2dd25e3c9091046108a5e2c4a10946388a5e1c68f0d2a05cc1124b6f858a10425b4cd8f0942362a5a7cd8f1b0e127c6c54b4d804e1b42502ce61094a38aa4f2c6930d2a2f7c349869513ca2d3c2308bcc93cb1a4c34a845308aa2d72485c60f0d26184434a848f064a0f123fec46308be2dba3d5c6930d1e2fbc42d8bf085df0164471422188ba3172078c48f061a0f12068c3a7113d00ce2238032816b22ec46f8346816302cc15f403381a203c4110803301620b4401b82391172485c8ec88bb11be0bbc05a434380b20962177c347022a0bbc191831f1d2e3a9c24a834485df482469c40b58672089c1688303016a0bbc1a18a870f560d1c08a8d4512e2349a3d5c2d1068e044c08d86950d2202e408880550e8e1a4c34787a50dfa095c6f1856127b50d0e34886930d1e1a5474b8ded00b2094c12b83a10d5a0af41ed83df1d4e123c24883430226046c50242ef8d221a5417780b900d204440898329064a0d0c74b84951d4d0bbe349869505de3a5c6a581150ffa0d0c1ed83e507be124472c8ea70762123a05acdff1c2e2a1c70789711b960c9c1948e031a56125408a8342816300cc110833901e20344058830305a21eac70b8e971a3602d416880b71a9649946f680410d261a544f28ec10db608ec45c88bb23b2237c3fe83db07ca0f7c72c8ea70762242a502d4171d71279603182a30156147475c8119153d02de3488695016d1eae3488695150e1eac7078d1513ca02dc6a249e5950e49941778de68f571b6c11d88b91176476446f87ab19f2341c4f28ce524ca1ff467a83df064e34224f2c345092a0cac68447ab8d221a544f287ab016f02e405b47ab8db608ec45d88df0f560d124f2c6910d1e1584a0f47ab8db608ec45d88df13ca0d1a177c7470d221a4c38a87a481630bc4019822101e20b4417788bb11be02c205ac1351b3902c6168834505ee124416886930d2a0b1405882ef093e22e45a68e65242e0c7c24783211a960e841ad40b19d2e0c8473f4033844203c416886910d2a1eac01980bd016202d41a28a0502220c7c02f8d09092a341a502c0f104421eac168803305e202c41a282c5140a0bdc1a28b69093e2d325b4cdd9063239fa502ca0524a20bba5a6ce6506323752502c78706721a4c34a82510e0e227c19a83a11217123c248834485df089c11e82390476242c01d86db0dc20bba4f2c9e51a72046474349e5893e39b408c8d348e0b076c1ca42f7892a126473040b18f560b440588345068e045408d8d411d0e125418f8e9e81630b443d580e1016202d6089834681631a4434785be806703c411087ab067203441688303006622e4460921723b2255c494888505ee2794373803f016202d450284f9169a15843824b4d9c163a1c3a1850722d20afc6a08e9f0016238c1928de2940b1a4434a84c90a7e1c141a38113022a046c6a080b90222015403488e31bc527a63a182be8e0b1a4434785b8816b01cc348860d0d1e17fc27985230ac216fc089813d0256021c02b8d2281630b444f2803f0dce1d6c3d580b505a21c1426482d10d221a3c1a3811313d202c42cc85a3198d27a6348868f0ac216ea058c6910d2a02c2382c6910d1e1a5429f8347022616ec38280b19c16344c3a18507057e350405894548e0b1a4434785a10b2a167c65440b7824a515205ac9e509e6132c26485c70cd627a43a18507057a0afc05b80b50d0a0d1c502854f1272250449688070f261e3c3828574940b1a4434785a10b2a331a4f4cdff068a127c6fd49e5969a1d0c70342f7806601342b286f32446137427982f717862792019c239006608ea4f2c6f3009a159426e89e90e86488c45c88bf23b2227415f8003140a05f44f242f789e62f0c4f48743006e0bdc929823893d3383c5b489e897871b6c37f93f504750bde2798037047222fc46088c3113a22144ac82f70db62ede37f872285ef0bdc7078b698a22382c08d834685ef13cc2e882bf05ee002c043811b02fa35bc2888d6a969b381c7418507057e45a469f800b1d3a238c1928dde940b01342b2922309ba174417b89e999f2145c70742f7857e003c0b340338dca1b6c37386ab0d521b4c0198003000a00dc01d82f7057e235447689e91d0635a475a838b1c9e0f941b649e98aca13744f280111d8a50ac68f49e599d2145c6b747ab844e0b4447088dd237e476411e82390476000c01b803b0da61aa436d86e50dc20bbc17882bf05ef381c6ac8e1b0aca17849e342ef978e3afa110c2f705ce03c417b8bc31172476411082d105de27943d5926513d2) (q (ReplayFast.packedGroup 6 0x2ddc07883b113ca1eac01984910ca6191c41a838b1a06195432381e8876312445bb89e50c1e17fc6898b4f01e20c341d88cfd07121fe21d8cb77092227946898b4f01e2113c01991df0761344e4f2883b092200cc681c13b06c133f667e8d031b7e09cc6f34d0385020a346d14cfd9baa39c413b8dae96ef27945bb4ce599ca3a944348e0305b236dc678c04b2825339616e82e51c0636dc05e82cf00961ae41274aeb95d635f25b2cb65047d323644c897695d7361c1698d8293cb183c2ff91cb03be362c0ef89e5092212946c880f11b0d0ec634986951b2235f46c5848f04e60ec46bf49e58922183c308844f04420f1c1e1825d070627946468aeb07a2077c6c54c8d8c2217fc0ef81b495d71a4c575845b08a62c7a575c6930d2a2bac22a8af286db1ea41b64c398d261a5432385ff254a10cc24747ab8d261eac42e885f17ed30ae183841097bf2eb40db4bc5837e4aba5d6c6ef05522e9e022824e96fb0a8c6ac40f18c1e1a4c308869501e12dee4ab897496f3226443f4b7796ee39fc2508e6496ef125c24d8e6096cb22144604b4d8e722b06360877e952f15bc44480f484d70aac1b0403380660d441358b5704d600cc1a886930d1e344c4f6ccdf10ba3362135c033088e194c323826a85ef15bc56b42c79afa35fc1398d8a84d70bec41b41ad85920b1c1358b4d04d900ce30785ff0ff62a5c11781ad0c1e17fc019826f0ca61944560847305ee1c4418c832704da009c17f87591e861fda17bc9ed1b9e06b456084731c462a5c30785ff0fee0e2470f83a50066111c17b81ad2546194c32a93bb05fe514c61583e5186127b654b82ff13d927f6348868f0a3a04c42e049ed8066111c0d68ac108e60bdc4fe8827088e06b45608473089e183c2ff92a30ca619549dd87f70fae1a4434286930d1e1a5463b8cdf1726332c66c8c4d13da334a560c1ad088e12b254bc1ad088e00cc137944b1ae61c4454b8063183609b254bca97158236ac1458cfc95830a441428cf0952f388c6d782871a052a2e28e80aa940b0c6425649fd9cea09e46f549eda676201c3ee81bf0312199430e85c7115e22c449a892f0ada50c2485cb651c46373c1408e3885ef09bc7158e6105260a4413c8e8b1a0e35646ec41ad93fa1a5434982f713da38b424784471c5606b45a7803305a21a3c4858d7306320c9419383b11bea34bc71f8ba71c3d27b64fe82f70066281448589ec940b1a4c34a848f15822a5a485c447035a2d3c17b8a0512163642502c1ad187200ca485c60f0bfe09a418c83270fee08bc329865112163d0c17f875893db111c0d68b4f13fa0bdc019944b1ae62b044f683b1088e0e5c3e88b5693db39941428db6835b06b45d6490b8d261a3c2ff8c8c835b111c0d6883b978a28120d6c03305ee27f4168844710762b0430885ff1216518434a869116f61a3c5bf89ef13da195432385ff035a065409a8a8b008203842cd8b7d28562de404b85e50b762ddc7564ac184de1a4c34a848f17be38b2485c2d10066111c17b89fd107609bc349869512162b042478bdf9cca09e41488d68958300cc307861119ca08d41b98ac11cca0f1c142829104ce36dc684824b17be0e241c38b7d0bd228bc7548d670baa3a72672c6110bfe5184308860f078a099c11884470caa1a4c34785ff035a0e540ca824b16fa323651e8a3310b24a9451d4ac1806618442ff83b11ad62f7c1c483871a2a06dc6a885e9191a175456080b719c9323673482791bbd2b063488c8d01de04d45604ce59a4e09e469a490b85a200cc22382f713fa20ec34886930c221a542ff8e2b1c5a123c48583b11ae62f7c1c483871c8606dc6ae85e91c6217546468135158202dc0778d2e92171a543498e2d091e183c3478611078a242c70f8319064e34bc6fa8e3f174f347c1f28c5710b2317241dc6930d2a2e9c7158e2d1c4638e42478281052e0e846e78cfd064a0c6419383b1035a34bc6fa8e3f1c3e20ec6ae4ba78d261a5467281ad152e123c1d08b65064a0c6419383b11a7e2e9c1498e8b1caa383c6b7883b1a892e9e7308d631a6a37ec723883b82a2141c1f2883b06cd2d965b28dd504fa39c25b2c2790526379a54bce6505263a824fec4470caa194c30785ff058a10445b283890ff2194c2238655058a10445b283870712093412589fd06ee0de411a803304de191c17f883903d2033406b8bad152e346c5d380310da21c2c6ce4d1b8d821b2401880970e7130e668d8d86974f1a4c3478a3d147621645194b658ca6111c32a82c508220de411a8ba707b600cc13782d10c1e17fca2583031ae630e43748dad0e2209b400b80270da21cec3fb87d724462eb45b28d7d0dce00fc92588b923b20af46fa828719f136b605b8dac84d71b0c13580309b5b2a1c6ce83311b431c4413649fd8ca6111c32a82c50822183c2ff8b4f175a27f461c4d9d80c6017c1984c398ca6111c32a82c508222e9c019826f0c1e18442ff944b1ae61c441368063036e0e2c3fb42f7888e1954329844f2706111c17b8221089e183c3088a1f078e0f0c118826706e603745bec0cd0061287e3498695143e28f423089ee96ef2df42628b7696cb183430786110bfe36e48d282851cd11ff60778d2284431a4c34a8b6518721ff41108b8498732d94349869516ce30e46c4c461184d25ae28388d5237e25aa6b9cd6b1c46) (ReplayFast.packedGroup 6 0x296a6d3c21b087a05cc0d8813709690d7610d835c9b2336445364da388f612c26cdc62d28013646526875f1419352e33e8d4a9b1712f426092b09aff18a433891d48b63130425f85b10206161a1aec35d087710ec25a4d738fc251326b7c81b0cc535ae3488c649ad3007c35e8d67854a093a697c661106d25fe7828d2f12fe416c1438f0a9ac712f425f86390a4d35761a88c1a9ab3110c1ae84b4880310043314ce58fda3392632c6830982172c6324d5188c24d6a6a5c62f1e55352640486930982172c34181c10cc534fe33385930a5e4f049d940a1897a12fc05086390a4534ee2c893a09a5f3c1478e907504ea42aa695c63b2549349e153891e9a4b0a9c8ef4d1f837e338a68cc62d1a1319f42f24cf98c76172c25f87e519cb064430c4ce3a77207ba670c1c113dd33263418c64992706641e34c7585d21dfa632c80f038e198a625c637270130e62258c198fa249725d7c7d10c764a625d1c43d095d262e05e898a9723467c2064b8b885e090c1cb4b77a86e1dec3a4884e96c719c42f245e18bc2137a5abc48326352d3e396934e96971c2c3a786d095c318cc3f0939693fb0c9415740f187c2088425a80f104420f844b1c217096903c6019896301e2183c2ff931d1169258e1f0822107621eac41dc78b09591eae41d87ab1bfe0b7c6d347ab85aa1eaa41dce2b1b560b646fa478b88da21a2342c0170042038a1d8c3b10d0a0b7c1728e3c8d0b36ac1718dc28c8f0cf456242fd809a1bcc91142c784ba0f12110c22106b20f82110c78b04420c4c1838033058e12a417e86911a461a1441d42fd84420b1c254878b060e00cc34a868516c10b1e34a80f105fa00cc3c582c70ca6191c025824f0dea1be441c8c6517050bf60198221060e0c4c3c580f11812258c16382fd0d22194c347864713fa03bc647804b049e1bd437c883910b2324a4fec2fd04421a3c0788ac310b230e456342c784420c4c183830d07c212a45a7822107c212a418682c692c73494695478b86aa0f82110c22107c303c4329864725262d5a110c22100661a541aa878b1cca2d2c1f08ddb060a27f45b0478b86aa0d6411080330f1627f418483051a76376c4b18691153e03bc5f049fd9cfe1954329840f19c91e2e1aa803317421e2c4b1c3e11cc91e2e1ac86910f1620ee60b80ef15510bf611080330caa194c17e835906aa20ec73f8e6512c627f42078ce517420f8469f878a93fb0d641848d3f1a75258e73f86550ca61a4c34a8b5d16c60f846728b771bb520ee17e835506b200cc348869309520c1c1898ba31a7e34ac6928aab0ffa3062342cd8f1a92360a1f1c0ef16b90f86140827304fe3a846db8bad1a110bf607883e0844303c417e822107c31a4c652422184420f8417e80f10d2a2e0417e844f01e2183c30883c708c630d217ec221089e2e4417e83e11a320f8c2308463185d0f8e22783e11a320f8c1858ae087c7113c68c86951b9637ec1d38b6a87c30c4418288431c2d0bf65c8883b06b2088401986910d0a1a4c34a85ff05fa0c4418783051bfe338470b8d2b1a7e2dd45c48b6307c20f8c20c85730ade2e5c9458b8b0cca24d44b193b285fb0d6422786931a322e8c17e8ab10b36312c1aa86930612382c6fd8dcb074e2ebc13f828119f227f47074ab19576117455842fd8d221a4c17e8c6897231a4c34a8b91172a2e4432a8653089e103c182830919c60d64625c693189e34fc63a4b918caa194c227840f060a0c241858ce306b22b8423186911086352c62080ef155d2b8634a8b6b1086312a41dc3590442113c32a86530d1e1a5441d8ce3081e0c241828ae117222e32625cded074e39da5c8c68f08c6311a570c6910d261a3c34a8b9115c2332462580ef18eb349c1d38d3490770d6422786910d261a3c34a883b17222b8463a8cc9189603bc68c830f060a34aa41dc68f0d2a2e34347846118e1088632a8653089e0ae4207883b07be1a4c63c883b00661954329844f0572103c110835907be34bc6038d1f1aa2349455b869101de319a6a8c463089e0c3c68c8c2e9a930b6416e8d7d19e2366a6a2c6910d1e505a697c69516e520ee6978d3904420d64730883b174634fe3498d3f01de2b9269fc6910d2633325d1c6930d2a2e5241dc6550ca6113c15c840f1a3e20ec18888431d2d2d2e34a8b589077113c01986951a3237641d3883b16962e8a697c6550ca6113c15c840f1a3e00cc1878d191bb239841d38bab107709fc13982811a0e36cc5d68e8a84431954329844f0572103c307861104420f1c01980f118121954329844f0572103c68f8311061e349462c83df1d2e20ec42186910d261a545c28c9501de2b2241dc6910d2634bc41d8c949a5f1a542308b809a4b34e416c82dd1a4a33c46a44d1f889e183c308835524c608825b4c2a7049d20ee2b78d8f028e3a1a078c0f110762da25bbc305081d20ee0788b771075346e19382b49a2b08d4119841096ef04ec5bb803309220d82078c43101e1344e3ac86d09a07016ca1f4971845225c267ed251047d30ae615840c936f04dc4db4bc380c6029a4f2c233059e1b2401847ab85a636ca078c9e501e21eac1ab8b7716d12d3e6c78d231afe360c5a78d7c96ef1244307868f0c221a542ff8bc3044a06dc15587fa969f0b6493247ab93ca20ea078c9e501e220ea1d8ce931c560b846d940f18922))))) (q (q (q (ReplayFast.packedGroup 6 0x166c99c547781de51c2a3ac1151ee151ce4d483c6832b05bc0ca5471a67217dc2bc546f80fa01baa36c5350b4e4d9a7b6c1bf26762c4c7b68c408fd711cc9c24575916646cc4a389610fd615d29a2c84f10a21e1c227946303e218fc3218699268a15da9a1c59b0cce1a644b091b312824d0a930c6d1233e4982a35c63f0d3151a63f6847710a94d0e29780ef2685515e0f693390c7e25044b091f4a80722cc8d9894712c2500c3c39456a8cf03bca32c1ed28c722cc8d9894712c2500aa2bc47b10a9514e06c8c88a4af1d6c69f4f0b88961f640be8f0b106503fe1ab80fe83eb182c0c79256837706ec0fa530f839e4c3c01854518b2e3242a27c2db1fe1512e01b85e18dc208fa028c0510bc150fe37d84dea3f3256c4674bdd88a62f722f2c5e525ca47e2a1ec8ad1789027e0b9809ea86f062422b81f2a84722ec11f4c3388b630caa0fc45308b6318aa0bc27b05dd505619d8beca827124c24c90029ce3034c7385411892a40baa04c4e9122d500611a823308114fee034826ca7eb1bcc37891d49293252445b81eca7cf090c162842f06054f6e360877ca5774aec1f853d580be00c258ac18103122c529e5c55d26c14f265f9833b184546d68da81209cd31a046054995932a39a454f53c78ebe2ffa9e0c1bf1aa14efe373924aa77710c40e381e8a77345ac29e53ab9e8a48f29d0c25d0fda12241e353839a2208b29bec4cf1a951a7e2d4869e89af135c6bf536d96622ce42cc8a80a6bf250499c4d8988c6362263ac1c718e94d6e0df808ca62f14bc98b4435886a07a29a7c7a3198d34ce7358e21023234ca9a3c34117d94cfe1758ec6a46b0b4498641dd8c5219dc0ee9234a40b18c4902533786061d6c2a753298eae14f22fac0ef0a5e19bc34681bf08a6200c0f89223115e17d449a531d81de047a98bc5950ae94b3e304884ea58743ec17390d6a56318a491a52958c6213a42d68522a3c312fc8f052918b3e048a947c80f081e10dc166877e8973095c25c88cea517097472c527b8c524fec35d52638b5a13a431893ab1731494e06689a8a4471a34911523d8fda213a911c52f01de165473281ed0be6482649a88aea40b16b434e51e38a5e02328e5c873119946962d78514a31b02040d443f987f209b26b7c6cd0d9213046b74df582e6027c6fa4e3f854a480257dc1751a96085c0d880a5008e38fa53ecafb00fe29f28bdc05326991366a0284d884d71bc41355173a8460e5a785c67d0bd6471c785932c8d7f1afc365877ea2d3456c88d82df21451aee314923525ca2d8a31ec1d70cc5154635d93c88a9b153431e8550a2471444947511586aa12aa558c7ad10352ab6558846108c62ab2815c05f014d3bb6776902aa1ab0bfc3c04eed9f36068477650cf85ce3b1a802c6f7267d3db60c0937c9ecf200c4008c789e570ed41d986189e531fb442a45ff8bfe198a78ec693237602f43318813059d3c2e37886f30bd53c1635d86c70ef52c6e20c8b1a9d9714bc98c4e038d1a380a276c4ed0a513b1e05e80e29cf719f48e38e7a9d8b13c42c64ec1901220da75cc10d0061347e22e8d1e987b13ac38d4c2998524cbc61e41958386065275ac37108120bac1ca4eb1957603bc6344ead86e210241ca80bd0096038a754c75f0a9d054e0e0916f040202e40a94ea7942a285c0184ea58a4e4cdc2924ea1842e4cf274fc639008212ac1e381371d3b0a7c74dc06301553a2e2c4858d09d2170a741ca9f00fa2f4a73fc419163939ee8f885ea9cef08bc1ca4e758b3a2b3a6f5c62f1bd539c68c892c29cdb086c315c3590955178e31585e29867115c2298c32973318c42d68b989cd3265419f8ba09ccb14bc07781ed262e15d2730d29502452dbe22681c7101e2dba72cc47f23fd3956314928a9c9f41dc29990ce9c97120c40a81c7086a4e0a723cf7f1ece0b647b643df87be43bc89183e5227d0f7e1ef90e707ba43521efc3eb07be448206ac4bf0b961862065c0cb01aa00c2721c311061a215a71fcd4b0c5e4b946f54e3d8c0a4b3a71cc18b02b138b6301935e9c4708d411883c49c3f441488785d51f59386e29485230dda21ea70bc05f1c2701040554e0f9a9619f43178deb0dee4fec26e4df5838a070c0b981b1008237d2703c1c3046a0dfc36691909a6b34d46998618811b171c33589348117022c000808c9c0706fc9b64dfb89121fb40c892629beb076407182431be30e7c1ca87af06fd27ae084918e93cf279c4f58030836727dc4fc8030812f063c04b81b29817071c2188c0a9bdb0b2c16280e29bd705d48e24de789024fba6f1c48122e5377e22588369bb716bc97f4c75887249ec024880f086e103c16580e2922f040c3d1858a832f19ac9df4153832e054c018426b8e9a31d20a2c14504d5010e02194148bb719942ed453385a64f2a25dc4bb0a6521de25d8916897312e443b4dbf8d2636fa6eac43f1b5d178637b85e0936f0a7c4db4dcf8ce650226e5c633253107fe0cc81fe847b089c11e4dc78c3a19949a3420f831a083a2dbc6770b6d2d8e3148b628427084c994453b8b161624278853a841f083c91e45b7843a16da488c2071221370e0e68695101e19fc3314dbf8b9612fc31d87e10c3112568028493092a40026dcc20903824f52108c1c1042136de10d844506b212d26d7c7d1106536b6878911505aa45326d5c6250c42) (q (ReplayFast.packedGroup 6 0x1d160e38e068e831874a4041978c3e065a320c1251c2d025e31c80968c4719ec98241ad846206b22fcc683262914d61048d0e899f166432043f38c3e253a0d1c01503d61a5c08982250c4a1a040d191b312c2133c1f986370fc21a4c23d885510a21e7c32e8661102214d42c78a5514a63d1426894330ad114d634c93b30cd2331452b8a5911d219e21f9c7e107e5133e0d191b312c200543f081eb0d2e044c112862507e612ec34c93b30cd2179c66243f381de166ca0141a383d61a5c0898225002a1f840af83f30c6e068c5e2844f030206fc0f680ef1eda1fec39893b50fc221543cf885106220efc11a8a552441068e3f081a287e700543f081eb0d2e044c112818102be068c0df8bc503da113c07781df07e612ee2d18caa87e71a5c08985c1195601f49d4806e834752ec633818101de07b40f9863f089e47d442a89610f0e4d7a0c3c669132501e69988854802b00545a28015099e07ac34b8113044a01e42228187297e0fcca5b94a703450fce31b8181037e4cec0f680e501de462c9528c42830f07ac34b8113044a01e400a84cf02be52f42f38187034746cc4b093b319a9061ea5e8445030206fc08986810d2e4cec5e281ed1852113c07280ef030e14d46ea87d1095a1db43b988350fea202c0d187e5254a18043028f490b19068e50d8a190da22d2c277858c830f170462187eb01cf02b403740798c4a060400a84cf037e1a0403c86370bce039c0f688af116246cc39488a712c2061c2c7859b14e229d466a949b0a6a51b427481a3293a1cdc29094990fe9068e31b87e52672493a073c0e501de462ca4d40798302005426781bf03d61a5c08982250a7e52f4659807d0bce4ec44b089652366250445381ed134e039c0758cdf0c4a06048d98bc5089e068c99d8905037e19a44018a6f14e633542e3807902ba380c4358873087a12ec47884ad0d621d141a8836b184a10641f94187a7661a643348cd6802b133c0f586970226089451184450bce00540c38b3b0c3a199426394b7167115d69e184ac898f11840df80ef0b3615d20c3c0150c6e07ac34b8113044a133c51185e708c2201c99788b71372061ca368787108e1f6c9514187830e166c52a8a532595061e0c08637088a11840df868119c6297452f87d1106620d43b992a70fc6061639587f2802b07ac34b8113044a133c51185e708c2201c0df853f0d1a35444ee89d916762cc42e3861d0cca168c31189932862338c4b089650bf2061c0c291b3136224b4499884703e21d040738877002a131c03b85009aa3111423081bf0302189499788b1114e35442d1807d19c6068c52e8a5f02b60384a604d51888a29045218dd50fa2473c0ed80e10fea1db41cf880b296115d66a894310ae9288ea56949e8c47188c0df8a231aa152b642c84cf08c2201c0df86810d1a189499788af236622dc3948961137229ac53685e72762334c31b85c70cca4ecc49a858f0b3614b4a4d946d0f0e211c3ed87f726731fec3dc87c90faa1caca4086d109861d1c2b44c6b8c46288e2d180ef2959133e0af8c7902be2c7442c81eb0d2e044c112815f0302288c2678c7718d6111499c8961276652dca5d5339a672319ca5bd18b28da528462fc32b0959133e267942d18ed288e312818110b207ac34b8113044a057c2f38a251446317c63b94b718d601f422293b312ca229c07081a302b653066ea87d10eda0e641cf91cf0fea1ed4a5854bf8f9e19e2614c07d00f630a43f58bd6a97b168c65954b98c5a52e2a5dc59b18cd2ece03d8bb2a9731f3c92754b78b46317a8e4c601239152d6558881b0f6a0e62a59cac510ba2b92a58cb4f23bd34560e3880f0872345434086090c1e1f8c3ef866318ca45dc29b88d31071057e0af94af8d0210caa54cc9119322fae2cd8949a9562faa2bbc0ef129215da9a2d4ab12c1057e5ab815ea633214422780ef0b364d142f885ef2632190c954415f82be085ca54815f042e217ca5154ad89ca15d2a55c59b25bd52a6a51885d19bd32d6641885d1969529e2cd8ccca6d3120c9b44bcf8fc61fea54dca9b00fa2f3aa52c72b0ff552663dc949896af1f845ab54a3994a2164651415f81b21a5c0f5822508e2057aa4fc85916854ce62cd91b312824b7c4219338a933130ca40415f8d02057c219931d968621645a2415f83d61a5c112842b08da4e1434085e7086612b40af833929324c74a4d949f29424ec6a518cd3276232c2a51c66910b2264c65954a1a3160c5ca36549f830225944538625293a2164626949317e552765fa9493189d4c76312859b263a1a649d9866919a5526e666885919955266571885915c9525e29a8ec4a8a35144640549380f6524a8fdc62d23f5057e2358371085610241df8305095901e603c815f03454c764b68895263952567178662a9270f3c0d452df928246cc07785f783e607c42fb92dea8f706040f949a388fe51ec4d154098b5e5022a48c6f504861dfaa47c5fd0a415236025933ea73f172c9cf548b867e047aa43d487190143ae8ad90eb05ae443aa44c6f92115521e2d18ac49cef08d473b45ab820616aca42c5350b11520e44e8926a90319942eb547f8b9e17341bf534b8b36310298ec59b26393ad605291929d5b3ad47564b9d85962e7275cc59b2695176e0ad85da8213042475c547d8aca20caa3dc269066951e64918976a673) (ReplayFast.packedGroup 6 0x418a600c62d0cf64ea2308c19125123a843018e9e83eb01ec310917f1789027631c81b1036a07a404e861103e905ee0bd91911801527600d837ea9330a2c13f9058a6c742e4139908a87e7167c26283f2a55313942cc80ef25510de6368919f0f920de49b151d787ae475c6fd5481806a1b5c27e85d5099647fea3c8724a2c300dc1a1925122cd3b4e76990990dbe425a769c6e70dc245825c8c75f1839109e213846d27091a7e339869e88d711ac8ff87e506e23b4c213924f0ff61f540e38711172151de237820b095d51c6236946b887a509a0a9c17902a512ae23c820b0955518e1219431969e0abaa11c5a92909500e33b9402a82719dca08c6332807083435053578c664d5a76cc217275603740668ed8a783057c73453b1831a4eae0b98f22995b121c65653a9906a1fd43fb870d254d34be3418d2ea6fb1de4224536b8cea10ca9afc6330fc21fca4d9c60b0bfa06da2f2c9b30bc94ce633889b30d754cc63ea86e90fe91256a08849528264082689c34511c2485415d4acb8fc2215254dc5cb0b9a195c32c8d128ba71b8c2e94a7d94fa2a6c040807b159529f653e8b2ca62b1bb426f40b18e7e02c2982c54509f21322352d1d912dd18d631a86a4a4ff0b443bf45d38baa47742e987c2a43b175490e91dca4eb15bc4a745a58ade1692686c7a902a23432479c8f307ce49be41087bc929f32444a78cc6a497217c610519b8e7e0b02036c24104da01b430c508390421d825e6cbcd047d3a9601f82db1d49408e2c685bc8043008400c80aa9edb400c1388fe09d73008400c80a69d4b1b8492588b923b21cfc4c14e239c4600ec01f8fb49c473e7c01e90889c2f40ac02f92d50221381e0a881649bf71ea41b546e58dca00ec11f4d978166141c07a888b11b1365636d823e98cf0e946334d8984e608fa6a8c8cf11b6343e12b800b057d335e3308204834b0f340d24cc5831207ca661c62724dd32d633385a123e932b60cc810f03820812655c22324fd2e7e0da936b03611f060a885d50f5205945cf87c0993b0594a4184cc992b05440b04c8598d63a942e14c7d805a007c071402b805600740714c6f8d061d243a5866303b220d2636c6f7265931ae31b86330b8514e629c858c98d3502c08f4c67a42e34441a186af06d5318e8118fef07d6404a0a9c1db02a5318636a870309fe1c8a62ec6d912e231562648923118d314e373942298873f241698ff081a309e40684c338eaa0b3a614c445042e1a0c3e888350cc249d260fcd951b2e198a25dc59b09752ce634a81c1273d07d633081c303e911de23b87ed0c5a4e5a539c74d0e92103a537c63b0fed2976836908304fa415a52ccfd71f0e17547e643af8fba0eba52bc683101e10e441b4449889236ba2f9c5a7233515c62f985711269294e2cd94ab0af225844a04a238cee087c35049d989fa13224d8c1130bdf521c64f43c18cf61f3c91241f1837e114c0f840158bde061c089815f002a085c62c81bf13b20f0464c93b3290e32948c5946d100e1184072878703e222dc4dc88470fb61f7461a81911361276600a8217294517be0c3811312c246cc2f7821713b24cec51187e1186a06444d8863b03221e8c6fd8a2d02e6384c0db4a2d821a525a511c5ef042e25848d989d9267618eca5192a5186928660c887e51c4527660af85ef042e31624d8d18b28da0ca419583c690ef1fb43d1848910a917be00a869703d6044c112818703db1f849ce41878bde061c2cd89b110ba217ca538baf1995061e2f7818713b207b49d9885f19960f0466141ed83da27640c3887712c246cc99d885f19964b442448c4093b3061c2f789b1842e32424d3d221275507b60af8c67030f21dc3f085ef01de061c0f681bf08a607c496f8c6b0af225843c393b310be213c40489a726fa334a4d3c7e1109e20242f38cac83db061c07788770fc217bc0af89a725be25849d9894110be31ac2bc8787109e20240f649a7830e21dc0af844f25a225b642f8c7683db31849be8c6c830f03bc43b87e10bde18ec10b8187037e07b496f81f112c231ac2bc93b30f0e213c2f38a2f145a31f42f8c9650ff507b60c381bf01de21dc3f085ef042e113c968896d276621543c3857903da17c434c86690bce326a0c3c5ef042e057c4b693b318aa0f049be8c5b030e31424b6c8770fc21fac4b049658e621cac91048778bde085c43b8c91129f21746664895912a11842298c94912b314c22d8c6890ef17bc10b815f112a0f0443b93b3129e2594a54885d19a9253e637885d18a921de2f7821712c246cc96f88772782114c652489581de17bc10b88952766253c4b2894118d625b49be89a710ba217c66b49a79936216464e496d996a216442f8c8492cb118422985e71939253e44a93b301de17bc10b815f129e179c637845b18a9253e4a08c6b129e4df46378c5510b631b24a7cc6310b232d24a0c1f303e217c4a3548958bde085c4b092df10ee114ca51487792c24b7c227896d112a17bc31d821702be21dc0c887e507861fdc1c581b700e63ae2482c941236651da474c341183d21de6198d8918b917be0d185ef0b362ce22f7c1a3167200543f087eb12c24ecc0d185e7167515e64599463128e17bc2bc47eb81de46cc4a092df089e21543c394708347044c34b81eb033e089400a9389033e005434b81eb022608943f0939d0345))) (q (ReplayFast.packedGroup 6 0x361e82182db1fe5360ea038f8a9acf3fdc16d904a9a1b1bb4655c04d09ba471c43d4c4f989e0b94a274c4f9ff20b6481b4c4d931a170a623cc5312ed311638191e69887078c7c54c41808a359a61fc4ff1fe930ee4bb88bb1b292bae39293dd011122863ae88a115d630eca5182d5188530ee2258bda985f520c0b44bdb85a21e025d5c92912fa1c9a575c8a115d60b443ae8d811fd63f0416f8ff103c6079c0ec8f8b0076483c5d587830da61ba437886f31fee3ff47f982890baa08fc45f88c1113a24a40b491dd033e13cc27e93031dbd2eae16f844b1fe1228645082d10eba012c37a80e31b063604478c7810efe1a0c406916a91430b4402580e30eba33c445081e303ca2eac16a8d871b0a23c25d5c2d119e236346c788f1a2d61d24a4848a185a2012c07181c50eba49cc3c0475d8eba23c47fc82d505a640dc7e981e300963e6c1c7904f1cf60e049a6901d208605443d486e30baa00f40b383e791420f9c3df48f185c60b8416b8fc11fe2012c0f18f8b071e39ec7fe86dd07023fb4478875f269a3fcc2ea921f23f923c67c58e7b1ffa2cdc9a68ff28ebb3fac80682db05ba3f0c801804b03c63e3461788f10eba0e041c78fff202239ec5d58b378baa00f468648f183c6012c225843d070223c46458fff20020e941e683cb1fb62cdc5ed829b036130be1c78821202123c67c68381071e3ffc8088e7b02a237ec478892923fa2eae9a690068c6b086431a4aa58c6216b455293668bef250c45785f696d718dc9884b138c6e1f949c04afb808202a22a6c75f0a9923a6a0588e8955f388470e83a51b99285e71388291c81285622b845d18b1266e04992c08fb31a0c3ec817d0bd6112ca3e8f0a928f1f8498d4079a7ae01e241fc7d723f51d4631b92988c5f1f8492f46238fc24c7a267d175089107563f187df22e905d623d863b272d025e31787e1012d027625388c91691025e6278097186a188c5b5885d188e02743308175189a1a0c46881d52525027662384cf155e18bc30986090c0605d46268683012e30d450a8a17013a03940778c411336263434e8b130b5a1f8c0c08c3b11a6489c6178b491162229c66183d10eb22eaa267c175189a0874468409d988e027410e8219155e2c4c2678c3f012e30d422d818103e622cc44889471162229c457868b0c5e180c0ba8c4d0d061a742c78121187616b4620852f27b220fc72a938f188a4d6c617412180fa330c2528120899f025c61a845b030207cc31787db0c06460c6e78c3b1882189c26746238ea2311c10686228ea31d446274a73840e4ec23acc7d1089620cc8e79331274a1fd23a8c09710ba30d2317c62f188e05d46268097186a1f448e7880910ba313a317c175189a1f442f2462382ea234462645e58c661fda21bc17d238905ee3a8853c82eb05d46178097186a216c5ab8c4e82eb025c61a8175086e114c0bd8b6a886f05d404b8c35086e05ee106817a886f10dc5578097186a105c4018a15142e2dac34681bf10be216c6238c4f0c6626343f085e7162631145a485c70cda22bc48389ad126a0fc429682b90bca2eac94c87fb0f721f543e4872d10561b447a292210eb61d622f2c18107a207d221bc175012e30d410e817b90be311a0bac097186a217c04ecbf9188d025e04e8c4d02e2311c04b8aaf043610f442c8c4f02db11ec257409d812e36dc557409782ea10dc627816d089e02745b58097162606040bd8c4d0bca30bc0df932f116246cc49988a712c232d461f8623187652fc3178c452696338a311c6250b4601f49d98623188918bea36832b23151796236816c82f710dc0bd8c4e886f11ec0b6c09d16d6025c589816d189a11140b88c47086e068c257443782e2311c0b68c4d25a2313c222809d16d6025c5898c3f196a25848d9932f185e071c21b8a57244e1bc4539877e82db05ec6278acb0f4605b20dcc6370ff505ee42c817582e2311a0b6c09d16d631040778097162606040b884711596311c61787870c4a4d2c0df9464813b10f41058479095d026e31b92be812f52c40ba8c4502da30fc04b8c3b098a026c34b85c3155e168410b93612081025e0b98639042e025c04e864d0d06079c0bd80cd01ba4d24753417b842e31340b68c3f142a285c5ff8781278e40dc0d881b5083201040c58c2f08da4c3a04eca15142e085c21e809c82eb05b461f809b155e085c50a8a1702ea19f457d862f175652c434b85a10372025c21e817a83732abc61d85c30bca01fc774416d81c21a046558c471852313442c8c4f08e235cc50a8a170c76085c06f80cf03722eb40b6843d02e637c204dc217142a285c047c63b0192034c0dc808f013605ac0c58f22837338f40dc54b1931a311aa56c23504620efa4ecc6d913b112160e68815090a103a687c7070e86343a4c1d21723b246dc3568982a953183430086150c0e4f14155850d0e71529e10381fca3cf479c12b54a39fd6400c16c8fc2a7b71ba43bd4857891a043c42b865d0cc2163430a820482db062c0b68f22a51336fc51e40c5a3761d3406282ce8cf316fc33c85c08c23085c30841ff838207fa4cac33f1395191e4ca8c090c8e2f2221ac1c708693aa63378ea899cb1a4c672517f831e26aa060c0c103820442707ce0f09b53a8635b93da9d3f08c41198330960f1ce43f28b068a673a7c9e6853321913a7e837908f05ae) (q (ReplayFast.packedGroup 6 0x37ee6fd8edd05323b6a6fdc29f054a3efa6f5c6df28b5361e137895f07ce1b7c00282d7046e0b444cc8b6d153214fc8ff84c896db3f0c1c781e320221ef47c64a99854a3d4402081372655266676d838f03c63bbc3de8ed487cf001416b82dd046e1d6c6c7900307ce09bc15282a705323b9c81a8fe112bf1c0c27e86df0a57516c4b843e78eb608dc6c7804b000a0b7416b900305a2477c900903507ce3e4c81d87bd09e613f477381370a551ef601e86df17aa487449486af12fa1c7a295c0ab015a01849d543e785ba0b5c801920120760b448ef9035070e408480a83e709e613f4773813702e602b21f3c2dd05ae400c36f83e70e4e1c7c14086ff1fc20c4481c43e78f521b7c028c97712be49ba010c6df00720a5c5d584c90ebe1ef49168726800b3fbc0288ff30dbe008427982371f820f9c11b8fc1004213cc0288ff30dbe2db46c38ffd05a23fc402591df05c620a41278ff71fd61adc54c8f8b070e3fb43d487bd1332268490b8d11125214ac7ec8deb0992001401c8dfb1dbe0e846aa4deb846e3f0401084f300a23fcc36f8b6d1b0e3ff416891df1fee3fc4414804b05c63fac54c8f8b070e3fb43d487bd07d225ec29f85451fea1c9c09f829701c63b7c0b98eb8953300f454c4d8785a247ca5b6c0511fe6008427982371f8209bc6c38ff105c63fac15282991dbe3f6401c80591eaa08dc7e08d871fe20b8c7f582a71fee0a647ec870300a23fcc1528edf04de2db47fe4d8780a23fcc36f802109e608dc1f38fc097ab00f48ee43e79b0e0e3401e8f8a80a3008427982371f820b4437d91c304de3fbc0288edf175a310414d8ff71fd63f6436a870305c61c8c7f88975071e0e0490b8d111ffa3fb43d4852a80a33fbc11b8fc105a2470c137802109e601447fe8393071e0e247c58ff11fda00d40d082e302a23fac14c8fd900b2385a028c2371f820b448e1826f004213cc0288fd905320a747f58ff705c63fc4393838d12ee25f47c58899110a00d40d08e7a80a31b7411b8fc105a2470c137802109e601640288f8b006a0684044887d110e25641a18fed07023fc41718feb054e490c7fb434382a2319a028c6dd046e3f0416891c304de0084279838d070e3fc47f682e3074a3fac1538ff70e06516c96c4021846e3f040108edf07ce2f5413782a705323fdc7ec8fef0daa1c0c6f58ff30df6014c26f85d100a23ff4703838d070e3fc47f68829074a1f0c1a18fd3a42e2662703c0530df6014426f91fb23e1014602986fb09be174402883891f163fb401a81a102a2381c63388969bd70f9c11b8fc117aa0a9c7fb82991fb21c0c0108edf00b21b547f7826f007213f46f58ff116da3ff47aac39307123e2c7f681a102a2385e0448c6710f92db627e86d5105252043928f8b12ee0e1c4af8b6d1fd937ae76f84fd0072361e1c6838f1f163ff46c391dc97ab08dc7e082d117aa477c7fb4bd580423b7c11b8fc105a2470c7f9875b09fa37ac1c98ffd071a3fc47f78829052e20cc5ea4deb80423b7c11b8fc105a2470c7f984fd00720f9c54c8f8a9b0f0e3c7fe85d51b0d2a668e18ff30dbe48047fe85d523ba249c1f48d871fe220a43e143e79fd60b8c7f881e3046e3f040258feb05c63fc41c78ffd0dba008476f8f8b006a2a647f9943f0ba20e047f68fef02a21ea40d083e702c92a6611b8fc11fd60b8c7f8838f1ffa1b742ea8a991b0f487c1c08fec953300d411b8fc11fd60b8c7f8838f1ffa1b748fe875f1fde0e040d087c11fd9008611b8fc10eb60b440228bad1fee1b540108feb05c63fc41c78ffd1b0e09bc14d8fd90e061c844ba8977242e248c54c8f55024a017c3ae80a91bd6078c29f943f1f1647f47f94d8785a20e3c7fe91c31fe60e041c68fed1f16175490f91fd0a7e1d72010c2371f820b440228c41054a1be437d8ffd1fe604dc01080ad01c6067c0b9853f1f16359e8fe803d0baa30ba621c3131c2d30fe13b870300b6517211bc2db0eb6313c11b803b188508de16d875b189e310c11b8e3d05b630fc76f82e11fd61b843ad8c4f02b63fec45c88bf1186485c44e89591b0e359c146904109e63f4c3915041826e0104820829f1fb21c0c82180a900aa095a821c29f1fb21c0c020819f012a410c05c8a991ea9410e2188c9502c23fb40a5800d046a00c496c86cd07420dfa820c137008202ac02a806316b63f626c3c6e105b60b847f58c3f1dbe08dc71e8ffb118224a409b80410eb60aac8208d870c762e7a6c3c2db187e3b7c37082370eb613cc28b851d1b0e3fd42a284c8a083010416880ad1d7213cc28b80e31b0e407629f84c89ff704dc020823f1b1209bc1468fd91fee2df403189b7032202ac28f81b49fa71c0c37f8fd906223fea7cdc5e90556145c6f580ac9e17144c6c1ce0f015130fe11b8e3d05161d6c61f8d87006e0b6c1708feb0dc2313ca2588b9117e230444e8929110a360c26489d909e63fdc62191fd1ffa1bac1c28fed02a2319c7ec8ea78542496a6c1c28b006e313c0f18d83034205840b4800d098a022261fc2db0eb6313c7538c3f03c6360c0d08fee86db05441b64c3f85b61d6c6278c4305b61b843ad804d006e30fc11f4ea785163fba61fc8bf118222744428e7b09e605a42e8931509b6359c2ae8c3e9cf7022472ac00d02c1361e6c38fcc9c7b3f1c16d8fee9b1f3f047e982dd1f91) (ReplayFast.packedGroup 6 0x1448039025071e41140f18f950702405c0a887a90dba0e34479836a871b0e8c1d2903d061a3f8a028c0bb000a0b5c11b82d100a6470c1c6838f04de0e04028900120223e347ff86dd0f52054426690090d6a402c154829d1dc23f6c0d080350686016443e88970112059427985d1287d1ad60a887a90dba09bc35a8ee105363f6c38183a50e420dac8e989768d6b054427f81a1006a1c9c4bb889902c1133602982d1238609bc2ae91f1269a511445084f30ba23b8408987bf0342022c44289a080a30b4437d8381238609bc1c7838d18820a6402886b5204e40648248efd1f2e13347f246b58aba32aa028c2d123860a6415386fb18820e04137838f071a01447cc904d20363bac8148fe7099b06840a883a523ad014616891c305321bec620838104de0e3c36a84cd1bf63fa47ee84ff0e4e1ea402844cd8daa09bc38184cd1dca3b8c2f5c5eb23c902ee010800505ae0b7416890312006408437d91c3188209bc15382991dce40d47f0870300b202ec81984ff18c225d44be9217110a09641d29015070e3e4c33ec1a1006a022205dc04b027e15749a680e3132e19f405d81e88a57136c97292b10b8513361f48c6087db1bfc29543e992ea485c4b843e78e060a0c3919459236d0db602692452619057609f83608043057403983e7000a08dc0108e3d06da06c47c381a105ae3f0c01c84b707d20e147e2815104b6225c0b0425b84b63d441878fbf04fe319a1f4cf8703423f5c1f491fd0ebe112c5a143e9898629647eb8f8703421b7c26683e910422cf21f4c92707d220743e1436d83c60f9a12dc22b0166015c431402182ba00841f3836d03c60e3c826902900723e640d0825b0702406a12dc5d50dbe096a1b6c15d07ce001416b82d1071a00e436f91df071e0a9c1c090011f1a40447ff81a10baa096e0a887c10ebe32720aec02107ce001416b82d102ba096c7708d251dd5096e1688bad071e41341c683811f320db480d415d846e3b6c11b80211fa20b4400283e705ae3f0c1558137087a0d82010c3e703c6008427e84f3000a0b5c11b815d1f0e3b547c682a5008a04dc1f6415d804213dc27e84f307ce130c25b800505ae08dc01e815d1f863b6c71e825b00821ad47e283851fae29641f68edb00820b5c7e1803d05a209bc6fd87bd1ea22a6402f853f015247f40cf8c2e8f7b1c0c36f875d80b6479a35acedb008208ac0a886b5192a067c05680a904de37ec02a805f0e063d448db80b323951ad60a88edb008208ac44b889d0bd602ac32080551ea202cc43745eba42e09bc6fd87030a8f0e9444f45439c5a5132266c1e70bd5057601e802109fa13cc1f384b7000a0b5c115838f070205748088eef203e0a940228137015619040a880ad00aa3d840cf80b3245e32520aec3e70702008427b84fd09e60574025825b06da3b8c15283ed815602b40c78f2286db175401e86df243e13343af8b3684b704dc09f8ee882bb175401e86df000a0b5c3ad8fff243e1d7429f84cc80430f9c00282d7046e2db40ae83e7000a1cfc11582d107da012c900824f071a0e0435b802117e2150c32285470e06016c1b6901f205a0e941408deb04b50db636f84b70f7a3e3c7c887a906d9191609b8063136e09b4055819125090db6381828125e900861f683e702ba0e041c6920106da3b940108eee86db0fb41f3815d071a48041b6895f0a8d0db60ae83ed24020f9c1c683810d6a0c34322836d207e407c1d1902c86db05741f6920107ce0e341c086b50dbe00845ea8c6320262484688836c8d6b3e740108f908c8b05741f6920107ce0e34187854300ae00140598311061a00e41c086df096e08ac322901f205a41440a882970dfe4e62322c3ed07ce0e041c686df00422f54631901327062482010c7bd1daa3e3c3d480208a8f3e243de8fe88a873d843de8f4c87db0f9c002823705a224447df8d8713320c3c7a880b30dbe1cfc18683111f963f5462185450a8e150c7e7886d027e078c7c38fd50dfe3f2c4cc8d771af6130c25b822b09962f5452c8645108a25d44ab86b507da20143c748459db63f5437f8723052e3f1a322c1e31f0e079c37f8d771af635f46bc8041136e4c340cf87ff07da225c1c28c951f890fb611591d912ae1ad4161878f07d60fb4422864498871b7c62184c89b0f08dc1f3800512223efc36f853f061a0c447e58fd5188626642644c438e7e21b6490895710d9244611b89111db6257e141895e922308dc002815d07ce04dc4888fc697e3010409b80b90c820c5c621946d01c5244602087030e3a130c16882811bd646dc7a880b90c82017c81580e30c72078c48885f30221266601e8e7a82bb0f9c002823702ba00e401e8e7b17e20a944cc4bf185ae2db20aec3e7000a0b5c11b815d0d5e1c0c6c38fc31fb60a6c1c7900117e23b826c3c15d0e061abc1f382371bf6361c11b815d0e061bfc7df83111fa9361e14c8fdf071e00847f44bf1804240420aec3e7000a0b5c11b8b6d02ba361c13786df05a22fc414c8f530e4a012c05c812912ee038c491901c97e308dc0ae8d871ea20c3c7df415d84de37ac1f386df096e00141158237016646dc703897512ee25f449188850996132429f8bf11bf6015c044886302ba385c14c8e7b83c63e1a70bc1e31f112fc6137800505ae08dc7e18fdb11420a6c0898bf11dc1381e13786df0e45)))) (q (q (ReplayFast.packedGroup 6 0x22bc0df88030d1218cc98389910b1e0484297808d161104864e58121149a460c5214b098bea179c56d4aab96122d248d9896114aa2aac25e8b0b14da50b46d58b3701762c3259bd1b114d12c3652684bd285a2c3406c89ca961b29542cd93b314bd02ee2c980ba961729b45848027005a18cc4c8811108a62954555849107b646c44e880ef254a123c50d83cd1ee52c2652a8aab13f246c44fd4aab90ba201c4fa8b49037e22bc45888b3114e2244532885b0d1212f431993071322163c53689cb285a048452f8a432306478c5264121830203bc0904aa9897a299ca168a5a954f17040374a9980fa290a1c1c4bd09820e0a52cc68f18c9288e347863301a9282e6278d8e94131f9434a819901a9281e39e86e10ec64704a2449dd84ba0d823cacae5172a03bc666479398d21a62356c7930d5a1e524ecc45318f126865728cb3297a167c2cc8cdb197e373c6664999888a12b2281c1810a05265e33a869c92f3483c8f5492d8dae13f45ea47bd863e12b22a7c55d1c1d069e344852f125a153a0cbc61f034e065a1afc43f0fa237546ac84b526621fd43dd835f0f7a247e94e891e92e73be413d90588ebb1f446ea843f0fea4cc43ae84b4923b18cc952491184e643fa479c6630aaa4c3245ac48d1b71027e10a809e8c2310f4308454f9272153a441c18d294d21be0878de68d6b49444b842378d6a08dc3198a231812216c61182370cee18cc5058a0d0fa2112c3fa93af275121b6313924c908b122c794480581de166427281812612330a3f5c6311445140e313807d0a0517ee2e385fa8d6b1ad461282370c66500c5b08c090fd608dc3198dcf18264c1c2d68991131a372c3f087fb0e3a1ee45548b0d182201f412d87d718391fae5058237131a18cc4c893070b1e1f845068aa9161a305c0c080ef0fd6223445181211822460c23b8ecb18251ad60b8823687834ebc39c4237878208dc35a47c18b42338a3dfc51d0b851ad635a8c20846f30a411b8c20896711cc2594237846e2fea1e0c2370782303238fc21b09690f061e08c208d6b302411b86b4878308dc1e08c090d6b217461243c189221c7c35a83c1140e10fc25a83a10fa237543fa93310f761d7491387bda8420dfc1cf801b16d11d766938396878310fc25a86b5074208dc58687d11baa1fd43dd87bd0c4a0f0491d875d28422e8415383968f7b10fc11b87d11baa1eec3fa84b50d6a0e84584875d17420a9c1cf8397244e50823ddc80b248215423aec43f096a0d6458683cf030610fc257844f096a11e4183846d16c2301c99d90211fde22c41f288a711ee524c1d687dd15551c7e3ec88b48d6b025c35a94b918391ad624885d1116a1114322c473095d08de8d882368be3470411e4237846e308a2f5c03913b11336013802f033a035223bc7e10c6e17c21f9d0b10512429a1cdd4991e0d0e3621e84b487071a042b4438182e610f473b436f8fc22b2c9cd8850846f0dbc11b885f181211ec3f0863b141628349cb423786de20745048a07046e30240bac7e102e90dbe40e836f046e302424494ad1e521fb45068477272e22d43028f4909650dbe1b7885f181211ec5868bff141628343f0847103064e5c9ce8c070c6e18b460b8c11116a30742cb8f1b1a3e2d821b7c81d140e28245fe8b0b030608dc604847108f61f846028acb272e4e743c386370c5a305460788b51e3612cc5af8359037e11749548aa68407060ca4942018406080430b866127a5096e33583f2834f244c0d34237a496308a0f3c21d25c1055e253891d276502ee3338698810b016c8db80f311162332028c6d909ee1324a3c871e80431d1c979401384560b0c46a88ed12e6004c1b740098aba448a002c237000a01440108fcd1c7a0b5c7e1875b1b1e0b4405d8fcf001204dc0948edb1ea2015c08981e301b23e1c0d0803502ae020c042829709e63f440b1c6ed2659055e0f18f87006a068443f88871132256464a8fc5070a34347e884ff052e1c9a004c051046e0b443ad8d8f000a0b5c7e18e3d00423f3405d8fcf009a35f46bc80091f8a055c7e886d503ce07640f1843d0862112c1b68f8707361eb412d8fd50dfe058c27f81a1006a1c7c6468c9484b735f46bc91971036212c7e5849b07d631620b1cedb05a21bfc0b18f5117e209bc2f541638dfe3b6c0b18dfb1f7e33a4031898f015625e4279871e82c71c0c140875c82af08dc00280510eb6363c71e80211f9a0b4416b8fc300123f1402681e30736055c76d8517055617a405685dd173d055e7c3815105ae3f0c03981a1006a06c464a889713ba096a004c383070a3e1c7eb843100123f447cd844b1db606c40d088211685002605d8fcf070a3f5c36e83831f0e01346be8d790e7e08ac0f381d906da1ed40ab8381001225d44bb819f0342485c49f8edb136e3efc38191b71ea202e4071853f2105055e6be8d7904de0a5c1408edb1f7e018c32289b7015609a431c837f02ae0fe2004c6dd1f0e0e044bb897b127e226448083d707420dfc01180290296038c0b081630a7e002401a87610f76255437e87031bf609b47df43818e4e1c8427f86fd0e063b6c6fd86451f7d02ee0268d7d1af204fc2ae912301c63f440f381e3086200a405c916b1f0e14ac7a884f30a263b6c0d08035052e015c044887f110622644808c951f8a1ed492c837e80a3008400282d70176) (q (ReplayFast.packedGroup 6 0x18a499c49e38dbe4c124f0c0ef14a502c616b80b088cb0bb423249d78e8e47aa4eac6e317a916c62d8808c93a70bcc69249bf85fe33c2063c0c7265126f66c5808c93473a7c4d1499383a637d24b3c4311d5925262e58d6e83bb07748ca40ff812203fa338c67124f525062398b7c92231f8c388944c91d3223444891b312ce250242bc8e913251ffe0d080888ffb1b9c96e823c8f071b848b343f387e61e0c52e8279050241d21f9c7fd07e60a1414690aa8ffb415c82a829320b51e0e138827712211d762c98ad680330064167462b8dc251222fdc6e1179917de9348617240d15de1a793e689671e8c42b435f891a1e8c0878078839b11b4315408d811a073451b408d82e202320e6c57716ae02340e68a5914d9073642d8a7482bf0014806408d94ca057c0e6808d16ae28920e6c08d144a29d442e8a3708da10ac736415f82be07341af43fd85a23b1a1afca5513960ff41af86970b7e009c016811114aa272c2cd808d1a823194512435f86be28dc42f8a6c86bf023451286970b7e009c016811114aa272c36486c308e21e941af83fd81de27d21afc59b1f0a27d42fb8a74839b057c1af857707fa29b40e6846f085a1af49478dd487fb15dc34a8c650966188c2bb435f8aee06342388570831b217c51b415f81b2272c2bb835f031a057c1fe45f78b36216442189491165063652a818d01de0ff20c6c02701b200b40c681110aee348c67c8b57012e0ff401380d9005a0634088857714ea118c42e8f5b08da28da1fec9f5031b15dc0c684c10b96370c10784b286bf0ff42bb80d914aa13042e5802d004e0d7c6e18c650222274c0af87fc86bf15dc23a835f13c50ff62bb84750982172c1fe8dc3096617b6215947687fb009c06c802d022229542bb801f08ea0ff405485ed0bee03bc3fe8ecd18ca01f45228859148d17de4fd89f100fa33b463287fe8bdb17b42bb43fd8aee0ff42f6c15f13e90ff636485770d02071c01380d9005a044452a84bd003e13042e586bd01c227d407787fd141a3194331877d1ebe00141fe81e91eb20b8c1728f571ea20e4c1278c4125d115e642e8a288aef023451244c788f62b2a259c4b310ba217c53b44b39476216451e4475902a1a4c26085cb038e4dea1fbc18101de166c2bc945683eb06040fa4211a1c6432c16f906682ff19dc99340d596c60e4c6bf40bb837e060473240a189160fdc0cc8cd6811b023451b8a670176044c2f6801f004e03540548a550422166c05081130b8251bc52140d588ea1f8434985ed0c6e03540bf802f004e51a442a847d033905fe23a87e10d2618dc06a80bb0bda312c52a821109661e1c4ef817f098e27d4312859b037e519a263c59b141229b45019373012d12ce23a87e10d2602ec2f680a1011a29549689355089e1e1c2598a3313ae4a1c9d68a1313e613340c181bf0c6e4aa451f44b388ea02ec2f6808d14aa12cc9c4859b13aa15dc97789ee896729549aa878710121f843499389145619fc98c8ce1273d11d605d85ed14aa29d410884b30bee17ec23a823714da37543bc8a4c88eb0f6c23a89e10c4a1e0c2f389f914c21994263447585a20f6c25e942d13be297c3128665098e27d4366802f0d9e11d4105837f0eb91e0e36486cd1036287c52746898ef237522fdc2110ae3216453a44b394aa08440468a75097a12cc42c8a3b285a28bc3e8844b24ae20ca259c21114aa29d442c8a6d1166495c6ea435f90b22782108c0a114c902ee4e585f7017608441ae8db714ee1b2410d86bd141e03643c1841914a21d7c21e90368423086c0d9c47b15e902ee04680bb146d0486104810103f902ee05d8121042206cc10d8af4842326fc23a89bc8367007c017802d004e11e423989e6824302ec09089cb003e00bc0168027042206cc10d83db07420d7a090c0bb0142271c10889f28177299c0508a5509662c2405d89c70ae20484337866b155115c63ee818108c206fc4038689265e22bc45b89b9108e15c42f38dab0bf6296a584c0a10176284a259cb0914ce028405d89c706b212ca05dc461037e29543128859255e46cc4b080bb161a273406c8a4e9613086c4e54a678bda277a50fc6811671284623d8be28c2311ec25645ed8bee10f42fb85ed0c2205cc10b83db005e1b341d0837f03620e541cc8bad1c7e10ea308c6110c2e5132308c5f7042e4eaa2fbc08d146d17b6533863b014202341ed8a550b9612fc01680270bee28cc4e18a110322339467c8a092512287c4f78111100e1ff42f68015145517de55585f6814b029439b8d628bef184404b45ed8cce14bc2cd8689037e03bc2fb93430bda24d2555c473012d299e0468da7146d1ffe00f802f005a009c0d9c859036515de25e942d145e19ac0c0852f037e29242bb87ff100e1e1c9a98a3c9437164450d4a498302488a050c08d02e228da046c08d13be26340504a1b8cde171c262861f1c0624e649c894d0a9220842eb40a1814229924c8c85b14cd02864c889f51492217c22981bf10ba02844598ce302fe06246df8a1b1a5629da050ca550b1e165c2cd8a430142272a524c08d13bd264642f808d132235244f0818d831a36fa4c8c85d011a29cc4f1408d9322217453a899110be02346a48a6c93230234a098a64916712f452f942d14d902364fa8aab10be29540468a6482430364524408d969222cc44888b1114e) (ReplayFast.packedGroup 6 0x182c2fe8cf7036e06843e88b2887a737f43ff8df31bf2127c2e482fd1c0a0fd46d289bf05fe09646ab860b0bfa386448185d50dc62c8c3b581b684b3355c1fa8da50cb2172430586490bfa12446fc82590712386447e890307a638142ea86e3083e0bfc4df876b036e20d459e476b84de0fd46d2822f148e2eb414d8d291c1a37245d48fd30f85107e6ab83f51b4a09641c48e19092237e447e890307a638142ea86590b92192441c8cd287a70fd46d283891c3237f43ff8df30b9a17242e7917b05fa14fc70882e30dba1dac4c2898711fe243420f83db06fe0e841e982930522294c70649039bf2172430485fd034233dc4818e050bd21fe2481cd81034233dc09a819f1c320fd46d2804b1bfa1ffc6f986590b9219242ea89031c2220e417182370486029c5f4806304f23722481c7ff1be60fd46d2822f034233dc5238d291b0204d42e485d515b60464704819f05fe158498184f30ba523f670c83dd904637f212ccd571bee0f7412c826f1bf212441fa8da5045e068467b8a4705360aa46948dc91c1a0e9447dcba910eb232c48083d484b30f741378d571bee05446fc849110ea37241d283d311f623f490b8d1111320dac64a86af0002096243ac3dd04de37dc6ab8df90ffe37cc1fa8da5053633dc01a8c9510ea240c52843dd87ba2a466fe83f51b4a26fc4138e1087bb0fd46d286590c9226fc41b86590cb610446ab8df91bfa1ffc6f986090c1617f41ee87fb161a250467b81b705222a42586cdf71bf21ffc6f986090c1637241e2827928bd0f766fb8df90c12182c70083c307460f746184b0b848608da584c279074a2e92575c60b0bfa5182515c5c90c0e17f429385290aba45ea3ffc3f51b4a0bcc1fa8da515d648045848cf707ea369457583931aae00d41378299054e37246fc8e0d00b21c0c5158e0509fa1ffc43e921704b20e941c48df6945701641fa8da50726355c01a85c923da13cc1c487ff145637da575cb0907ea36942e486070bfa38645758b0b04de0a641538dc91bf2383436b8b0d22f647b459bc55d0a512c36706870319ee01641fa8da51c0a13f43928975242e09641d283871bed2c2e1fa8da5009e18242fe824f0dde1fe2575cdf9161233dc6ab803507ea36942e4860b0bfa06840db8b0b04de0a641538dc91c1a016438186d7290238148f684f315d52c2e5848cf703420fd46d285c9238638142ea8b3a96130fd46d282f307ea369430485fd18822eb457ac6f90ff12aa636d8277248529de8fe859f13a9299e32485fd0d39297e3858a5e94b3172452c4a6184ea2f324f8c4fd13e12976427831510a10fd61fa8df88927077c35043f58d4e37f41fa8df305be0a1424988bb11be297252fc5cd0b961ba49c34a5d9be6267c6fe4a5b8226045408c8cf71c12010403182a31515124e1fa8df3050a1a9c6fe82df047208ec24986e11c21124e2e4803f092522560cf8a5089270bf470243f58d4e0fd46e4865b0cb2195c30386090c160c44721830f061a38542c68d291c020814207849306b2296c52e889516e929764218eb094b7124c1ac865b0cb20fd46e4830d0c160c3c1028e011a52181c32b83110b1a18247218a5b08c21e5252dc3f51b92173432d86a70cb20c3420785cf1bfa38041ee8df706fe099c305830f040a181c32b83110b1a38543048e4314b6210c5c44a5b89260d641aa860b07ea3724187865b061a081469483111c2a182432c8e430ade382444a8b5d051a0a2c7068cf70a3a384a44ac3f51b920c4470a830d10863802249c6a71bfa0fd46e4830d1c02124c32d8659081e182c18782051a52181c32b83110b1a38543048e4318b222544218b84912b22542308d810ade03bc70481471591296627984fd09fe38149e58e0894ab015c08a808694a312941ec46a783be36021fac5c914b21a9c528831314aa296c1d28df70d4e17341d085cf06fe0fd46fe83db117e243452e4a5194aa1a9c52d83a51bee17341d085cf06fe0fd46fe83db117e24345288a5d9be6127c16f841c94a309cc52a8a511c0a00fc6948bcd1c2a0c543534a5b94aa22e490b86a704e6227c129870700b638541958d2894a3230c4ac88c1110a09cc2e4804d14b638342f4931519ee13cc01b80590ffe294252dc7030e41295652a85c914b11a9e2e486a714b31b9c3708e0505fa3842353c6a7118e22ec52acd89007629466ab8a4f83b63602353ce01074e09cc2e48a4f1a2222e452892d904b238343538d89007e00dc7028a538bd233da528c2730b92000402c8d891b2a33dc3738e0d0bd23812527ce01074e09cc44f8e01074e09cc3578a4f1bee0dac0068252949f38041d38273046a094c02d80591a5233dc523c0410b96173c05c93d4948b29146e082dd1b49291617282d91c2128fe6b281a11a0928f66ad81a119f517fe2fe85fe8b4b045c2a285a494771c1c15d8a2fa3f21e42515c34310f928a62b782bb119a222c07a4a1f8b46329a30fc61f25052136309884d0b0923a6474811e9427320c2628c9a941f32042cf8ac4941b1c1c8b04a09917627e601b823892df08f43c191469297094c901896e857f1d0c1779203057d100620184008b4b278c27c8925129616922f9c08d097a18dc39b85f2899713f426549f38daa1bfc43c92e70e45174e01e85d293e300e462e49e78076314a3fec03f0ff9080623e82008c53))) (q (ReplayFast.packedGroup 6 0x3a7e03e807f15ed215e2d188568a9f01342a74e838e0e1e4229dccd70a75311e3ea942e8b4b00e42d244cb8db2132a5a9c77716a52ff601b8bfc8f6f1f7c3db49e38072278a004c04d001123c606688f098031f3c60043ed8076311a10ac28307d9023e10a808e9327071c4c940bb8b2a02ea1a1c27f068502160598084987f1b6c61f47bb8f7620ca281c5990a0514a68f0852895e72c7c2298af29cf715bc51d4e6d891a098a5c4c4bf09822e72131cb8924f9066e0cd82630789399631687f29c9f2e54721c85b172538f6244923d295a37aa70cc9af014d385e03d83d10351385642f8ae29c27216c6694e118fca1fe2706c5c927ea4842704ccbb10be32f2703c491182a333a702c5870119324e907877c9717193c91848c99192324a2f2c7e50bc910be2178b8a9c071c9c9ee808a9c03452c8458277217137f629c85bc9bf702e41984b8b84862e2c94b83949bf3168c6584de7846208bc156426584ca0aba4f6c3cd16891dde4f6885f10b6336a3b8c7770ee1324e19d8de689171fb42458c929bef484c3b792769beb04f42914df38aaa157c3314cab9be640821c8c39107260c0e1818caa9be7129480140518dfe01426f5c7a3011a3d126f3c3cb094d37263e48dbf8e5a3d146dcd22126a536de399836e9b570a2c8374da7a1f6440c1d390a89b4b0d3c11b4d8f879a025a6c5c6370fe536066c08b8c8b6b16d48d44d8790be2d0a6c0c85f172535fe138908a9afb01042934b919722334a6bdc7e11aef50cc5bb4d6f9d1616fa6b5c64b0cba20d20ddc1bf100e11840dd4d63a25a0b8483e499986a211cc4cc4af58dde2bd25cec58d011910fe21f87d1251a2e726acd2290c313056669885f19312e763f292a50fa237543fa84ad078e18dc9988ea692cf11fc2188195182a259c5ce8f409aaf08cc11a846d0811350600e80250c7618dc0544d298aba48fa676c277215d33a646988328423084467682d919d133b6676908a9a4f049c25a4d25827a3f22691c0590e064f7a68fcf1705b23c3a36bc6d716c5343630086030e3533de8f4834a99e30a7438893fa99db084416a907299d3438c169910699cb338467282d905be3faa672cfc305aa3f02670cfc91fe20b4c8014cd7897e13042c2808c995708dc299c5331956335c16a82e320d5335e83b82dd20bd32ae29993cd05ca393a653c0bd193b21a46198836991b02f4167461f8cd6187a641c03f18d31b9c5e647cb8f9641f486b82d321f51f2e3e590c705be41823e5c2d905aa41b233dc67b10161f2c41a4c67817a27920e5c1050395319691487f698c700147fc4c618fca4a341e34c5d837e4aec99d43c38c1618241e14c53858a08da628c7e10371313e0da818b1be1310e5f9885917d92d4603e8b50986313145e94c2f82fe16f23a2c3951be207a40118744984b2a7c2d08bd89847149c2de4c1d9d062bfa60bcbed17e621645fa4c1586e2099c1df4c138cba212c2c641bb8b0a161c3c380e50376211a0ccc6331b9d042e0cc84870215304646992a7239d303e3049197245130365a787f4981335fc8de92b0980f18ec95145018c4e24cc45393250a013016602811902363b32602cee1022e3d5a5ffc57f0b79156e37a82f51882156c5ff43fb81060fec1774bff85ea47b48e182a70a512ff636d828f22cd2b0635b8ac097f732bc2628cce8f6f1f143db4bd58dde0a9c39c4ba991a649725d2c6370a452e8604693f70f49219e16b81150162219c1a344d79e5e3c441f58f2089a735fc26b84d30b792e2640888131e8a3c4a5c2cf3b10423cda5bdc7030db6479a563cac71e0d2db61478fc88fa718b45b687d30fe52db637686eb23a92da636a873d0e422dec3c74b6380b631125b0c7e10c66372c37587fa96bf1be49104ac7958e42ea59cd0ed223d2ca624e912496471bd49fc4b0d860614cc11b4ae19e2e0a0c8844ac7851e4162548cd6b0119296e2448ae094b318ec9274a5390b62fd2528c05b2395293e6b88ec90baa3aba515c3a5012d261e1768236920720843b1489590523b0a3ffc2330b9a172c3a686f50da11f0e1648236883b128c20e476b84fa2ea2353c5cd0b964e522a3c6ff0dae0a4c390441f84f2151a1fac8db12b61e3a1eec659259d093612682368497092c11b43d39052341212cc6a7149e37f43ff8df304b2127c6fc42599bfa0f4c12c83f51b4a107c1218c090832355c32d86590c1617f46fc876b1c1a2eb467b81b703420f743e18b168ed737e42e487ff1be637f412c83f51b4a107c1218c0905c6384417e83d3103a181c2fe871d0ed6225429088fd8ac2435244ac41f04de1ffc6f983f51b4a08bc5238d29053637245d488cb1202231c49185c91bfa09641218c0905c6384417e8e0511fa13dc70481390ac2225498148fd8b921ffc6f98dfd04b20fd46d2841f048630241718e1105fa38141e984191aae196c32c8c5113aa1f0e20883891c311dae38e8df91aae0fd46d2860b0bfa33dc0db8a2b03422964590441f95220f4e12c8dfd0ffe37cc1fa8da50cb219241e98e1105c637e424f8c09048620dc3ff8df307ea369411785cb0b9e2f2c1498279052238346e48cf700c6291c0658d2914b62b1a1e9c3f51b4a26fc12c8dfd0ffe37cc304860b1bf2127c1e983891bee107c14d8dc9078a0e943e88c36883f355c1e982591bfa1ffc6f98df9093e) (q (ReplayFast.packedGroup 6 0x3d7c7ca40c1961a030406382b9046e279c883910b221a1cf473d88311edd279e06080c7057208dc02c8fe3282e233444289e705c21cf48458e7b1fba3d924f3d14d211e046c01b808709e613e40b191468573016458682b905a2279c883906f221644343158a07118220844948885221e278c8828163002213cc7d6867d2585279e02c887b22b2453c848811b006e18ac4608929110a278c043914909e6058a43dd417118e485c45d88dd068e046c845862b2299031e0608073161a21ec883906f1c56442c88690a90e22279c168831b1ede031c2d2910493cf00dc883862b118224a444289e3220a058c279831b1ede015c08b808690f7030458689e7046e3e1418d8711046e0ec40398b0d1f0e031e66b80bd0dda01340b1887b1f363b1c28a85c90292031c7eb49e781820b444f38f731ec245647c590909ec30b4406b8f609f2f046c08a8f7a9ec303045868a051ec23e2c0b1914d1efe145408d82f6940b3d9483e908b022e12945028ac49f172c3401b8f610dc218ac0b188c109e6221452a8f711ef6129408d834c93cf2c344f38b5d863642fa4f3c0c1161a0b4466b823301ae0c6c82c90bd217200dc3708a07023620841a68ad32182216c2a286eb15ca1fbc85b932d12ca213a060cb5d018241bc885910d006e1b847cb8fdf179a3dba060c0c116ba00247c589e71f0d3f8e8ac82e12121279e0048f8b161a02f40958ec71e36005c323823717b23f145f9856b0ebe0444105903681832d740048b0d1f2e03048379105221a3f8c7b782bb118e3f1c763804913ce3eb27f1c0c11fbf442c8868fdd8e7a08dc58688318e0e0c7c177883120e13f662b58a2f8e0e28bc1774fd783c2074c3314f9b8466467c61940c1846e002406087371fae0b847cd856b1a4a16f27ebcf7f22b2423c8a3803718d1030658680bd02563b1c00b80491f8a15ac08880c10a32500c2df4fc5846e2c347cd9159282e233c4ad86ad063e210c8384f9b85c2424439e8d76818316ec08880c10cee08340f44f9780b200241688f8b20de443401b896f1172485c4714f8b85a23e5c7c58f9b1f0242445ee803707fe25ba7cdd417118e485c45d88dd0c562f747b24f97a2b2423ca0b803724a225ba7c5c2d11f16422484886df0e7a1c1ca0b8f91918e233c90b893f12b623747c7c7630f1e216c1a24f8b85a22c3401b896f117222ec90b88df282e1acc18f914096bb2d7411b8f8500122c3418d8f87221643ec18c9071095a126c78d8edc9f0f3e1c8448f6520fa00e47c74f87846e3f147ce4f859f3641625aec2d11f2e3dcc0048b0d1f22002401b896f117e230c44e89891ec244147b7910b221a1b9c39e8f8b0eca015c87d8009220a00dc7c384f3098a170c63586770d42076c5ae8fac9ec33d847c283191f113f560ed8f4e9fa7068464a4f97961a3e5c7e8c31b20b13e5e1688009161a00dc4b788bb11be3d7c7cb90a89f9b4ebc79fd2a71e7d3e3e02b8115094a3e3c1a54fcb827a40da7e3c13d20053f1601b8237022a0b848969147094a1b9c7e1c34b11c23f068df823e9f7f3eec0ed90369f3b3dbc1708f7e9f3742a417090bc9f333de47c08f7f0dce33d27b9d0a920b242f47b48f730c553e267bc8f6f1eee2a8611e83ff0d652a565518a9510b62a82481d10b221a443c39e89029f073dfc7c488211f053e1e11e88c1110a00dc52a8f8701113e5e3598f95863e42d27c8d06f211241f47b2811500722f7402b8f8f91c2220404181a11f3e076c7e44f8b827a3d647c290029f133e045038f7e9ec300dc8a39127220a3de437084a51ec13e1e87d81a12006076c7d64f85847a3dce45d88df17b93d8608a834c9ebf0c6c5864c558dce00fc13a805909f2315447149a389fe085212bc97512ee485c4918257000213220e7c6e90466018c5be831b008221a40e789a28263017c09840fd8a3a03f27adc06305462a2a7abc32717413d562f58f53a8f22eda288c51123e13d4636d8703155225d44bb92171176095c7a6c00122cd24b6372937512593d2601c86d914aa4f745db4f45918625645db4a8b808204e45454f238a8a1ff25b8cb71143f168450f4f1b8d06295c653475d8eba2b4a789c7030e4625646a84efd845e01a46788e75832a00c26bbd41723f23a0a5eec115068d2f4637a82f51881260e4c188b9047904c609880aa81fb1c2c15480fc96e339d45694b5d834205a25a8cadd268e327a597c2d101c52c8603d8b2e95df010481540af8c6e02ba574c2d106c12ace33a8ec095272acc0408a9294f729ec590807f15f12b365668aef00fe2ba2566c07b16a12a76566808115392cbe03e8bd0965729fc03f8b2e95e701049864aed86a212d2547c63b1af52a263f08c6b1aed11565958aed151211545ae8a8f00f62bca544cb711d3e2a22576cabd15d92cae5958bdd283e116c0408af296572af45958461162d27667898efd13b23292789cb81172a11545b94efd88b6118462c4eef837e4822771ccd91dc63082775c755103514ce1689181107230cc2994ee5800a40da771c75f19753b561688edd1da93b7e5a1875f16693b76651875f19113b563c08fba978332042628c88957b2f0454a808115792f0603e807b178110be1b8842e848b091411b4ecd8e860164765c70704ae47e43c74eb184ea36a2588cb0f098a2c42756c6e7047d3a9e03e807f1605) (ReplayFast.packedGroup 6 0x45648488fe31e72010409c862b1f021aec8aa8945217e1dac46388bb0c5125160318f0b229208f445d88df0d660c648a0462b816a101479c8139161a01047f19091063642fc1ff84f30a3a144c8aa91490c562aa235dc009229208f435d912e880b02d4202813d02723b9a202c0b5161a1014473c2371d8e01043c4cef905c23cda202c0b505a210148478ef90f123d94473908d0daa25f483e48e79eb6416468984a520f91e26202908f0e7a0b4458684fb86364164383831f210e210c359878f12b6239a202c2d1016a2c3420284fb128a1e247bf90bd22a60aec36b8c3f118e40dc8ad84f31176076c6368e2312dd1e264f386e1057218a611e878300761d843c4851326c2170c31481db2329279e37f87072175251658682d109f625148a986db225a25f637f84a5246d251606e82d10dc20c64418823d0f0600ec3c4876100c63c2a48ac4b1158920c645d82b911be1bfc359913c8ec33b5c0ed8ee689f7002427d876110623dfc8a3887b8576494411e48318e0e002437082b90ffb08f43c187899c46076c8184761a16e08f445d88df068a129485744fb80123d6c798823d1176237c35983191e5d10161688b0d09f63d7c85e831f227e210c35988e111ba46fc90a895711c610147a646bb917612945cd44fb961a02d406e82d10e7a1b8418d831f01d2130c27d870705721e0c0008f9111c503a637080e88c574fcc11e45318e0e0ae227dd0b71e0e144c27ace0f26410ffe02f83ab989a02a2074c0e90e0e0ae411e878322720004359920b11c50ae639e88b9118622ec4ab898911be3e3a074d0b7154242d205ac0b501d20ae406c853f20de442c886873d07560ffc88691071ede045c11342b9816a0ae4233cfe305ef038411b42b9816a036407482b92116423c39e8b0d016a038411b82f720b239ec4188f6485ef2c3418d8a04857302d406c80e9016a038411b82e1229a046c586822706360c7c85e9071282e127491542279f3a521417b40e9816a14fc2ae82b920de442c88691050dc203a488484fd1ea903a615c80b5221a14fc837910b0e7a0eac1ff8f6f0dc200dc0748bcd215103a615c8fc7016a15542af82b90a7e41bc885910d0e7a0eac1ff84691ede157488284b70e2214fc837910b221a1cf41d582d11c4e38ac58680bd01be3c6c18c9071108603a4233822688d312fc5ce44678d721bac167910f230a20845734227863208cc7cd82630cc62a8c12f919081d3015c01b82271c4e38ac05e900303b63f5c7d68c33080e43e40a8944b1172255c43180e90d590ffe885873d161a0c6c41890a887571b84a23862a857302d42ae853f08ce0ffc11b83ab1fc611a4846908905723d92234c2e11f3a454c15c914687ff157429f82d107fe4554848914909fa1ff2233c0b50aba14fc35d82371fc60eac233908f21123d9439e86df022a11a482c8707282e231c4679217127e256c46e87610f1e216c1a54469a11e157484486df0aaa14fc06c8711211e1cf46d8823707622c3405e8233063241c4421849d0696237446f8957127e1ab43b0856b1042023484986eb1f36098c7eb84b11591119e11b855d006e0b847ce91470dce119c5e690bc88cf157411b82e1228e1b9c08a8237006e2c3418c9071093a3f0a1d5c2371fc6163c58683ab211e0c6c39e883120b10eae11b8fe3161a00dc1708e911d1a451c373831b217a505c7e288c71246132427a84fb282e232c48a80e5046e02f418f883120e21cec2988789093a0b3c97c83db128a11a42338189075624ba35dc0e101690ffe1688b0d07fe423c844873d0dbe1d944c08989242e239ca0b8bdd20b20c6c7b243ff85a22c3401b896f1172230c45d92171312237ca0b8bdd1f320304063c31b217903063708cf4816b2c3406080b5046e031c1ff910720de442c886910909fe00dc3708bb712ee25f4491888513c644140268ec70226348c0438f8500ae0c6c7b743ff9fc60ffc847908d21161cf436a86ff09fe2edc4ba921712ae505c7c2831b1eca15bc3c843ff806e0b848a6915309fe1b6c1f640c7961a031c837910d1f8e442c370803722123b1c026910509fa0fb661d8bb6818f08dc5868fe3018e42341f68f65057242240268d251d8d0fb6847908d0daa04ac763804d211213f45db8975242e505c18d8f84818f08dc58682e122a6031c7bf82b9228e01347e58ec6857313f47a440c78db60b840958ec7009201347dd914709fa0fb45db40b581822c3416883ff018e0ae48ac914f212218ac08d80b485730b4443d82b91fa20b4435d914d22a613fc36d8f4517f91aee16886e10c56230c4ac831b217642e427f8bb6818f030416883ff00e62c3406382510562035c54f81150d7645647c090910c560c7c45d914111be1aca35dd4170572231c90b88bb11ba0c7c359913d17fa421a1ffd06f2216443488486e1140e18ac41088c3221e25645db84f309fa31b488240c785a2030406382b922aa3e048488bfd00ae045401b88c12072221409e808709e613f406e81db0b86452435d936085730ae48478f7f22a62f741ff8bfc85730ae48468f650daa1bfc8fb8bdc85731b8431588c31176256446f8bdd1efa3e0c5db84f309fa31b47bc40c7961a2d7416880c10572031c8a986db0dfe2ff44618959176e0be427984fd22b631b48a342b99fa22c32063c2d1161a18ac45d88df0d66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c99f822f053a030407a8243046e038c014853b047646bc292917b02fa1f5c8e3423b9b5a001c7bd886721c503d605c80e305a203d4792912b225e44a489684ff02361b545db91e9068d03d625280f525c212d464f8ac51912168411d914a81eb12940ed80f504760ae4164c32509590ae65628c890b424c1c64f423ba29a453c36a897c81eb3cd48a58fb90342046c56282171501030614e804b0486038c05c8c6b0ff6179c309917b231e308a05acf251ee244b443390d68003000405a906f018203d411d40c1857202d406040f5857203d405a8e2b000209bc1a68b0c81eb02d4837800101ea08ee854827321f503d605a82b901ea41bc000823b22120a3487d42b9816a41bc0008f17051643ea05ac001057202d47c2827105f102d600082b9016a0b241d8826f161a03641a6c063008202f411980a7015618e4a36808d006246440b585cf031605641b983f8859301cc19d8fe305a22c3447381351f9209c41a682c91f090d36144833585c2454a164c13516fa0c6483884b11e52210c65242b9846e000405a82b90592416417cc27920f90b2611b80b50572000411d908d052641f215cc001050a09c48578001050a0a24895823b80c600041378b0d04663d6c5be871119ae0b2418c8f290082035c053898d095a33a45a94227844e3be414a908c844f0a241438f34816b000405a8ef9052241f205ac001050e0a14792401192e60a1c1388f0680032c3405a80012216443478b873d00220b4407a8227220e08ec7b794850ade39ec7c2831921f612b4838849b192108ee885910d0e7a2c3418f831b20e242a442187070f1e263c90a8da7113d089e16880f52216443483786e1161a1574882803f044e25147ad831908024422113d06f007e442c370873d161a0c6c18f90a920e21c1c421878f1f82263a07ac041161a3b1c060c1352005004600080b51e2e08dc060910701c2442c886873d20de03d47b78e7b21520044884942b054644142a28bd88023442c88686e10dfe1014882801112ee0be45db910f09e631b2008d10b0dc222ec49f8783120600ec0088fac81eb010437081250c564414a1584f5221213cc4f98bb7104225dc88788bb00221e0c01d8fac818302d40008f170082442c886873d20de04e407a80c11ede089c884823b00c642a451d8f510ad613cc2de423b8dc23c2c1d5910509e63d1411e422780123d6c882887b215103d6370853f0aba1d942f89104818302d40008f1700be04e4020910b221a41bc3708f0b220a08f4461895907fe13cc28e8bb72211000605a8b0d066a335c00080c101ea3f8c1138db1211608eca428f65023215bc06c8ad6844f03d47f18b0d016a0cd400080c119ae0b84747914d047603a406c822684770b44020823300be1a048c8831f20e2210c24e823b0f7a329211dd1851e3903d617b800081d3453408c8f7e81831e2417b4001816a2c3400082d111ce1e2409a8fc905c240da000c335016a2c3411b8001211e3be406b804121221cf484584fb1eca04642b78e7b15a62b5c82c85450a2a018c6c1908880030cd407a80e9000245648a78f81018204d481c40c182321b845698545229250ac89784a5069a1fd401d80111f79000619a80f5046e035c07486290002453485e8f7f0e0e046468140018e7a1b8429880c12856279c15c8783000200ec3fe834711c2237490a895711c61e442b78f6881831cf4060823b216e39ec7bc45318dc242e47bd870700b60ae411e9143285614c2314c0e9008208dc66b8b0d017a08cc03180310c5245347bf81190ade2b5c162831900f245e489f84ad13b118a6314942b0d661b8418c88310f060004001803b0d7625f43fe834711ba2a5c7b847fd82323f547ac46bba27a3df47dc849d0232076c48a46b38dc2452c4be91288c53010431486e1063220c43fe462980c60a8c54f80ab014e1454441831917c22d640778f8881d30104586812501d245648a7831b217e18ac8a4942b22aa18a427ac125008213d2315c5451e462b4c27985a32642263465d40e980822c3466b81251ebe03a4a15862b22a642f47a884f309e918ae370873d2856279c02f8125017a08cc15c8783000200ec298831f0c5604442b58791131e255c90a88dd11c61acc85a462b821e054c8d78fa31f7218a62798f508a63452c62290b881d303a48a3823d1176237c3598467863e44fa074c31f01d108ee370823d0a8a14c485c40f5866a02d47998f371e7208ec76881190ade0d1c47088dd237e22243c18001000603d211dc0b51e6e3ce411d8f5f1e0d101627b8f2284771b8438382b904750cd62028467080a157c2aa80b5161a18a416883b10d76423c77c862b066a3d6c18c908d080341c437f884316d10cd66d880bd066a10046198fd71f9118ae58682d11b62423c2af831f063641c482c8843093a18ac3838b6921191aee1d882d10abe15542ae8b0d017a08cc1708e8f1e6e451c0208139007e1b9c35d8469128a018c18c919120e223cc421849d186620542568ca4928b3e745e68f848d772c3416882e11d1e15748a3855f0a7e0c7c18d90711f0a210c24e862b22a61aec27982af0c811aee373803f099251e4554462b863e017c09c804104661474990898d0f7a170451b8ca523224ffc78e462985ee1012060c0c11302261490b91bf047a1e0c85b800111c5101605a8b0d080a) (ReplayFast.packedGroup 6 0x14447390fb0e3e12d4256821708f6389c7158c17111623fc410910f0fe21fbc1118b3f079e01ec04b8f1700963862111c6ef1c5608bc42c8cbf168a168403d91071e2e012c11148ff997a33645a185a1196a01eca0648e78e6e1c7c8f885c3220a441c2a28b71197501468868b5326a61acc46c88df11ce44249a9865d0fc2443411790fb08ee1fec02882970c0250d478b48e78cba08bc3778965244247c4387910511ce16142c6812b0b85239e2dc91072872151465d48df97922fb442f8bf291b32044409883d045e22b6137889f969e21ce88486ff16d10146884822f08ee1d9c8f885b91f5a4414883803d0a8a0142359ca3714da217c53245f381c2477a0acc11100ce26720a7c21d279d001e0038001029e12b423d871f096a12b443980e10fea012c37c824f0fae0e240ed81d3019e087c10b8681045e109c359829b113e02642f98c4b0062185c0ac489f89be4c840548331292e46ec2e085688d67375407082370d66312c31b8b6b0c262cda439c0e1046e477c5d68dd50e6e11ec359c44f043e082c10b8491111611cc213809710e62e3459f8caf19b231c403e8f670d663172445cae510f72b8c42c8adc90e70054412cb9310b22e520a7c007029e00023aad19f0eaa2ac4632414f8d0208bc07080d9046e1ff40a788250d1e18cc98387f528061fec35085550df218243f087e524523f5c3aa881913b2123c86f82d7227d209606c80e1046e1ff43238681045e1fd41c987d70eb22d4c9a987e11596197433084770ff651340f491ed0c0207ec2b48c130b81053e6d7822f01b2038411b86470dde053c4c691830e3a1ff439686331b72500c6e7882510cf2b14572883190b62b8a412c33f164e324464085031701207e72e84a5147e2c9a0a7cdaf029e1ff64ca8a368fd7035c11b47bd868a1fec5e48bf30fc2294a3b3c3930fe91d962448f288c071804301871b272116ee03080a7035612d2111c51d02622e2405580ad096a01940d782230b7614e42c68657245245fa27dc2911791024686090b70baa3e8a003c00109f61d94003804b01ae1d82003c0070eca04e466b8135000208bc048871f1956035c7388c8919464fac11b476589f6001c000804b0eca1d9c41986f90892093a3b3c04b267e1d9c3c4c789009608bc3fa84b50df2085c2f380a7205602b48bd802700ca18dc29087fb0b7e14e49144789931a1fac05647678ece26346b98b528f07234c91487fb0c021c6a3b2c29b00964cfc1218dfb01c513ee0038001175a035c0038001175a0bac154804b09f611245d68033055208bc3b284b5042e1d9e6ce80a68ecb335c9838b5326a61f8432c89650d5f02ac056863b22fd13ee6ce8a8a800f000400384fb0096035c3578761849e1aee37c87f48d670b5c79b46af856a1c7c6d7809f0492035c11b822f0d5e32ac76e8b270fea0e4c77646af827a087466b8b5326a618ae130922089f7001c00086ef045e035c8ef829d013e36bc976826f01ae08dc27d85f10292086c0ed862b094a2c9c76e8ed503423cda315d12f225a42bc7b891290c531cf473d45f181ae08dc09e84b519563b7481b44fb8256049c66b84b5029f053c5a940f3852a09ec85d40078002001c27d80f28ae7179c8bd406780ce044227dc4fb1e0e14c613c8f2489f709ec14890ae81e7012c99f80f3066113d608d9032880b13f44f944019dae2e1479d8f310baa2fa20fdc1fb044903ce07280f3056a2f6454f8405179212d4256820b043e085c2278400880b1294792912d215e44ac36a80f580b23112079c0b901ca03d425a84ad0416087c10b844f01e62f6454f840196b22fb457f947b115a32d21a6cafd10b22c0a1a4ce991d0217546b240f3809602e4079414f8e5a36e20a6d1d91a1d03d6025933f01c60b440a680f5179105362528f25225e44b485790d71d9a1cf438394171aa2216c6bb921713121d8c46e87670dbe0d1c2ca9127224644a207ac04b01e7090c07140c1a41a505a003c0c1000e0002076c1151dcd001e025933f01ea09bc1a291df01e60b44248814d23b223741a4840101da3b448918006829b0d34148912f21ae141c7b840ed84de0d148ef82d10e2210047888f371e721d84768834d1e6208ac39f80b311aa236c25b86df007a23b44c4895b0ec62e141c48f2102a221ac07689a50d5e1e42079c04b267e03d413791df05a210141a0849d094a32ac792912f225a397c86b8e5b1ee2076c39e85070456015c0598d971f62236446d856f0ae600d44458989225203cc0049127096e1b7c4398763029a053c412881f241207ba202c22f009603d45c487110dde09bc8ef80cd1e7e4cfc56283ff0bce36848bd805508023c443b08ed1069a3cc411580b311b212dc01e840510e60e240a88f20880b3cc46cd8f3b170a175464d4401852251d21ffc2671ce90eae7bb81151e5d03d602580b9059203d41a2c3451e6a0a448954345852a0a4c79240f59dfa28dc1a089ca81830004025933f018203d41a28333016a12945e4847b0fea05c45fa87d118850d161648bc9093a12941929124800f046400342f9838e468207ac0c123be0334025933f05f202d41928b2901e90be606091df019a0b44025933f094a03d41a288e111ba23fc8ec834d153e2f2425a83d903b60be21a6cf111e6e02c476842f9822a06847a740f5864a3bf425689fe8183)) (q (ReplayFast.packedGroup 6 0x1f843498dcb0ff61f244564149816a18cca01930725da05c413782330ea62d5c18e83210f461e7c2de8ba109e61cdc589935f012e1be41d59071080102d617c871f08fa0be43cc80c90f4614f4046879f0eaa08bc13785f10f7a02d415492cc816b023406b8237048e08bc3498149047602d47eb84a508ee514464f47bd8f460234092832b065236dc15a447d85f211f43aa479b9962217c6574755961a1d4c05e80d716ae0b3a17cc6110eaa08bc359878905f21e7c3cc92cc85f308bc39b87330552170c17c836e8f132b7470a8ac48eab2c343a98233063a0c843d1879f17421ccc157447d8ea608bc19087a30f3e09245d044558436368a200d087227a3d4485a43ab893a28545c042c58f4616fa019c0010eaa00cc162804b07561a3c33b898d0c6605c497686a103a61ef44188027014d0eae5a98c17080207841d5440189620c9c23e43ab8e3e012c25a84ad068a074c10b8327015a029c4858637004e20c2162cb0d063a0c8419187670c6605c497694030c8e0b144ec90871eee44f485a913f0dc2016c13b8c4480a3117c2318b7280671d54000870b00a21bbc8ef876900660eac33b898d02e24c1c902817f01fa1e940e981db113d0eae02885e722f61bbc3b4863723be00cc06b822f0e162d4c25a84ad03c2074c195846d1292303c3fb88410f36465c2df8e850f1234dc08c8ad280a31c2c5868753063a0c8419187a50ece19dc4c6863302e24bb4983920528061a843238009028601443b481db058a00443758a95080211541d54767895a2d4a3aac00111ce18cc0b892ed28061d5440f8766906308bc3fa88310ff5207e97686770c661a84347822f03a61fd43fd86f9181e090c63e476784de2c3418e832106460ac40208ded13b21d9a3aac00111ce19dc31986a103b6074c98392ed02e22634347826f0e161cdc3998bff0b7a1e6c2bd8755045e523415480b5103e12943318a37233e303c55887f68eab0004473930725da1cdc2de857b0f361ccc38586770c661a840e9940302e21a3c58683210eaa02f411982cf18fa49823aac2330e660b144ec89491cfa1d5433148e796a61c7c25a84ad03c2074c10b832106562c3411788e707aa1fd437c8243046e31f49818403181e312a473c2a90e6e170c111888a915b08bc1548b4f113f207c8cb4873950a2a0c42c8a7e908308bc7a148318df2303a3c4ce8f1d0a151474041fda5d607f2102d2eb04091d9e8438f77227a44fc85a86e116c519c62ff86090ff514460f093b91fad11f681a827d1fc1100e74982d71bfd0f5668d84ac85f30cac11142479d1e0b5c12c42239f2e3ccc08c8ed081db03b47ac4051a32a076c3384007880e1ed41bf40019b5e088c000800700a24bb40b8898d2306091c0568f17183a0f5417c83d9968a01ec57243d5983a236455e807b1061091e1118001000e01444de910b221a08bc1378247107a4d4c4098811113d091e13782230002001c0288171131a14fc885910d0e7a091c88486d50dfe1c844bb893f281e208488783931f5a208488791090dfe1b54137872112f6240431990fb0ff61f9404b878910b60f52123c051044619cc00080070c661a84a01930725da05c44c689bd2216389c71586ef0e5a21cc3f78247058f012c07081d311e5091e117919f13b2440c02580cf091e0e244d482c68447014400380011b5e144412383d90be635cc565847d0e3e12d41118bed15fe2a7c0d18b5887b3305c87d871f096a085c3c685f32211091e28884912216443413790fb0e3e12d4256821704160f649a988131022091c88487f50ece1b5437f87211f5a25ec48083d487b309bc885910d11162104410910f0806442436a86ff0e4225ec48083931f5a0f56137838907b20f5487c81a1074a3c5c14d90a88807442c410910f221a09bc154829d1e2e42a4456840311ce1f2412348e79c4e38ac29b8fd688071eb42018eea915b432476681db10b23eb40d08b3e9083336400a8b928a2336bc885910d045e1acc5a9883d26a6204c40888ad11be0be62f98223a2121f8487d944d01b21e32028cdaf0002001c0288633260e4bb40b8898d2216088c17c93530fc208bc87d92990ff60e4c2888d09220a210447383d1146e326423b8bc091cf277c59a8b3b08ee1314598484194062f645f3847718610be617c90fb0f1a44242889105108221cc1c98fad1a1223641e881a119323c5c28e8bc091b32c9c42d8b4290e743ec88787f710421f945a18d8f1945210665283d116890be65e48a5317e5088e02892ed131a442c886826f044620f49a98813102221cc123c22f0e6e0aa45a78f1713962a644ef4223a2161cf40b892ed260e18cca018223131a08bc87d87fb0fea1f8c3f286f9012e1e244219103091e15dc12383891b224cfc17c478993da3292111c26f0e6e0aa414e85bd1e2e3f648544051a21636bc02840eb946e29d442e8a6480a3014411180eb221243ec38f84b50fea085c1c98fad0f1a2bfc0d087891e2d1e3614b82811e2e42a4273c045178503ae886822322121bfc36a80510e7a09bc390871f096a12b44ba82170416113c4ab84e701d620f49a9878d11b215ac04644e784863b8a075c88b0dfe1b5439e8e251c52239c4208859197a2d0c5c985a1196a199c3128181220e25843c985c32956254c07584f309cd239e65f8b45172a1e349a28cb48447) (q (ReplayFast.packedGroup 6 0x4dbc4204067800205d403383f5080a2d4c2f888df103e380409b80410f1216542d0934f16a61f841ee88df015e207a202c8330c6e1f3c80292fa87eb00040ba806707ea035c2028b530f1a0c543d1808d0e621b141b7478d96a6335c398872b1b721b165358a6310be28d2202c0010d06506441b880d0cba1cac202831725fe1e92202d4190e561a0c41b865d26ce335c7e6840522524d8c5004405929e27242ca8a4a87eb00044f6817586160b9c05e83071e362d4c42991851865019e4f982d101ae019c0ba8b5307ea1e8c8d78e0111bd0fd61fa800082eb019c4f980d705a2207452b8683283220cc41b880d18da1f3420287f302ea1e84500878c82eb1e948d786fd21724534769914b21c605d439f8d50880b1014056864125a6220c4ff406793e6037406680d705a200040b1806716a60fd418b87a3235e422c85c914d21c6450c7528f7a87eb20f49a98acb0cba0c4c2c491af2172453c8718f7b0e0e1d0c1fa850680cf295c3419419106620dc9d787ef0fe21964329865d0e721da494d86c30d8a1c3c97589a90b0a019c4ffc48f066d27ce00089ed846e0d8409d8a0a935f12a450549a5915a1d4427e8bab0bd5239e11788e69217261462247f38fe6242c895827321191f1e11b8f1b106648043e3496f9eca09d47b44879a11609d485c4873a1220b6c87447c792de1d42202c81f080a1f1c8a39149140e3cc23e3c81f047a1b9c461898910f21f1c8a984fd10e51f1e3e3917d21d125be456840112de21cc27e8f3692df257c4b78ef88ea31d448a3499d933a451427f8f30933b13dc27c8f34932b1004456898516c621024c2c6d50db6423a456c8ad22a525de8a5908b051e3cca057c0af0e431c847e440afa89a029c05680af04491c867f08277206905d64c489590e421c0c0ba943a92e73be479b896f85b63c424a9c7e50ca6196405380ad0c6e26ba485c90b0fe5251610b89b68807100c8a648799e6e3ce443c8f34880b423c848908d1df21014844493f927e423477c829720f924fe49f828b051a3cd249fd12b051e3c9248ad0df210e0b6c89f490b850209dc83e490393a623fe90087f491cf1f849a987f523921c6c5af481f903e2b1a45ec3131595100620090bc915b423416d90e4913f4b4c488826c903f207c13b82831df121ce8ac9153211e3cdc85e86db04290d361a68b008403082c10048419efe20c67b282db1ed5207e8468f3504ea42ea3f9d0bb20b20a3485747c78e7a1d8c43c86e121191ef6139912c8f33210c7654767a1723c1c08b8f688ea3422416d90e08807438c16d908a8803416416d90a48757202c9d78b4a84770c8413141b983a6465c288418783a6468a019d0fb095a0a0419390a88003061c3088187000200cc0dc84012216442436a823b0d761d9a11dd10904de091c256832b080506e600080330802061c11d8daf0dde1c2c7138e2b03721ce431b84ad096a11b40e981e11292303c8cb88410fed06e638f870b12c6389c71582a921f612b425a8f1708da0cac0ed81d303c23dbc7d691a3232e06844398117220e15eca5a8fd6830f0004019818708aa1e8c3f09419221606e4163910707561e2406b80d928723b8a1d5c9b109761e6c2cc8cc6830f00040198401221608ec38586ef0f1a50643f087a30f3237ac0468ba106563dbc0c388410ea21ce20c3c73705523c5c0c382c723da441c8828117075603643c4478d96a603ac79f476792c6012c38f824f0892305c3c690fa875717c41d580d7046e2e4476e8761898a1e6a3aac6b326e117c67048c8888fb31c44b68c58875747c42e191050756441a22acdaf16a5100e7b78b6321511006885823b161a41bc3a986e1063a0c8419190a91ede016c201840122121c2c3b38ce9095a03aa201cb0d063a42a41918f6f00b60c84885906f0dc202f43a9823b0eaa251c3cf87a3059e2e8407085bf220e46bc200873122111006a0d8c4487570ae42a28e0885f309d478b42c78b7203642e0424785360f520d7c1171edd06ae0d781ab0c3108ee11782331619061e3e388bc806736bc01940e981d209c413e908c81d3416414490ba8067000401980d901d105266c08b8081d31a0407486330d42373c9838171131a26f434780e1019e15540e981db046e191c0a4818716ae1e641678b0d048e08bc3318811244222b437c935e830f1e948d18753048d052638587130ff503a60a486110292038411b8681111612b425a8321065611b40e981db161a100c1239197296a0b1c07482d721c604647b54149819e03845a98b570f461e641678b0d01c2191c5a982370f120cfc64f8ee5045e02340c38b81049239b205ad1df0ec100ce0008033016a4bb498387a30f3e1e6404685bd02922c344208dca82931e8c04687e104660c84428826312ca1f549af40b5806600040a484550f4602343cc879f0eaa02d43f080d7108208dc8e191df1b361fcc46f8637067616e46488c99191234ec6404175a172151485b4149800200cc05a87e102922c3411787a30f3e1e6404685bf108208ec0ba847b17421bbc3f98637015a46bc553914b052a307211dc8df0f120d0465182b9229a20848a84149800200cc05a82330ea60c7419083230f461e7c5d085bf095a237c3c4834101d2328c15c8821217245441389488816b02d40a48b0d0f46023433b91a703b6074c0b88633131a) (ReplayFast.packedGroup 6 0x40cc81c83130ed31d0c73d8f588a3f1da400888790ed2004428f812e8ed300043b4812e93ff234c9d449f3985202b24f6c2fb0d0a30a4962476985f60e6c5f8833709521da24d7c0cf02d64d6243cc1351eda3f2228fc0410662258c815412f825e237c9aa8144825f04bc19880b9000232a400880e90dd201046ce8a8b19ae0494320902b0a3e21e43628b53148e00c40c593c51b7121e60009355106f03a40088a8b05f2207c5a88647296616843bc8718903f42a441b906e85f3441c6bf90b881d303a4854941b2211004617c801121511f363ba8df682830fd438c859f0d0632bc395813391a64bf2097c353028226bc099812f0f9905061a981411ed23d941398f7086a7237c29b814597922fb442e8bf4828326bc32889af06a6050400085ab026e02bc0a2856f028f051c43c4145929e331c29b885f199505060a2881f028226be4d48000828b00040a2811313530bec1b04145958a051409b80ae828b000456283530b5626a443c8145028d21e609b88788b571ba42d591a5169926ae02d8b7a930b261477349a98ade32421a2c7c91bd5089e1a2910921f60a5c78b4223844e41bc78b828f221106be11181af1e2d269614e851d008a3a6a4cac8bd14b125164a28ee6930b3d6408b9032928b2db481a490b9efe0b5c7b54903a456505a0d7c1af220d03b6076900291cf1b545b1406180c226aa0d5ce2b1c4e06aa45ec7ef0fe24ae4357484195c209f413d8f348a63210413d853090833c5c13f90fa835706ac801483784e609c487d42f980220be483746bb98822eb435d478da936331a3b4cfc91fc209cc81047318c5a18dc8f647218fc2297238cccbf1912217465d4147828e1f32328c81f0283050439043eb87460fac6134537a6aa0c549684469a32e1c4c42487a487b32d4c100c311061a2b2a0bac6ef0fe902ae377876880cf12341124001800202ac03380df01c205d414c80b482eb000403380e1015605d410089d3045e1fd437c87d10f9237ac5a941758002019c07080ab02ea080606f8355016905d64e987f50fa22d4c35988e6815702ac00083050156000418880ab0462019c06780d901be0384340800102ea26dc1878063053e2e248c8836102d6085c0f441758156019c070823701b200044b9817504020d541868acb284e222c1ec8c168403038411b8973019e036406f8681106e19744068d2f283208c41aa830d061e24544208b89040a26bc67488ad0e3216342348795051e210c8484175815608c403380e1046e036429f800106c209bc1508261061a0c3c4d287f515962e244d440f5918e22ec6c440ab9b5e05d40008355015603d4185830715961fcc60b40f580ce038411b8401000205d46d780ab01ea0c5c420805b115a26143f98c4481eb0d5411b80f517e20cdc3f9847b182d02ae0ba800106aa36bc033820104660c2c183830915962e24a1380ab1329101651f8e5c858f341c6828fd68157036434080ab258a02b403080650c6e1cc428b85690cae194429b8d588403019c0708237080205d4000835501b2037c1638315062e245442084050fc207b4100885108d20e6c3a884af074e085c4a9809688d32f8454f80ef16b1101603380e1046e0004163870b080205d41aa8daf182e0e6c18a835501c208dc06c86810ea212bc139821703a636c46d980ad069b52848d142c79b5e05d40338001098e0d540708237182e0b1c19b8bf107350b1e189878c8157147406c80df015628b416340f5915a2614200881f01ea25ca0bac06701c208dc06c800106c205d42008daf16a60d34420805b080901e6399807908ab1b342608deb08d110165a9826f00021b14359807908090d3618b88bc80f31cb4399836f062a36e2033c00100ce01e414c890280f3019c000807905e6274c117835706aa31f43fa86f90fa21f245a98deb11cd01e6000890300cf00044a2813f0b7e170c274845500ce0d441aa8311061a0c14187823713d601e46b780e30c96197432f8049008220dc48581e912e6085c3a8834d0516068476f908e87b301ec1ec949f167d251622a8067128a00024d7c2310e223f324a2c35106220c141878359046e100c420894515ba1d7428a8b70928b045c4b98945141526a637b8f3f16a51156033800106220c345658454869b12bc3a8821703420d32485cfa71f3e0b6c7dd4751a1ae44b416d907c80cf1d44000806706b20d5448585c30b7e07b460b89950a3a1fca485c00100ce0d641a8868506aa26a418583151216509c96249a98002019c1ac8351046e0d544d4804117e2433c3c649a98ea20004033835106b20d544858307159626561cd8c16921708dc201839b0f8f30945f647518002019c1ac83510d0a31f401583550d0620cc41b880d18521f3c4699005258a1d442e1872b19091d463418837101a20cc4698f1b046e100c3a883ab062e207c4ca47519e3608dc3a887c712e61cac27c839b17a521e643c8f328f9b3f8477382751f911e364d7833687eb298c51a885d14e1019e0338001027e170c2df84e91b5e2d4c3d18acb26a60c4c609439b87ea0e6c85743f587ea09d4a4c907c87eb3be41398f24815f42fc84882751e71019e000817500ce09bc1ab834f005631f411b8401080602bc1fa8405921622b21fac00106ae0fd45a9872d0e6e1ccc8d787a31b710fd634193a7106d02be02c805b12e6)))) (q (q (ReplayFast.packedGroup 6 0x2bc1ac8b52815f01e40008309171200643a68233015d03ce03c800105d21d3407981aba6621df2079c0f3000201e40a3d4290cfe1612079c1ab06aa000403c82e903560c245c480190e9a08cc43481470ee6158433f922501e648a44698c3d13e502be99880ae8357000403c82e900322d4c3dd830917121d341198869028e1dcc2b091770ab248a4a42871b0aa6181c66441478efe1bc491340af8f061fd200cc079000202bc0d583a908ca19fc41d846505da1ba43a681470e5a093c21980188b0b11942198868875301e40009429015d06ae4e980af800201e40d5883b00f202bc0d5830917120004174874d07521ba43be867f055608cc434878b026e203c91281c7081a1ebc368872b13e506ae00081ab05e201e20a0c71916a616840a041ab815e000437480790e9a1dfc0a3872d0e561f8c387858501b2191c0d580ac8b0b000403c86e9028e1cb4057813706c1154e74b8e8724ea34e21f1c0bd250102be1f180af000220ec03c43e3815e00441568144828f2d4c3a682330efe1eec0759176815f000437480790e9a08cc174830907521df45c487bb0da22d3c395870f015e051c2a9858d06b217020a3c00100f21d34174877d06b203ce184948507360c1c5028a9f1d0a453c7bd913b108621a42ac8be51b860f8a057c079046600043a682e90dd21df43dd830917122d3c1b081450b5602bc0799275028d03ce4b78ed080f301e42c2824301e515c6536857114c90b1ea268c4b015103ce03c800101e62f4442084b50ed20cc437a822f0f021df42b08565148e02dc58240f381e6131c42040f38ed20b1c38280f3056a305a382c079000221041aa89be858f2864420871f00f2000417f8841143212d43b4800100f21bd43be87490e961e04445856103a60b1c382811b1d0a3a1c9244769a53e21042c28079054e1c7c03c800105fe1614396807900021eec117804b0ed22e243ac4841800201e437a884d1081294e3e48a6e94970bfc05c931290832d4c34983dd26a6193433082ff192503ce42080f321512136426929e947f234c953925c909b000442682ff00f121364268331000201e43dd85850e5a28fc117812b19ae1d6251fc04b0ed1213603c8001109a2d4c94f8a1993a601e2426c2f50dea1a4c1ee935526a619343308c928ed308bc17f80b901c6158466b917681e7210407947059c56389c92440f381e63c1a298c5311e0e42bc14890a88ce319c485d8293215d19c613c827d2255161600089bf00f115f64df800089c3161442684ef272106de06b8780825f036c0db4079825e01e4198812701ae06de6708236825f01e40db84e1036e4d4c40880010e924d5403c812f06621b142be856119ae50c22bec7e11af62a3c5bb863727a22c8a270c47b065d06de0db8079025e0ab415780411b3a1cdc0fbc963015106de0db8b5300f204bc00087790ac21db43dd8cd707ea50c20dbcb53000204bc03c8331017206dc3ba876f065e0ab41578d9d00821efc39b872d0d06335c054863b13fe08d450c8b6f14e6123a0dbc0e300820ab203cc12f06ae01e20bbce871d0a28b203cc07906262b2c0978079069e000405c81770ac216fc2e18c6b01c615f439b804d1af905de03c80b9025e0d545a9834f000205dc0fb82250c76076c998936502221a440db855925c6292c1559350836f038c51680410c1606da0fbccd7069e0d545a987bb062600040fb84e10eda1c1400085650ace1a545a992d50ce11c1666b8b4f046a1c120bbc079017204bc1aa831300021da40bb8a3f0ab2292e15991c900be16140884a3f96a631d44ec902e82ef05dc5a94a3b93e2452a3b4ccd7069e0d545a987bb00021cb43b483f522ed1da65a98cd70002138635f875882ef28fc8b74085a9662b7203ccb89025e0d5400080850a6e1b1403c8176810b04bc1a7835500022d4c042856103f335bc51d86830cba1382042c12f069e0d545a983370ed2021411281db03f20aac969944d1496123a0fcd1db0c2e301a042c001025e0d3c1aa8b530f761da4042833703f21a54441868303b648ec17e867185664cc48e487f5105a294c2ac86712491294e516948f2605021634a81eb06aa2d4c5c4834f04de0aac374872d03b602145168e7722ed02166eb8d051a6e096474a8e850e0e045c0424769825e09bc3b44a4b8c12183c68a85f88ed340e47f08ff10ed240ca3ddc7c50f7528fe3e8928c94771dfc43ac74b1add05de3f082b326621fec6a08602825f05dc43a812f1a4e0cc228fc561151105de43a851f025e0004198832f017211ec239846d08f2305c54f81770ef21dd460b844f10f32fb45018a01012e2eec5ac8c25180206240df8ce317cd05de00082370f56281c0bb80e3008221e4108d331145905de2b0821117da168c0bb946d17a528b63bf868303a6483a503cdb11c4e0b4c12c49eba8da044243cc00111423b9c801856109e921d609783590a3e04bc43a800105f62fc42638337182e281425489ed0ac240ca43ac8790fea21e428f812f0002131c60b87cf10ea0bf42b08c8490f3147c097800105f6131c60b86e910ea35142b0877f0b7e170c614874b0e9213a44f5853901c60c4c02484af1fae3a5473e840510862c0a43ac12f0a3e124443c84a9140a3ccc89d91292172453c17783a710e928165f68c25153e05dc2d194a117a521e62578fe11fe2) (q (ReplayFast.packedGroup 6 0x1c4400e8231147e1db43a5876f0b863a2c156817680672674657401d806604ec09b8001003a26fc1ac8353128a000401982fb06b20064188830d159604fc09d801d0b5640cc81c92751eb1035e4698d6a806700cc00081b726aa006419392d08067000400e89bf0032035c06d8b53182e1e042b085650ab200cc0a38223026a12d20a3c7110dd21ce48f5874d066611cc4a08241174900ce3a387150f4a1df4019858681b7006400e80d7046e4a7c00089bf04621c4437487390c6e1eec0a38b890da24a9c3a6874b140e1eac123826701b5091e388806d0fde31ba0a3c6e90e221d1c0a387a484771dbc3ba81f6828f1c541188147231107de11887110e7218dc26341ab81d600920a3c5af1bb618dc03c864b13fd00761ab801c82433c441698ef8822300e4265401d803a08ea074d3311b7100760008019003a03a4909871704622e243f391770f9a202491e92db07ba1a4c12f848302221dfc3a580da82231bd4378917281d3007400c80010e8e4cc4062c71504621e8c7ab40a3846228fa00ec0190462000412f80d7046e00745c4871f16a6028c062874d0e961d243d58a0701b707dc96040c580020064130801d0e3e2d4c5c4825d0462234c9469227024221a4247833281470a7494f401d80320c9c9f080eb0032098400087470f4a08c406b8327063a00749f08b530f7608dc46986d11ad600cc2c3813d19c100ce30086132865009646987f4803b0a7437a826104621d1c1238b530fea20bc2324019800200940518033003226a406240198032007415780008067028c012801d11be000401980c5137e1942062c025003a028c06288de8067006400080db003b03a40008019003a009405185370066051c38586e9137e1d1c3d1808d02220be440f864716a21de43ae8341057104465008a3e806700cc074c0a3000226fc00e853701d2280440480190e8e1e8c3cf808d175100ce00e853725a2006419580190002028c38586e9137e1d1c019807901ae1eec8dc86d104662804088801080671ba42b080328147000400c874701460b1417d81aa858b000405180190e8e0b1407081aa858b028c01280010d661b1400c87470f023c14a3142af8e8e4f6c07089d6847700040dbc0d9036d036e3a393db01b6275a0b1c6c50ea9028e00e85370145051e2b082c48147028c00e8693101200043bc823700321d1c2748773028e1e8c04682330475044609a812e8147000400c8747003a202427482af003200743d180a300021d1c40484e907ea1a4c37491b905a20bc40b1832b0172214430b860922220444288916e82c709bc39b8163235e42e48a1908b1ef6260c87140a3800200643a3801d101213a41fa87a307520ac40518135055a40ca1d4c01907520002274d4910cfe4a4a1fac0010ac2007400c82c5000200643a38561292204e415883a981ae46e2156d439195e32ec2c88cc683ef1a0c0e18662828f281c2ac8fd719c103ce73b8f42804b007400080190e8e4e2401283510efa4cc400040658fc2362a012c611003b051c00e80f30e3d0076000801d266203cc00c8747004a4a7c15782ff0ef900960008019003a03cc0a382ad004a15843df4025800200643a3870b0f4a00740798147055a1cdc02084ad065601e40128559278601940fb4025a6621dec4b18024855b12b4195874707aa0ab46f382ff2922275c3dd856100f22d3a0a3cb53000200640a387750d064a7c00087470e162d4c1fa83a8898f234c6324025808202a40128a3e828f0064000801d16a64a7c3a387bb028e1b3c5a987bb0002007400c874707ea2d3a079c019062e03ca232cb53075303ac099414781d62d3a079c01d06aa2d4c1a78357010a006494f80010e8e0aac543870b23721e942ac85610b0e180430986070fee20b47eb8984803b00640a3801d18be03ca174d14b1e6613f48a140f3803a051c00c80010afa05145a9874701d20044385805f0f4a040c41b401d85d20074079432d8f9e0bf2174c01d028e03162be80e8803b007400080190e8e1ba438591890f4a48e4019c0d72665007600e80f3003a03140a380330031050600080ed035e158464282fd03b648ea00ec0c5028e000400c87470dd22a1c38591890f4a13a48c5877b003a14c400080190e8e051c062870b0f4a46248c586e90ef64ccc4cc82f1065a113c23c846d10f1007637487bf00f2161c32586570cba04cc41a801d0b7622f2062c147000205140628001137e000400c87470e161e948c4918b0dd202140a2814700221efc03c814105f1051e00c831705d20d64000814705d200643a384650fe62a7c60b8a05098e27cc1d489ed294251343f187a4898f006400082fb098e4cc499944c78a7e15942b091431e6628ec3b344658dea0bd494f877c87533ae417d804101c615942b080ae85d3051c00089bf135219440a24147800200643a386e90e1646243d294a105f64cca062c9bf01d100ce3388033221102be05692c50c6e01942904079897e130470240198032131c00c83dd0d2601e400080af05da2b2ca1484650cfe202424180c4815f006403c8acb063e0064057800100f21d341198b89028e4d4c4089430828f02bc00080790e9a051c46f80e905e247aa0a3d355003102be03c8019060e2b2a00cc079003200040a38464803302bc00c82af003202bc074801901e74a7c60b40af81e6) (ReplayFast.packedGroup 6 0x179c2188141047606ac23e81ab11be30d40d58183079e091c60a8b81037e117467181f50f125024648859328a5091e1e781830c4a2e0464092ad267508ee0a085e70fc206ac60a8665186a237c11d93770b3612cc648423b83d608ea0a0c43d028109063f693a10912091a0a0c141048206ac36287f50faa04ca123d1ad0c0a0e143fc4241828206ac39986c5026704cc43b808c82ef1f243f44141887a09040d58a3114661f840bb87f50ff61f243ea8deb02824d4a0bbc2410356231464b8b25146628c4650871d0e5a1cdc3998db918fe091c5bf843118ae1e8c64781770a06321c06c8ac2848f06ac1208733146228cc7364241887a09040d5843108f9090646281ab048209843ea8c35182a091c8e48c51164e060c0a4845d037e338c2c79487122e5142123c72d0e6e091a130c8c50fea18bc60a872d0e66091e5938c3503061b1451b81491b7211740df8ce30f465142120c1ab048e1b143ea8240848f1fd439981ab0d8a090651b8e6c84772b1445a8b808423171c336893483f3114c04e412f81de04bc27287db261507de1e7918c839f00d47e941cb81de4b7c446948a835718cc33b8492832f1c743dc825a82ef14bc50d414780fa4a42080c4c502010506315860282671224131412f9e8e140a090c90510864b7a080c1230a02223a00cc66d003103ae3af8b8681d34b7411f40258e3a009206dc1a11dc1035e0408196818b0c8c9f740b7a7ca072a012c7b91c2100663378cb8802f3a9c5eb40018032005c18780010032005c012812515de08c45238041016e03140c8899525a503160928aef12224fea000c0c50032005c19480d70eca2d4c06d801901ae09a40128001137e031400b83290eca051411186e90e7218dc3f2831b04621fdc41784650ede08dc32381211b561f2a06dc001004a26fc0628019002e0ca406b8765028a088c374831b024e040c046812f129e1c6400c823100021d6c6008cab193e34fc64c40d7800200944df8019002e0c94062806904624fec6d086b70d86088c1318144818b005c164801881471ea497b4043933a0ba2012c017003208c40008329064a09840128043054612b405b8041148e2b2c3fa8b5301d61f14416882f22ea45dc98640438032005c19283291596010c0128001018a0adc39b813516a6021466b80a3092a26c479984f5220d028e00b80190636000499880a30ede08dc34181d3140e1eac90740a384c2028a062c019053a005c1948325159600cc021c019002e0c949c240258032005c1928329159600945a98019002e0c941948acb004a4a7c080810304ba0c9439b812b024e125404b8c9f194a2e04a288463227500961928127096100760e3840e802f009400e801906220c3400b8acb00674a7c5a9401d80320094186801d0032509c4db401d804a0d4400c8311002e007400080430f0215642b0858900020d443c085610aca14941aa89bf003208040628c1712ee12ec0194043800200941aa89bf002e24fc012835506a200641888b89002e00741188001140a010c3b9876d0aca158491485251e66513460e4043800207e40218e851d0e084432240c5937e24fc54f404395821a1413640258032007400b80250086018c44f92c4808700040128017003a26fc1118043003a000460b8133153d010e0a08a9e804b005c00c804323921fd400093310536098400e823101ae03145c480e916a60094953882f0f8a45d48bb874d0a7208dc0fc8553140e2bca062d33104621d1c06281ab16a5035e00b801900860004998825f003a08c425a84ad064e2e2402082c70c12183c914874b0e923f5a021c0430032098400e82310002051c06d9355010a035c0d74147803a00045a987890267147c0d740db80320c9c0218017003a4b440a0808480870064130801707aa0adc00c823100024cc45c48db9003a4a7c44588fd035d005e06d80010dd2006400e801706222e24021836107b21dbc0fb40438002036c00c8711002e080418886e90e7200741a881330f0251b40a3806317a21474a548b7d0c8a010c1108395076e2c1c69b8e951d0a15bc3c641478002005c1a881330f02036c00c87110dd21ce40a385650ace2e94303860d048225e40e98644828f000400b8351026615843c041338032000406d87110dd21ce431b8133254a2df2099c019002e0c4438880db00021ba439c8351003a08c45c487bb22ee07e43428da12972191417e8ba50c0e1834516406d8eba2b7200bc00101b6006438886e90e720074118801700da2e246dc8b53010a035c0d7851500c6073c0208b7d258a154c19983bb14b208ec45e86471c4d035e5c4856103f235bc3b780d680db1ba43a380c501d607dc5a940178002036c00c87110dd21ce400e8231183609046d08b7d002e009c0368db9026606bc5d2888b284a4a9c19688348267006400086e901b6306c036801d0266158443a877a8267306c6d080270ac208ec342406d9b42009c38886e90e7218dc118874714be2a1c914806c81b7036c0998b8900320a8c15080010dd21c4400e82310e6e36e40a380848267036c00c82a3054200043748711003a08c43a380c501d62d4c04284c7026606bc33f8c6a81b7006415084ad064e11ec06d412182423c5a06dc019054212d400c82a305420074000873701b6222c0a3c1af026b15842e140db8e6e2e2400c80010dd2))) (q (ReplayFast.packedGroup 6 0x9c30b8e2d23b608645458032886733245a943ab8ac246a21aec7d515ea0ca21a8c48309a90bee39b926280bb080c02e870909710bb616e8f628487057c16a8c6283ef358c87d4017802e2a8a0f9c62703ed00661ae8019041610ea00cc01908861f4417d80191332006422184ad0fa235ac2f3868308661a2461481710882090c0f984bf011a4f0c53280971396277c501858f08aa4dda0f9c0191baa110c34184330fa211041768243095a113c255815b0ede1dd48e783e10bce4a7c3448c2902e2304496593a907561c442e183bb015a186c198806f01ca29f42238acd03e60d445958afc83e7115434c8dc712c246cca3d81f303122c42223c0191852110c34184330fa2110412183e1259602b40b886890b8612b41dd806f1baa1dd49d4861b089e179c2598a9d088d12ce22a8a8d0d322adca1e8a808957112c19443bb87762dc456e444b85fe20ca17dc2fb1065110692a839e887700642218aec8777287c1dd4425a36a51ea0d1d4ad0345039e0cf826f00f6039a1ddccaf0b3e32ea1a8c19f1642039a0ddc0dd24a5068e1ff9472803311046ae8019043e10ea00cc0970346006422082d109220004212890f12ba218200cc4b30376068c25d844b01c2222c5c685e7003220043ee83510882118c1dd8001104610f42568ccf197606fc99d85c70c42292445788b1116e12c46638729114e26e429685d70406211c5fd8c170f0e1cdc12189fd1d15112e0d184bb19b506ee0d181bb08770d4421d444794fe271c4e28ed88377085c59f41a3888212ac0d184bb1049068e25d844109220d4426384470bce0eec0dd81a3096a005463b932f2366258465a8cbc8347112c0d1843a837718940c4868715ce2ab455c8adb0fba06fc403932f0b8e199467188b1096224bc2c7852d09c615b40dd8ad8889731ec2258cc0888f131c1a881890976110424885e70776111c25684b5089e005442c809f19aa132c65f44478cd206245568adb10b2111c2e38803037e4cec25880011046338c45787290e8215040708ad4899706fc3e044c7877612ec98e8441042e18ec0b9843b05e609b225dc441142112ce22084ab86a212aa258c68d1dde2f1224ac72d179d124e25f84bd0a41122e04c84ec8913244c43643d58c6e0f52242c7e30c6e529223ec1ab095d11964b08cb488ab199c3328cb8830b1dbc8ba92290309112e96b8cb4888f216455d443d813e31c2218c8271e9510b627584ef0b7910a604e800083ab29bc0ea8832876f11b421687d1253e37542198b8b076d0fde69587d1180e1f7c1cf87e3251a0f8419691db06fe2eb401784ce877711b41dd43f58d7a11521f8c59b19210f8611a822f05f10f6623c80b687ab1f8c96443bb88522f8a1dbc67f275e4a3a062c5f7018a12120e5c5950395030613d80c08753011c78540b5809602d2130c60904c10e7e04e9172873b02746f84399813a247a0abc41502ad0e5e0958a4a872b1b545db438584fa1b5a1b0c29b09cd04960928aee86af02747a0435383563c2219dc09d07390cb604e8398865302741cf42f9813a0e5a174c09d07290b2640587b6858f06ac8ce42c5813a39da078c09d01e10ae604e83e08443027411042afa7761d12136c8eb189d099e1418d2284c317f43fd4247819e23c2120c55b22f5084613e8b6282ef09d4506414189a619e2082c10f011a0412050c81926fd0276225809d035610f45a9409f90b231e204ec09d0356027c66c409d813e02740d5843118e1027604f8141014202740d58b8d02ee2fb40df8453167e111c6108a6314ca1f842098a6f289a09b42448097119245c20bbc1ab167e18ec5318a650fc2311ca26872d04ce36e204ec0a1013e05040d58413088e179c04e8b8d1842055c5f6409d900606ac2098a65171a298c6108ccf08a606fc5a4866d115e05dc48389ad012e0fbc1f883cd06c6027416b816310561ee490d8dbf0fe9028604f81ab014229cc59f40a1813e050424881ab088e179c10882371c0e237c05094150c42025c22883d10356104c253891b114e080c45a8adc8423027c0a084910356299412381638faa4e8a0abc45306760f4404e409f886205044b6821102ae179c3f08141092206ac3628c150cca2e4c53684530482361c537944d0f921f5404f8bf3011e2b8c5f58ccb02c6213c6dc865d08ee1c3c3cd858d01ca215a04fc7e114de1f543e4944d14da027c3968b4f15c636e43cb8beb199509060ab821102822e4c0df845314da12442f38c1503561b1422384130302338c120809d079a0f4404b817711bd090653684910d8a08dc3f093c9067e1e2412092990ff6311c6e442418b1e180431b89170f36165c665417784821cb4399922102ed055e0a08a7304222d0c2f38cd3086231dc22382370fc2104c45a84b301422b8c6658097067e166c22883cd02ad084642f8141887a0504108819103be4eaa108c1ab193e328c2f3814108621f84343826103562e0461a86c508fa3054a268a6f142a062440181bf267628dc3ea826d19c622bc133858f042236e4296872b09c25142136c7d506dd09a62ea900684cf1f845298dea84c329cc0a042478d8a39b211dcc15192d050621e81ab193e2c9c0a08489295a02840ca81ab1596052443b8133146e1e1c64887d507ee31843c48267258105de0bb8e3c8143122c4228329014105060d58c9f164e) (q (ReplayFast.packedGroup 6 0x20f43418b528b0f15e43f541d5805a20f42bc8237193e298c3bb87d103a9161641e8b52805b20f42bc802d046d15f622c93e88af3327c2bc8cd9083610a22bcd38f193e31c420a84288a63037c298457584b215d416a82d31b6115d671382d91b5114ce29980bd060515c685a8f2f227244f44af913e8adb01240eb92492619156e00c91f30ab501fe53c8af700fe2c622adc9bf0e01154e2ad85532231156e16a82e321e5154e16e90cc81c704e475c80e2829b485c0a6454183ca18f229cc1a105162d9404445378ea610f20ddc4190001007e00f81ba8347007c0d14185803e0612084c01f02110f6600f83d88a6b007c4d341d5803e075205bc01f016d138600f84e081e7007c0794531803e26ba1ffc01f07fd14b600f86028327007c0c9451f803e3e6a0fec01f03f9081600f82048a07007c6dc44f5803e1dc2277c01f0f9913b600f8a5a89d7007c67444e9803e259a273c01f1819042e00f810a84c7007c1314477803e11da1b7c01f06dd139600f875889ab007c4cd44d3803e4baa047c01f011d133e00f84ce899b007ca314379803e0de2235c01f08d5132e00f8964898f007c99a44c1803e49820a9c01f02a5032e00f80ca897f007c5a544bd803e2d3a083c01f020d12ee00f853481f7007c07d44b9803e4e32259c01f26e1128e00f92a68927007c9654483803e3d0a0b5c01f02d511d600f927688ab007c8c84447803e467a221c01f234110f600f86d08063007c018443b9de6414c13f906088670b942198f2d04e63c32219c28b04ea42ca215c42b213e0b64879442b85ca0b748344425884a0a346764425a0b20a0483e4335884a423419a9108884b109416f82e52231109684f82e320e90fd616a8ef2873f424c85182e320f10e76304860f24910e6606780df04310e0e71792b71ab5086600f92eb22dd027e10c809f18ed0d7e04e907c86a30bcc14c9218869f007c750877d0d961d1c6dc424396362d0210cc43d18e503ae0758b9283db00ec0b441b1a63a2cfa0c6cdbb1b7a198a036c18d00da16542cd8cba831b331c3ae85a1196d057e066823682670604a3d84251162129495541018cee06ac10693e2814f19349f8408d803e08cc9db4033873e0e64a4e824e804f007c41993310cea18cc9d4401f804e007c532885d10be29d48d88a6c805b11345a9401f946e007c016802f813a1c7a016c01f011a130425f941c804f16c400fc01f0066277a00fc4bd011a063400f929502be00cc51b89cb148601f40168a03260e0d041e8858f0b5229340138a750202029a013c677011a00bc01387e1234e288c1068877033900b64e5818d003e057c51b802d006612f40469295148601f4099806f01c2167c5264133811a18cc34886cf0d7a0d3c0d880a714ea1f841af8133099906c604685a9149a12f494a8a4300fa06ac2628f3109463c62053c85b1165007e3198033011a007c01380a7015216b439b8492831b272c0168a65031a16840708a4c831b29940af8a37031a217c459418d94ca057c51b93b312c246cc0c68a6d152228945a489f51a9207b20c6ca6502be0632016c09d046e1b2435e802d0efa1dfc2b0815f25e228dc54881b1144907b642e8a7483631054000402d82be08dc63e8681137a00b45488ec1036228dc20a8579144106c663e89bd000100b663e815f046e06c401681ed08ea28dc772841b082a289a0f6c9bd16a506c6019815f18fa02344de822506be2d4a016c9bd003e00bc016802713ca11d45a9415f811a057c10c81b103da023434884c10d921b342e5881b1fad06c6013802f003200b400f821913ca06c40af809d003208dc00f86c90d7a0d54127877d141508660af847102e215c20d8c019003e00b40d880e283e3090c77241b1836207662158c0283631a040af808d0d22130436486cd0b9606c440d89491fae076425a41b183da02320afc019011a130425f844518fa057c6ea85610ae9057e1aa808d003231f436186bd29421ce494f407989460002019c08d0d2233e4366802f00661a0403c815f18160dfa0afc03300f239a4046803301c210ec00f8027005e319c03c86810d2233e40af894903ae07640d88e2d055e2eb4a26415f846e1b2435e877d011a07b43fe809d046e02343488cf9003e05cc99e82af1ad2057a052d12520fe0b6486c4079811a00cc07086810d2233e436685cb005e1af40ed81d300f20e0c0528c9280f302343488cf9097a352c03c80330c76086410b81df03a6076c07082370d021b3c2c7839d08660cb43e8835112920fd407289f5146e29943fe8c150c3a4ecc33289610f2646cc0f889c086a3085c1a88443088e4f0442e89fa888f26445344443938628cc00a89ee886718ec1c487f5251a2f7a1cec08d0d2213042e5802f073a11d4219421984321a7a019c98d00f200cc5c480e519ae163c016801f01c627d42218a6510be217404e8001088e27445d789cc888f125c25188e88887006451b443b82e61f441964079803e00bc3678105110500ce016801f01c602343488cf90d9a00bc0b980330afe01e4052ca910fa2110a03cc08d0c6a1e8c00c8b52806705cc046869119f201e401980a513260d4c2e1403380f205cc31d808d003e1304019918704322e7a019c033005a007c0718019011a1e8c21d444386fe0cb221dcc0716a500ce0b9808d0f4600b400f80e30032) (ReplayFast.packedGroup 6 0x13d2019c033168a014457892ef013a01445788033168a12340288af1036603141068000818b084c59381b300a22bc40198b4513b607fc0628399012e2c745ed8edf08a244fa109c1b300a22bc40198b45042600020d9c05115e200cc5a2841307de06cc5a1841908362c74593846f041603121f7c019164e01445788033168a06cc5a184170c462c720d9c41300662d144048c1880a30fdc0d98b2700a2361c003405180a24bb454041b380a22a0410d803303662d12028c3ef0a220142229c27f21510fbe1fb8b4300662d142888007164e2d5c58e8803082e114c0df86330cee469c3f089db09da025c99d88af2366241c48c83ef06c6147c25383cb16c2372c3fd8aff0f921cb42a8cdeb0a05147e593833f06822bfc58581db05d1144604e869707ee2d0c0198b450a22006400084711cfd14461fb84f59b0e2c9a1fbc03323622d12019c3f700662c9c4ed885d000e12c60d587d1004d0fde01988d881cb00cc593885d000e08340198b2710b623445a1403387ee2d0c27a80e5088a00644ed84b11baa1f4494f84e50ee60174946870d00661c445aa40e593b6039227ac3f7271e2d0a1fbc85900a108de9c7817307ee4a7a08fc11f046d0b46168856c89df0b4464e44d985a23232071c2d101c500ce168803283a30b440e8434f85a20d3a00fc01f046d006600c823689a70b4499544cf85a23a82266c2d10d75131e168868489630b443dd43e385a20f8a256c2d1174d12ae1689218816b0b4405a448185a2147a217c42f046d11ae27a823688b30b44649444da6fa08da225c2d1172111261688ca6886b0b4456043d985a2191a1eac2d113b90f4616888f287830b444eb43af85a24cca1d6c2d118810dee1688bf082bb0b440ae402185a200821b6c2d106d90dde99b8236867710d411b42ff899a08da17ac2d1186500ae168802a85e70b4497942f18aee08da175c2d10aa10b9e16886be859f0b4478e40cb819608da164c2d11759093e16891de835b06b411b420f85a24c0a102c2d10bf107ae16891c283bb0b448dd41d585fe08da0e6c2f5046d06ee1758236834b0bcc11b418985e208da06ec0dd046d0616173823682fb0b44127415785a20b3a0a0c2d10ef9047e405882d023d035e028800701ae4bb4a098a8c81af035c9768ae481af4bb4562886701ae26340d58daf0ef208dc9b58a8113922adc0ab84e5153d035e4689307158a116c4c68a81139207ac0d58ad301ae2b5c2d68acf02822b6c26c84c526d62474272848f153e050c0408f3c828306ac3e7942d280a302206bcad3260e18cc4e48677035615ac29785bd01ae2b6c3e781410cf607744198185101a178a06bc45b131a2a042e3866b01ae4dac55b40d7900e12c205bc235045e05cc174405182e2001a016cb4300fa32c2003c007012e014466c802d003208dc531809d000210642358c70800f02740be8add005a298c0d2846d000e082c107886f1bc602dc1cc9115167e181430a8041009a16fc0368bed0a46039a003c02d034a11b404e83a100a2336400c8237171a0624a358b3f0002209c9c98bed079e11c405a8cdb095e03c406b846306ee398c89880a5000e3f5c2ac8780834b02740288cd9005a006411b81bb18e105f604e802d0436014466c8019046e000420c81cd18e1043e236801c80a3298c016805101cb027400c84e51baa4a7c2498ac1078103861aa855a80bb4cc43e884a3239d0146016805d00a2085c936405d805a298c02e820b01be0f6202ecb3f171a060402e8c71037e014404e802d095a113c0f788b1114e2aac04e8051005a1c7c56e8b3f0fb2333c3108a63040613945f6405d80a20274601802c80a300b4614809d167e017402892730fa22e2a028d4af18e22cfc070805d005a298c0bc817d199e4e241aa835907b2336c5f68add171a01441e781f481c32cfc016809700ba033604e864480bb00b4254805d087e025a02ed4af18e200b41058b8d09524b4466d932f1162229c3ec8ccf0c42086c56e820306aa2fb2016c0cd005a336c02e8579046e11345319419098e13ba066c02d19b601744048579046e113492e405d813a336464f805d005a336c2bc80cd046d035e17482f902b605f43dc8969199d03367258c7080bb105c000402d907a2d4c64f805d171a075459f87d10bce333c0c0802d0af208dc53184e526fa12ac2498bed1976056c65783d101ad01762c38add0382075459f802d0d1615e411b8c9f14c60374072810f0ad632b40668097040a11643ee83cd03061204638858501c226d445388f719860ebc6579301199e171c310805d125d038640387dd108e1e1c07087d11ad63a2a087c579046e070406e81d5167e327c5318cc7021e056c0be816f199e042c2e38621012e069422c87dd079a060c45188f524f20eb442d8caf06c633643e88449059218dc08fc7750309043e0728579046e070406e8591057200b453180e1019a134c10284870902025c087811f0b0a1f44225833a823f51fc1bf86c70f6a1442087c1d5167e060c64f83cd0b0e2b7415c883d0af208dc53185cf03920d8c1bd857d11f221946618caf0eee0f5426740e58af208dc06e858715ba075459f802d193e298c0728105021e05bc0ca81c901c2025c1b1806d079a060c2be88f9112601e408f4591838200b42bc823714c603742c881e9019a05bc08281fc8b23))))) (q (q (q (ReplayFast.packedGroup 6 0x34cc739854515690d4e19c824b0b0a00641178a4706a617bc6b68d611abe0f941c145ef845e291c2f786151c9a394c72b8dd10db21cfc2cb46158032181c304860b0bfa0f9430a8d43070634d230ac3e500324ef446a88ed242a08b430a83830ed6374a30ace6f074a37922f7c22f008a173c03184fb82be00c21c1c49f05262ec21a9c3390b0a35947408e891c9234dc747803d0daa02c439f859711aa375c44d8361033e3252125c22f148e08ac0ea89bf05aa0b2414d8d651d023a247248d371bae00f425b8151016629443b5416789aa00342fe86070a46149c19c86f9013a08bc0b3824b0b0e12ac52f8397053a0cc2125c09d1a0a397414884050c16464c00c8b0b094a2be20b3c25905aa092c58580190cb2196c0068389013a104411785cf03aa059c05c8231006201541c183531ba6391413d83e517750e0e16a8cff1a2e340467983e504f20e944a54167801a17f4303852704b20b5411786f903aa1fac1258b0b003217340af80710e2210f439d87d10706059c68b438385aa00641c18d471ce60454148849f28810e0e1c18115104e2b8a1c1c6070c12182c2fe8d3506a7128427d41679a0212844138ca28197196c32481e8801b032c00684d504b2390404e8e9905aa2c2c00c8d750c16059c68e91931cf20a440d0849f15f1059e065800d1d66135412c8e41013a3a6416a81d51d921b7c6ba803d09e608bc5238d4d016223548ec892511ba13242a28ebb0a3a3b0c73c8293133d032e26a82590096027430d84f30cb6181c2fe89d3034a149c2908bd1054a038c1a9800105ba1852006c4d509e6032c1c18d5b1c5e275401e8921124e485c44e85ef1ab602742c389bf04de05a40b3800d1c4228f4164829b1c6e2d6c6e645ef9ab6027471381d51c7620a42e940cb89aa0964025809d045e196432480cb1d020b540ea8b0b10723abc36e882922fa26048ec80b11a7a173c52382311a16188c6ee40cb813a13cc0658d650692275401e892b110e17bc30e813d1b19187611785cf0c0e17f429185210592024a2f7c5c915b61354025809d0c3613cc30585ef0b0e134c19e86f5137e0ebc69b8a551d6a0cc41b08d048bdf172400c8b0b0c39032e37184d504b2012c04e822f0cb2192416a81d51616032c41c8a4f0baa20a439f85ef0c4a291c69080b111b626243b146258b9e339c57181151a4208c46a9862384f62fca2f7c5cf0c0e17f40498523027a17ba26ac09d0c3608bc32d85cf0c0e19242fe948d03d213546fa40cb9616188a049c0930195188e00c85c90c3a1fac56d461d97ce0d0464c461b85ee184413046179366101401946159d5e3b246b888230ba5184639b824e8c1f0a9c3fd45bb8b763632306c6ff0e0e442414e90a886870d0c44b81ce87eb164416f83f48c0b2fbc20c8bb88bf3027467243f587ea3bd2028c01900a202745ed86830bf20f8421a883509461bd4341922708e61102028c5f900322f6c3418435013a20d425786590ca6076c02883288bf31f442fc46038c06483c71a82d51c15180e12c82d51c6517e65ed80188b830ab420145318b7e17021c0c3810a6117de5cb841916e900160028eec8bdf364c6a785d51b3d16be2c7806d0a2a0eea21dc2f50cc501c630586070b9e01c2212c577087602b428e8029084a0a042d745ad8b5a2452176ce4710620b94176443b8aee0e6c21985e3087609fc16e905c8b8301b4201c4030b820b7417290668b8343c416c9098814f170405345e39de60b7478042ed85da391a2e5ca0b003116ee16c8d788b631bd4027817c885743d48ac82d92141054e0a98100805310ac456401b8052006c59745af851a417416e90528b5b16b416e82d9212916b683282e521dd16ae10f84b48b3712840004511898e4b1221cc8130871039e08980e684cb1cb413241f3830607ca05ac0b50031129e01f93be846308c428844478466129a1cbc04b072d0df623f9401088e1034050837d087908d611a87af087901761f0805c837307840dc459784fa3c4a157c09d055d1386270819284db027413640f3813a03ca1ffc23107fd164668f8ef48b0f09642c2c58505aa0b7471d45859c4e0b5c747457d9da20b74767407180e200c22bccabd14f515de3a8857720c20b9486e457785b20b74842456d8ada36a46e082e31b6115b62b682df05ca38ea2b6ce8f05c2389a2acca4504b23a3c16d8db08aaf155c26884c0890312041b645379bd237bc4148dd689eb196432b84f5112a3a22218cb85104610c228fcc0520123d7408a8ee882f34dd44ea416f82f205bc01842839dfe109428f843305060a5c82b451f88663bfc77b82811de10da628f853706d23bd229bc2e105c63be228fcf1f1e020b7c79b436985ca3c5a1b3c16f02f20232160d1d91a220d9c1b4800f0d620b02161c74301660b0a288c0b900d200c2210c0590842505a27acebf1d7a198a276ce312929129e385853688df1f44194417b8af605ea228c7c3065d10e6349919726a5104e5ab8b5287ef18dc2dc43f187ee0fc42f743f7800e168456243f1800e0fc4a368c8887e30fc456243ef9996166c571401d901e10e400e43998daa1c0c141872284271d4c0ab41ff8dea0502062c6f503a101464df86f5045e074c0f0920f292211642519248806700cc0288677000e0fdc062405180a21444003405180a2504457840c58032) (q (ReplayFast.packedGroup 6 0x16342f985bc80ff372c3eb812b0df21f240d5863325da05c40e691a70156093421e848511de20541b7870b091a1a4c9e28711097a113c12587e1009612ac357818f003e0c9c03f85790582066c04b8bc9079e00ca03fc1cd049605c497682c1035601fc252819b9e5a209c792407fa5da00cc0d5807f082e025c60e83cf257901fe0cd807e864f06ac16083270af200cc60e819b082e0902193cf1f104e3c5a160c09719a62b8c5c98c7717e600cc65183cb03e9063e0c7818b1bf600c2126c693102610e432f8fd6815707346e5812b035617341ee93570dd61a9c22381ad0b0e2c2c00680aa849706ac55941cd9b9618cc1d581cc84833c5c22990fa83f3441478b910913e242a20e6c7d11af506b63a987470605066e5498e9f1765059e17b85bc825719dc09591a68273105c0fc412b83b60b12082c05f0061038e41e805d010a20f4065c69701ad024e337893880bb013c222868300ba156c3e8938f088211cc21f40718fa20f84272405d809e01c43968dd50fa20172038d29f009f05c443d403d8c1217f44e9803d1c7e1fe201ec09303be2bac04981a513a6012c11781db019600f416e8259060a02f41848070807b024c0ed89d3009e00f42e4800d23da3abc7398ebd1a2e35c427e81a11659032e01e85c9001a47b47408d05080a3a2427e8b2c812704ac04e80ca809f073400686090bfa1fec3fb8bd50fa2133a01ec09d007a26fc0498355009d024e0e686f5001a195c3038561027e0e5c1d79022809f013c32d86490126299c0f4803d0dea0d440258bd1009e26cc0e6813b045e173c112810500e2033c3e88bda809f00f40e685b1072618242fe82a70ff100f601e8389012500f6117865b0cb2012c027803d01c60274208840d060a02f41898070807b078c01e404f809e04ae1c980938c1217f44e987f8809f024c12c89d30b9200348f680e3136604ac7578e731ae2395c5278ebd1a2e0e3c27e81a1009e0f9458c412b834a027416e804e81c738fc1964093834a012c1178305017a262c18486b9075a01c2027c9d30b9200348f686090c1639741a48e811c923a2437c8e3f06a226cc6828405078a375c27e83a5161d00f632d86591855003604e85c9001a45ec027812b05ee00342e485e9072607ac0718389054e185c049803d1c75024e171809281c7181c2e485fd001a09040f581390e5e1ffa027c0e3001a182402741398b920bf42c3412b801a014c2e4917b045e038c0f585cf0bfa033c2ae848b0061038e2e4800d05ee45ea049c00d03d60ce402985c922f608bc2e786090bfa39cc72b85870aba02f4018819b09160a745158de8809f497c0f5403d801a07ac3ad80530b9245ec11785cf0c1217f42c3855d017a00c40cd848b053a2abc04b400d8cb6196404e800d07260e1c01e80191616024c071804f02ce04ac7138e1d142e06ec12c841107ca316c5de842307960b04484412b813a00341c98387007a038c02781670eb60934117865b0b9a1924095813905260a4413c84f50a6e1c4421e824b035a1f0c54d424b87a634720d6cb7d064e0f0a09cc03d161600645e4809d001a0e4c1c3803d01c6013c0d681668257186c04e800d07260e1c01e8b0b01c6013c0b380190376096409581ad179504ae00c8293052206b4645812b027239347298cff0a8a1474728412b9d0204ac68285450a3a3a120d6c49f03b636320b3ce5d1cf2391441481390376096209cc3e508461a9448440e3807a00341c9809d0cb219240ea8838809f00341c386090c16013c1e183c501c60c6412c40e3801a0e1c02783a1012600f41c9809d0272038c0ea8e72827339047138e1d07ca0b045e340e3801a0e1c04e804f007a038c0ea8e8e825718242fe87f881c70e8407181d51cad038e24f83e5058248ca027c093007a09345858019001a0e1c1c9809d045e196c32c804f04b210440ea8e8f1c7639cc72b849f07ca0fac1c18c5b184e3a8c75e872b074a2a6c1938536809f024c01e824d161600640068387009e02744c38e8f1c7639cc72b849f01c62c246f440e38b9a173c0d64093834a00f6006804f013a186c11786070bfa00f40498587291a02f430e812b027201c429380b1853a093a049c00d009e186c30385fd13a6149c29082a502e6038a01ec00d0c0e17f42d8803d054e2f44293403d801a186c30385fd007a149c29081db02725234450403d801a16c430d822f0c0e17f41648a5f053a148ca1483970661003630385fd001a1be401e852701261cdc2554093812602740588b0b00320034305803d2326024c1c4809d0cb6196426a920104b210447108d5b1c3a33ec51e83e5162e2bdc1e58167039d00f601e81d5001a00f45e886f90c3608bc3038609095a0b2414d83af0e361ffc5238330807b003437c809d007a0eb426a8586807b00f426a8258807b02740068093161602c40228389045e173c1159201148e356c7178e1d1c7634b40a8803d096e0f94059919b11aa21ac02a84fa82cf0b0444b40b1834a389a049c00d07120274279822f0cb619642e7833902ce135412c8411148e092c2c28b0b01260d4c28e85ef1aca3a0469b8e8f1d0a00f436f80b10a8a4de446a45ef813a096419c858500320e2430d85ef07ca393472b8d311ca239142a28119093e2afa2f7c09d04b20ce42c280190cb2196c1c484110c36316424f8e671cd6) (ReplayFast.packedGroup 6 0x9bc1508009217a31a48a34453813a423c7bf8f37088a114408b903707de2ba413781db1f76453401b805722a61b6c89681a1047e14e445f84f309fa22748a381ed0ba24f2a228c09d07de000403f839705b2219a222c09d0877000410f90368863016c514442b849e06ea211c09709fe380c39383cd19ed10460ed8fba846b1bac11a43fb84f601641fd43ef813a0e5c10e80008797027491f8000872f027481b4375813a13cc27e84dd228d0dbe02283cb05361adc0be412d80be04b457d435382de49fa168c09d0f5615d41684343813a17342ba82330e9a10f217ccfd70bf10b9604e8db11d0234dc74a8c831bad0b660ed846e84af181c3a38397001a37f206dcf8d01b640020b7c09d0e923062093c09d12163dba045c09d05b2442401c80730986022c09e812700863df452a887f1246275412b408b813a1b8c3dc82d92212130c02582e521ca0b5c8a9808b09a6076c6cd8f7d1f720454208408b813a00e403984c3045e158429f914b0086046c264892b110e022c52a808703423df402a8fb9017205ba172c09d00960ff40ed853f08463ee216cc2d9053223fa16cc09d05b2076c04e90bb05f2455c1728f7d00b200e47dc85d502d2225c90b82bb04a645541d3831522790be604e839307123ee41a1911e85cb027402c813b00960c4c269913d0a7e076c1d383091f7206846b3825322ae231c1c491d3223e2ce411642d98342095e0ed8fb883e3027481a41758e06095c391406580ca02744198b530fc2026c4278321013a20cc00081750856208c16c81f119450b6604e8833082505d604e88330e422d4a032c09d000220cc04d86c516a6193432c865d0cc2019442588151026204416781f109ce0b64574809d01a6036409f81290b1205d42e042d9813a10ac4118ca283e30274000841503a905d60ba817c816f02740f8408f816e023a131c09d141508962d08006820b010405c8104826f04dc574417b8aaa05ea104c48306ea0be2100c09d05ca00dc7bd8a612171060e8a782e52135059e7da8fa31f72257c7dd40fb8aba01341fe40af9f423eac16c8fbc81372d4c04e80fb013600640578167014d03ee04d8019015e027410080a6813703ec04d807f25a2328c4a38c59020f027400084190fd503ee933807f25a21b1413180650136328c057881115961d3c3f0878901f60274273800111be4b540d9807b015a10c2032c4cb00c903ee651809d0002209c411904f14de089204dd2d100fe001c362826306de3054933881115961d3c3f0894703aa217c04d809d172600041a9859b082a139c46f87eb0f1207d45378d8681374b4403f894703aa1b1404e8001082a037404d820901f5026e03f92d124ce2044565874f0d8a098c4a3809d0002139c46f800703aa105406e859b06a64b546c3885f06de3054332865d0cb21f843c4807b0876025c0c189bb1156163c1f7879b020e026a21dc9531e4d098e03f92d10d8a1f54131436fa4ce19343f087d306de39921e0c09d003202bc0538167040308bc933881115961d3c27380b483ab25b463840af8402075403f92d1040200649338acb0e9e02bc998877a84034b441e040a7a4ce2b2c3a7894709b201fc00092d1128e0c0c2d68497014e10ec2228c59128e4b4421d84191706117461b826304021f54630444589762ba40b182628877287420c8a38814f499c4088acb014e0c0c03f84af0276076c01583290faa12cc29840a781b2499c408807f1596231425781db058a0ca423b87d526ba12cc05343c1a6620d3a057c2f7013a2d4c4a388690ac22b2c3a387e102820f04a1980d90c76058c3c4800115d20f6405788df0b2201ec0d941dd813a44ea07cc1dd087503de07b800b01f10e0644c8c94812b02541c0442d85c60b747d2442b885a10aa21fc2d51e2910e67d482d51f5d10ae875842b223510b687582e305aa43da215c2dd21a1108e0d08d668133014c398883f23da026439b8528873f0e7c8b442f5902a0bd220bc6830a650e7e1cf82e505c2443a009c7a9002510462ea8ada880b121c22840fd81fa1c2c0d687a487d702f40ee82f51fad0b7e16f82e105c6424216fd15905be428208fc833023e20d21f2c22f04660c0a1e9c56117b5078e0f18a0b1b490f2e14d8d54810304247628030802f005c0408ad100f62cca1e2cf7f0a8a3de21e1c1090a75042e0e0810a875b012c26943ab81be033c1ff438f901e0bd21c1c9730bc60b9416c8f148103020400b4353892e0002140c28118890d460f083d086933df47b4857d12be3de2057c5110aca02ba040c08100650c9e439842a858302742cd424d8d06295c277424b9b8a210c6da4029813a00a20efcef903be3b6a0e6d15313e2451a0d5c0bd060e214c8c282f48337087c02886730ac21a8a0b3c22f0df2098a095c1ab0b5502ae10f847c80ff05c403f8dcb025602ac0cd8483260e18cc03f92ed092a121457481668337204c39040aba60e18cc03f92ed1b9604ac3f08dcf015621549a983131026304c21684828157372c09587970f3a120a03fc6771b9604ac03f87c90faa37aa03fc1cd035601fc18180bd0c661a743f0885526d24d4c17a831f05ee4d4c32e92ed02561f843198b610ff611dc281870f204501fe31987e10ff6372c37c812b06de02ac319869d234e4bb43e4824d087a12f4477870b0e1e121432e807f063e))) (q (ReplayFast.packedGroup 6 0x4c41549153018e42f4061910b011a439c3a1806307de13cc28981748263027406390bd0186017c029910b011a439c3a1803b008a018c1f78131151613cc289915302eb451c36c81750b2e14fc1d640c7813a00ec1178053011a030c082805f008a442c03183ef1d1e3a4c14d83611d3618e40c5850b225a0fe430c8325077244fc20483df09322ec2061c09d00a60234873803b008a018c1f78f7f0166030c85e829b06c23a6c4d2819f09e6144c8a9912d228e1b645db897512f6476448089e924b20dba061c78704a20cc2046c03b0376027401d805322160b248a986ff018e0a6c89690bd036a3dfc046915b0a8e25d490b80d108cd023604e803b008a0b248a9912d053642f40da8f7f0186017c04686ff07de0e4c7dd83892242072420f83a528aa231c467831f0ad6474c4ad913f235a1ab4116849908c22d9a0dac09d00761dac46388cf23a625642a3915b07263eec1c49121074a05441b586ab0421031e04e805307de0f648854053813a018c01d80c7054a0a9c14c912d1e6e454c85e89e700b20bbc46688cf110a25640da8053228e1b6427e872480a70274031803b00a61bec1ba867d1f760e4c8cc915a836b027401d80c7054a3cdc14c90bd054e14fc2ae81cc832306841eb404f813a018c01d83ef0ab60004027807f154504b629f81cc80c7018c13780c780760fbc0d2844515d1018e04e912d013a00ec025910b00c609bc3c383ef1d1e3a4c149829104f2454c79b90bd08560d845be8e9b066618e40c8850d077a1862031c09d0076018c79b809d04de0fbc063910b034a05c457440c7813a012c137829504f6454c85e80691b420654118406384de00ec1f780452056016e04e8047931a000201dc09d211e016c01d8063008e3cdc02f809d04de2a2c8a9828d2259011e04e828704ea011a031c09d1d263a3c1f7805b0076031c18180b9072e018c79b83e5020a04b402f831f227e06d485e87072216423c17b83a9228e08f445c921701a244b2096c04103b60f8c0e983eb06a2101c0e48e3928aa169c0964063813a06d485e805b018e442c01d908f07de00dca0b8063118e059445d82a283c73f5c20383ea836b027402d80c706360c0a031c09d018e442c01d908f282e494403140c7813a423c0638f37006e00ec02d83ef061e42f417788c71176018c15181658aba013426940c7813a016c896830f062642f489f83a7012e52b41df8373020900ee04e805b211e44b401d828504e6011e885830f217900ee04e805b018e3cdc896805f211e0fbc7478e9303c63eec01d82710186059414f86e5047208fc8ad86d30dce451c28b85e9008e4c8c2ef85dd011a062c9e281b503a6120214fc09d00b60c6c85e908f1172485c12a846682cb0274138908f03c63eec01d805b018e3cdc02f914d07de454c36d86ff1b2a22fc4618329113a256439184f309ee451c02386f709be4c8c04685d1033e052c0b24271813a423c0f18fbb00760b1402d80c71e6e45341f78041020a052c13891530db61bfc6ca88bf11860ca444e89590e4613cc27b9321228e067c37b84df0ba20592138c09d060605c41f78271055622e4574823884e302748ec921700b60fbc873830302e20c3c15590bd15d2343a0f1c09d00b6031c79b809d00be076c0b98367024a078c1814239813a08e48474137806e053445c8238818f0274063910b229a016c184809d211e016c18790bd04ea00dc873827101070bbc46688850e86016404480830b3228ba063c09d00e6453402d908f07de0ce408d82870606031c54f831b0561031e04e805b06720c0c063809d211e0a1c8a6811b006e108427984f9228e1bb402683cb09bd016e04e908f026e442c181805b1e6e00dc143829f01ef02748858f7f04e202748a6856f022a015c1fd8083217a21f4442888912ae239407b86ad0696116c18c913e853f02747bf81372216016c79b8115211e0a1c01b805706060fbc14f819f010621fc45d806301f60a8e7569146853f027402d8f37006609c68968185813a06847df4063813a2ff411e91530012451a02dc09d008204dc8858f7f0f0e0fbc02d914d023215bc56b85150b1652141dd84f10c6a02a202dc09d008204dc885908f030a09bc02d82a300c6454c89686db12fa027418180bd07ca0fbc7478e93165e1154340831904ba37cc07c913f012e101c1d1912080b702740c2826f026e0c0c7bf908f07de42f402d88e3118e22ec14f809d221608f48a380090aba144c6369153070a456a0c2c09d026e442c7bf908f07de061485e805b04e2238c46388bb057608f48a385130a9e02b215dc09d211e04dc88590bd04e23dfc18183ef053f03ec6419146830b02740208137060602f41f283ef1d1e3a4c0318e9b258a00c428d850b03160fe43f28618826f02747bf908f07de114479b8041026e0614873850711aa46fc90a829f229a0aec85e8f5b1d3a454c289912d0db6451c146803f22cd0aee04e87bd05750a7e04e84511e6e04dc04e8f7f0ade0614873850711b6256c3a1878707de1e4438390bd05ee26dc4c685ae826f02742288f3702e23dfc847813704de0a7c15590bd1356454a0b8c09d02e20002228c073013a3dfc222908f1e6e114408b914d08a60614873850711aa46fc5fe91530012129c8a34453813a3cdc7bf844508a2045c8a6908f006e0fbc5748453013a) (q (ReplayFast.packedGroup 6 0x1604e84af018203f44e980f71baa0064087847b0009043e4e981730a8500160d884cd0fea0e4c00240fd811a03de04e80c1060e12bc00c84d90d720c1c9c984ab060a08840ed83eb05d2182c30483c728fd031e04e80c700063e9c16b8fac818302741c6820b01820002070c09d21ae0b5c87d40c1813a375400393b50e3e12d42f38217089e0064248847b08e6027c4458825002a106406085a11979032e065843f1e3d032e16e82e31e1d031e216843881872efc20c8bf6818310640df8b1503de338c8d98cb908ca2cf2054c1cf16f219f2031c06305ba0b54880409598921064616408d813a172a031d0c705c64372027c0e1008f0b6404e804f011a011c25780df01e20bdc33f8473055e11040eb882d00c64922023c80f008d023617b80d90fa20ca403881db15d217e2031c5bb04b1013e04e804e80c302746d7405f813a40ca029c09d0ac20c0a027ca0b05ed011e04e810e808b420486d91371eea3ecc4b5913480230274008400f813a1002005c16b1c71000e214800300fe032a001c09d00020274023800b221601147bf903703a6003c34d81151e6e010433b898d000645641f78e8f1d26013c02980a90b7a01844248df280a70274222898d0cee01147bf800f0016442c81b869b03a6011c027820d000645647478e930b6606e4425913f093a2e040778c90809f0274005910b022a3cdc020800f000645641f78e8f1d26468c07e86fd0e2a1c4c8a990bd00c21dac13e80a9119e13cc2898959228e1b643914047813a000c8ac8e8f1d2619dc005910b008a3dfc81b81d3232e003c34d81151e6e01044c683e507de15ec2d492050f461e843318143041e02a403087b1087a09141818ded09d63baa022c09d008a083481b4045813a003c00191590afe19dc1f78e8f1d2602e40bd90370d36074c7eb846902b1003e04e84450016442c1f2800322b20fbc7478e93229a046408d8f7f1e6e40dc05c8041065644fc214898d03a607841069321024a465ca2a863106461e842c085830f460c0c15485210df613044ec400b813a10ec04e800b217a000c8ac83ef0616439c1cb800f1e6e0164896827f008a2ba402982a70096454c027870309a63dfc0ed91b71f76233401a81a1110a022427984fd008d014e04e83ef001e3cdc0228ae9001642f4896827f0006456484782b3006e0c5418b913f1efe0e9c08b835b229a231c00488bb228e1b9c6c44045813a002c85e912d04fe016400191590616439c0d2908f008a454c0298f7f062644fc1d382531412231a029c09d1306045c8a380092299013e04e800f1e6e002c85e800322b214fc18b8f7f039a045c2ae914c808b1ad45fe403b931a00ca007c09d0006456400590bd07de003c5748315062e09bc155913f225a3dfc8a9849b074e23ea007c09d0006456418590e7034a02740019159001e0c5c7bf400f813a423c896827324c9002e04e800306224562001c09d07de00ec0058003001e017c14c843b15d1003e001800b00760fbc0078299009d003e04e910b013a003c8a6800300c600ec1f78a9f05360a7412e8f37225a108c8a94003813a018c85e80532216017c0228f371206031c04e8003217a014c02f8063008a3cdc1f7831f21ce038c7664003813a011479b90bd00a6017c007914d00c63dfc73d84310e86000c07b90e6808b027485e80532216002c01d82c922a644b402281b51efd011604e87870076017c88583ef008a1294562405f813a442c005800f229a00ec3c383ef0232046c19f804b1efe3cdc81b80b9075a017c02283f10c6a08344f5932080a7002c1f7808d00a6013e0278ae880a7027404680531e6e003c8a6806300760a9c8a984ff012a3dfc73d84310d52000c1334095813a014c79b800f229a44b40318309030a439c019808302e600d47dd408d813a014c79b800f229a018c08b8f7f206e076c1848fbb21ce00d489680878342020a029c00b00760fbc0b882a515d1011e8f8914680170274007914d00c600ec0d281bb2216439c0058f7f02320c02005c09d0076003c8a6804b00c60fbc0058f37161640ac17b86350f8d002e04e803b034a442c0dd90e70e86003c8a6804b00c6046ca2183470006002c47088dd110247640a68087057a42f427f83250462454c1ef837319e1003e01d800f1616027401d800f008e42f414e9153011a3cdc029910b018604547bf806307de0eb40b2853f228e17ac36c84fd1ea5011e04e808d1e6e014c88580c3022a3dfc01d839707de505c46388991246011c1d6816503b614fc8a38fbb23fa456c8968389039e4482023c09d00a6442c0468f37012a0302007c09d011a3cdc029910b018604547bf803b0f0e011c85e812d001e06ec197400f813a00ec0468f3700a6442c06181151efe011c85e812d001e0302096c09d07de07ac127812d0759003e04e808d1e6e014c88580c3022a3dfc18f90e7072e011c85e9417118e2264031833f057e000c0078411013a05840d0912c808f02741cb808d1e6e04c40ed8fbb088a018c89681a1008e2be2098c09d011a3cdc029910b018604547bf8325018f127489f40c3888a02541f78ac4812b02748968053094a442a046c09d08760232022c019008a08bc05c83ad012a51b4a2a84790416086204ac09d0c824c8410b8094811b027401d80c307de011404680472641023604e80530076) (ReplayFast.packedGroup 6 0x2360008b5326a619843268d7b01921fac09f813d00ca0bd41c881e8805f00045a986c50b7e170c017847726a500be0008b530fc21b143cb879d09061fda00cc001003200bc2098c58805f00040838ca2803300040468787003232440038b530136113c3c489e1005d02360008019192210a4651800716a61f8404d844f26d2316420c85e704761fac3c48beb005f12345c040198002328c5a987e1085200649b48c5908321fac000842916a61f8400c85e704764d4c330865d0c9a328c411809b0d8a0fc4745802f0c7605cc1ae84770b861382017c001000e07ec2ed81e8803300043d18b52800300041ac802f0001005e1d383a302c10006000821f002e02d4046812b060e02aa00bc19b0003005c2138000802f00040ec8001076e06741138019000211b406a8ba3038e02840a080b508e2085c0ed8305061603c419480f3090a10a460b80ad050610cc44581b10fe2005c03d8df31df63c0c07388431341067600080d5003211b45d181c7044e08440508141016a11c410b81db060a0e7428884c7003617b42148371033a305c44581b1050610cc03d80f106521fc4375837919de4f12113c019000211b406a8ba3038e02d4238821703b6101c174421781420dbc10b86590ca6203c0a08c17111606c403d838306f626dc0568511066e12141a64141a662050206ad4710001005e056824b002e33ba065c7f50ff61f8c2414063844e018c2a98297019502d605a939308da00041aa812a813b34a406a4043813a010a0c1c09d0305059e04e8166815f02740574403813a105a200c09d0c190f1604e83c4869302741a44327813a0c9a1fdc09d0c2d0e7e04e839e87cb02741f2424d813a09321fcc09d0b210fd604e83f487df02742b642df813a0b7a0fcc09d03f1090604e8240823f027408f41ad813a06b21f1c09d08490f7e04e8558870702741c14283813a0a0a1bec09d06f90f6604e8576835f02740d74369813a0da21e5c09d08050f1e04e85ac8783027422443bd813a15c21dcc09d09ad01e604e8078866b027419a4027813a009a0fbc09d03ed0e6e04e839a814302740504227813a089a111c09d044503b604e80ec8763027470f43a9813a279a1d2c09d1dc9024604e8090873b02746ab4377813a0dda1cbc09d1c450e3604e90ea85db02741764385813a1eaa1bac09d07610dce04e907086df02749fe436b813a110a1b3c09d20b10d8604e8db286b702746ec4351813a375a1a5c09d1d110d1e04e90ba865702748464325813a3de218cc09d224d0c0e04e8f308603027487042f3813a441216ec09d22390b6604e903085ab02748a242c9813a42da162c09d22850afe04e8e80857702747bd42b1813a4522157c09d229d0aae04e910c8553027479c42a7813a4572152c09d22a90a8e04e8f80853f02748a0429b813a44ba14ac09d20710a4e04e90be851b027483d427f813a3e7a13ec09d1b6109ee04e909084f302748314275813a4222139c09d210d09c604e8fc884db02741814267813a3e9a128c09d1f69091604e8f92848702747d6423d813a440a11cc09d1e4108b604e8fb6844302746c6421b813a341210cc09d1a0d07a604e81e8842f02742074211813a1032107c09d1a6d082e04e90f883ff027479741f5813a3cd20e6c09d2211072604e91568377027489541b9813a443a0dac09d1e75067e04e909283270274854418b813a41ba0c2c09d220d05d604e90b882e30274845416d813a3ee20b5c09d1ed1058604e90ac82b302747f0414d813a42ba0a1c09d1e0d04c604e9002825b02747d14125813a3b9a087c09d225103f604e902081ef027478b40cd813a3df2062c09d1ec9030e04e84088183027487440a7813a438a052c09d21a5027e04e8ff0812b0274852405d813a4322028c09d1e21013e04e8ed0804302747ac4015813a43ea002c09d1e4900060008355002a26fc0024001802a0004038855a8003001400a89bf000a00541c686f500a21a0400c81d300021a4c06283dd08b1000604e8005002a0e340e980510ac221a410d80010d0200640ff809f11161d243018419073a312c6fc8006802b02740278015003200140288575008e00841c6404f90d2001200ac00510d20052010c5610aca03c40ed8b0505e60ca200ac355013a0014028804f002a0254052815b095e017401080cd0362305c04f809708f20f3c2058824814b014434080df019a0aba04ac09d002a05b2010c09d00020014028804f0032008420c809f08f60f02010c015004201760b9863b04d9008604e8001002a2e8c1ac800500a2013c2f38cd10032090c2278c730c0a2b7c23c8b8f03ea0f3c0668094802b0274000800500a2013c00c84a9042e082c00a82430c0a008420c8b8f0782337423080a5079e033c06f80950fca068a010c3c1013d005604e820b043612a4000800500a2013c00c84910042106442c83c10bee005455d4021843612a40028051009e006424880a703b60b1419486f10042064c00a805d15cd029e10584a9000a0144027801913ee076c19486f10042064c4124005813a00640038dd5018203dc00284a9041603f40538825013a006400084a90b5a0d54053810f0436085c248809f08c22b9c00a8511168e0e0c03d80c2821f0274105821b042e0064248841910b22aec5df8b75163e01ec00a8511070503f606083550169)))) (q (q (ReplayFast.packedGroup 6 0x174034824f053a03f400a80e10326016404180a90cfa0aac1c4887f232e06e449184b914ee033c1b682f280d304f4071807501a207840d783ad02a2029c00182050236076c003800d03a613cc1f2804309a20db4034919701aa1c54067843c81ab07340c983e9073101a602181eb04de000c09e80e300ea03440d783ad02a2029c102811b039a1b5402e873f03b6001c279946d0556268c2008395032625d40348957176a03843c7820701c90346092811b0261029e003813d01c606bc1d6832303a60c6c340800d07ca023c1668611008603542ab4075800e13cc09e80e3035e000c0c2927100be0cf416b81db014e08b419182af063605d402c9417119a221433e810e800f04f407181af000602ac003833d05ae034493880a700ea0c8c157831b063e1cf40ba879903b90346001813d000e0b5c07181af02361664028832305520c6c18f873d028607fc3838e83131e48540688004800f038c0c280f70b4601f4019898d000d04f609e81e7085103860018205018e0684070420f8b6e10a2102c0f705ae014209ec429027a2fe2038c0710029053e33a842881f3087421440cb829e10a205dc2ab047a1cf43cc40a98486082c0548014816b0cfc0898043010a02ec10d8219016a157c2b0800306d20b5c028808f059a10a4092869b0195023e05e80f907d6023a05ac21b01be02d421440df80060da416b948d00a102d65ed816f016a49fc43486f501bd02ee21480bb040a460c055820d80fa00ea102c113098e134c33b898d009200cc080807d176a033690280aa817710a408a833f0086163c076820f064a033434d84fd0156460c5cc8527028a050427193170a5e263410689430066041c49b80bb1d52039c05a812a83f704940f884fd05b1036e07b80db039907560a182a924e218a402741c583ea239c027409f813e076c133415782ae071407b828b03150716148828503bd055e002835f050e005207fd2b50f0a4d0207ec24113a60e6a06dc4fd05e502663f58353036d023e02583e50c9e196c32a8661038a070c0e3845502ae1ae425581d5011e075c00480ff013248d2047c1d7038a071c0ab86b90956012c1f2845504be09bc02a821301fa036c7ed90071f1a3b8480788e30072231c44c8c9502d23ffc1c4808e83b3064c15588e3118e226464a816904160e241d840fda67a0764171803301fa09140d0812483b33bb401941d5838a012c0e381570d7212ac1f2845504be0ad20d9c2a9056213f415241b182860b2427e83468087149402180aa8337361411082e31b31038e07191b10335038e00c80e3139e12c40cdc19b034b01fc00c41a3832a0282000c00116a5067600089d883370004433418f80022f020c4c0011db905f60008a0e82e700041ea415d800205720a8c001057105260008ae8828b0004644414180023242095c0011945047e0008bc8820f00045c041038002123a079c001193103c60008ca481cf000462c40df87f20fd40ef82d300a10356686924681a719dc00c40cf8f5a1ed419640ab803201fc0558cb281372f6c20d809a8193025c056c0ad1cb20eac27440ab8156216c00c8a41096232c2013c7d107c2009a05ac68f040902b63f2847f06ae0b2c06981a28157000464040a181ba13ea04dc75f0005023e80882691f1902360c48641066101e60e3836a80e3068409881db0485019e12183b102a20e2410540658602020c164402fa366331200cc00100e2019c00c87d50dd2019200cc001005e019c0388b53069e01943f886930d8a0064046807907ba140c3968711278a237c06c800126a611dc330865d07ba179c3408ae901be4d7416784ab031e0f8c2b44079800200bc0388b53069e01e403240678002023c00c802f16a61f84a26809b01b2019a047c001005e2d4c03887f500321b14067808d0faa0d3c3e4808f0d821542047c7d50fc2055c2418263016e12ac30782990f3e14b2046c001005e104a03cc6c5068901c617b8018805f0064226801900c24e3c03887730cfe037c0be83c1008d0066003808f011a2174017801908521934404880f14e231e431b841500f1023e61c8018811b00640178493010b000451a40798fa2047a022c69307ba213c9078474805f00bc8d88018805f006401783bb0b8601c411b8001010a05140228428805f00bc3f5404581ce06ca017c01900c21f441738435239e4cc42514019800217c401782250f122d4c00c80070b26167442f8ccb28121e6a017c00116a602346bd809b003201e416080ab02e6023c01780a121fa1c841898ae910960c1c0d28044815700045a9809b091a000400c85f1000e000404d844f0852199c0d9814923ea25848d98bc508260752050c00116a602343f086c501424d4c4098811097a1fea050c00116a602346bd80ab01420f2c6d2826c815700045a9808d0fc2183c00c8079058243f2050c0010642026a046c0010c6e18045a9808d01420eec48b82ac8143000431b862d26c202345a987e10be2026c21480ad01562ddc37a86e90faa058c46f80b50142208c84e9163051209dc88b830d218902d684b915f051209dc889830d218502b600086370c5a4d8404685f10852209c0508019058244ca055c08d085244d4250801881430004316863714261d84703408d98d602340008b530c6e1e8c2dc408d80022d4c04d9353011a18041fb81031825) (q (ReplayFast.packedGroup 6 0x4fc159814880772f340274035809a0c0c01f86e7000e00d40a4826f054200140a18bcd047e013c45c8313242e09540ff4035800e04ec0924009807200a402680070076010c00480350dd200dc0a4826f0542004429f806900ca0b140ba86e700b203d44714065806e01a40d08065006e1b9c006c4f901d1002601c804d0076010c014800700e21b9c01a814904de0a8400684f90156013402186e90022159c004400d806e00340ba4049a5c210a201dc039009a158400886f100760124038c25103b60b62024c15b065100ee0148039000e04fc2b08015029209bc00886f10da600dc024803b00ce0fb40e4403b800e04fc07184f300fa00ec09a4049802a013402480ab09fa05b40ed81fa809301342b080110de20054214863123dd00c62b0801b098e0b9c0ed80490062134c05f817f1add019e0bc86e4807300a4001838305b610a44c68033013e06841ec4029809a001c0ef827506c209f413d8279096e00e43a1822b00ce000c36f802900e20f2c09f815d01c609bc15083d9001e016438388e3118e232c8e6895512021e9c03a82ed066e02cc161887107b60d940a5828d06fe0e841d983b50a1202ac03e83d680eb09e4026827500ce00a400381df00e20f2c0ae82a1001e09bc18983c710863b32038c00313c6169449080c5242e04a41878149001e09bc1774029809a09d403380030dbe09e40ef8007008600a409f84fd0dfe052410a826f06ce0e544ba91d912ae04fc3a18173061e0c3404b878f05da0f1c22f82c280cf013413a81df000e019c021832b027e158437f8149002209bc378819f04e2076ca40827e80cf019c00a817080cf1ba401c8071018a04a4187814904de09c41af81db00cd01c608b805d01c501a60878319053631540a6406385de1b9c67e4047875e011c0e8405f85b207c44f88158806b10a43198034809b017c0558071000e01a4026855d029209bc0718063000610a403a830b060a0c24a11898d0106060c938817102ea0aec03b85fa810702ac071936d00fa075203ac0e3041a0e0a02fc04d0aba158c004402180be045c010403d807a3f5a038c04d0852460c04e91ec809b15cc003804d00d20ff403180e30706134c176811707962cbc1d281db0a56000c89180290daa13cc02b814904de10a403f81010f661e5403883270622003c61f83e704f101c60018395108625d41e39217061a238c0074069809a01a410780cb09b501a6003813f01f21e14214406784fe09e4043836680134b1c2144007800e0024031c6f30aca0042004c429000e002402e86f1036e044c34b82c701ad017606c8098806b16d44cb8bda8013002498384288013038c0038009002a02d406d82f3000e00540e6818b01ee088c2b08bdb02de49fc37881b9006a2cbc024892d048500d6003856117b605bc93f86f10372207407180b901da076c2e98242802b15843748011a4fe05bc5ed4009800e158402586f5165e054493f8257048d001e09e80070022054401a8009016201a403a80db0156018c02e80152919018e034801102a200d400480b100ea036c0558007027a00541d6405d80d2017409380b301ee015c09e80e301da08ac03a801102a200d400480b103b6019c031806901ee015c03a82f3007200440a88035001202c406d80710111019e07b82f3007212dc0e6887d10fe218c4918067022101d603480f70022001c09e80e302ca157407d81eb01da049c8f8917b04de076c02b84f30a1e47141c480a880d300440a88035001202c4003813d01c602d40b2855d01f6049c08a80de806b066c0ed83fa801301a405b80690022012c003813d03b607840e983d100ea002401a82b503d500d60e68193000608144af82f28013000c10280750326016406380350022001c1f280090dde03f407080cf097e076203ac003040a031c01a8011000e04f407183e505ae045404a812702ca0eb418080b50a7e1bbc07080cf097e359c060838d282e0e244638381014901a6008804b000e04f407183e501f6523429f8681011e0b340e383d1102e01a425e824e80d302d40fc4011827a038c001836904da004419e82e1022a031419182df0e7a0c6c1b380591d960c7c4218372802300440ab8074802304f413680110176090c034800701f60bcc1b480e300061464055807d0fe2100c1cf83b11a32112c6b34075827a0fbc1ba826d002202ec121806906d2062c01b800701f6038c6848075117e230444e892901a2029c1058c9500fa020a053c71101c608d43ab81e3014d034612182f30006100c1cf83b1089647f205dc0e303b6029e18d80ec8107062c01b824300ea22fc44e800303161b8401b81f700e2395429c4075800617840c54069800609b4008831d0556001c09e80fb03161b841b4803701b60cd411183ec8023001c09e826d01f601a405580db06d2064c02c801101c6000c03a81db01da0c8c18f80ba80eb038c055807d0486062c01b826d0006512c45c88bf242e22740b48c950762082c37587af088e0bbc155406986d2064c02c800303161b8401b813d04da02f42798069165e0124121853903ed01a600380158b6610a2003c13d01c606bc03a80d103b6000c003836904da046c191824303160aac18d80350dc200440c9800d99fa0bba003c13d01c601d406881d303c2076c00384f300060f940068151014e0814063811b006a) (ReplayFast.packedGroup 6 0x1d2436086b90d020bdc2b2805301b20b440f48343070a2c12000c6c10d7200040e3837c800309b40b786c70d821ae436585350e921d2c00380050d020bdc1a1838500023f5c35140058d7209b40d6801102be037400286cb00160654082400b8d7209b4008805d000e05bc36583a10e921d2c0d6800b001a008c2e78fd70d2a1a445da400d83a607842ff80dd01420f0c118806b001a46bc0368e1b0d1e3832006c1d303c201bc0c6815103a607842ff8fd71c1a378475b82fd02ee1b9c755400b8d7209b400880dd00ba001c36581ad032a02841e1823100d6002c0378ff52012411c7e78fe5050e04da005d1af00da18c407f400986860e1417c400784da158435c87490e9606b402e8d45000e3f5c00483310016043461785be80171b2c0b783d303450026136816f07a603740af83fe800f1b2c136816f07a603740af86b900ba038c00385610e9606b42e780a1021602046ce938b17c2047c5f98bd9177617d45ac400784da15842c7816f0d8e1b0435c86cb0a6a06b43ad805d07a60024071815f01ba0d040a2800707fe039c09580f1080a201c3378107037e002c2e785c50212069c0a0400b8d9609b40b783d3003e1ae402e8d4504de0fcc36086b90e721f94284400984de09b40b781ad0d961ae402e83d31a8a057c06e801f000e0ffc1978009011a36749628a47020a142c31c84551e56002a004c26f0d821ae44bf87390fca14246e68eb119f5001e06e800587fe0cc2001c0090026000c003804d13a6010c09f81490532038c007805b0066003421491832566040405581b100fa0c0c00281f5002e1b7c140805517690036004839300120e1c00681db002900360098003001a001c004804d13a6010c09f8149053209bc18182a9028607d40da8239096e1b7c1d4873d0452028a00ac009001e14fc003804d13a6010c09f81490532017a007c009001e0e4c1c38014801f001c026800913a6010c09f800d0096134c59780bf1ade2634009800302920a6400b800f02ce068401940178026000c0038009009a274c021813f02920a6413781c5028500560038009009a274c021813f0026012c1fe832d03b60e92009c007009a00244e980430dea1584008400d809a001c00489d30086003437a8561075d0036003804d0012274c021813f062e0c2c0a4829904de000c1a4800d0286239c0fa400d800e002402689d3008604fc0a482990616000c18a83bd002a0e940a8800f007a00343da83bf002e025a006c007001201344e9804306160e940098151002a00f43a78315045e37ac00683890186018440d4015817e05ea006c04d0012001c4e98043027e0524137830b0532000c1d2800f002a0134003800913a6010c09f81490532000c185831706920e9402b8315077a00341b181db0659003602680070012274c021813f02920a64001800f04de0034490892b242e221c4b881b102c219f41c3812c801f003c0dd400d801a005616a808b03910036001800d05920b744b883a7070e232c0b389010321004e0038009009a274c021813f04920522007c31912be0532006c95f022205841c380908013001c0048311000e00241858013002a0e0c0078059001a0f2c09f815d01c6006c13783150e6a0f641e380ab074e01f412988cb120249aa006c00700120c2c009801507060134001800d09f202ac1d2813b02921cd400dc00700120c2c00a838307be000c385804d01c60c5c176831507b2045c1e383cb074a006c2af84290d1e4acc03f81868037005401581e10036126c0c4401b8e16128c6ef40158dd2011a009c007009a0192006c27505b60c02004c0070012004c184800c8027001c1828008801b001c026800d0086002405e8013002a0f4c2b0814f071e09ac8d54015800e01341838003077a00540018007009a010c09f830701c602f421481ab049a08cc0a98677131a1a3c05e8033033a01f416680ab27da2a9499386312306149c29e81e3031203ac30983c908ae025a00ac2bf06a2257c1a54013809a00340218007027e0524137830303be0aa40a18c83009d0036004804d000e00340a4826f0542004c18181df0552050c01f86e7061200ea009c007001a0524150826f0012013418383090026005400d827b05620a8c8b2829b05260a7c01b8057074e33f4129401b829209bc150830700360d7c1b3827305de0e9c13888cb03b624040c8827e8037052413782a10612004c00a80030036056417788c71176512a00dc14904de0a841848013002a000c370803700360b945e6814904de0054001944b117e22740ed82a106b604b40a681a107d6073c0f682cd02c202443968234803700dc192806302d5004e071802103b6006c001874d0dd249fc29f801d022e031400982a2803b0e5c162817102ea0abc63482ba80371d6c00d81711da60804157401b822e031415183c500270c9462a816a801b001c09d813f009100260268007005200e400482a90562004c006813b0529003637486e7006e0524008826f0a7e158400682ae8027013400482b1055200e4014800700860a940d9813f0ac20a3c055801100621bc40578067054d002601c8029009a001c004830300a21b9c3a18035008607d41e9813f0ac21bfc00d82eb00221bc40da806902e60c34187800503fe0074027837f016608e41dc83a3002501a60048007009a00a401a80658086))) (q (ReplayFast.packedGroup 5 0x1a5c06b8341131a00cc03d800d0c42060470b88a911224c1c2c78122800b00644c68033001a18840048107025619b4002811f000e051400780f1025620044c68033010a1a5c06b8677260e48142c78141149204840df88a301ce080c064400f800e0514004812b0032263434b80d7022600340198107000a047c03d866d01e202ac0c7817d0026025c1e781f30a022294458893d0e5245b430f864310421522003c019131a00cc083800d0c42171c003800f0155001600c8005230600140788107001a006434b80d7001204ac39b8145100219b44c68033010a18840088073173205042ca852f149206fc07380ad012e118c96f809309862daa008c737028a263401980850ba247443ea9263028203bc2ca8a49037e039c056811d012e2234231802e800b0034004812b0cda00644c68033020e060407886210d2e035c08986770d1e02ac03e8011028a063c0be800502b6058c0098097002a1c7413087f50f72175c4a68951236624ec997916d0a9a039c0de921105e10056282825b12621ee449b83290a9a2c2a009c6332542065c2f240118156041c00c898d0066003431085c7001f263401981810d1a1a5c06b9307033218cc2c7812f0281003600685e701e5003600485e71c263352005c64302320dda004c0270031001e8c18018800309746d28b0b00020bfc132820880031f0c00040058c4e12242ec400184da1d243a581ad0d9600240008d9d000e02842e7815101a6198a000c0090fd61b2c36086c704da11ac0b786b90016075c0f28001000a173c006869524210016002800b03b6079436586c10d8e09b4004846b0fd6075c06e815f0e921d2c0d6808100da16fc60f400584da1d2c3a4800b03ca075c2ff81db0d41000636380050002002c0ed86cb0d8209b4004846b0fd603740af874b035a0ccc0fe810300fe038c6b7851e8017034c00480dd0d9609b400280010e921d2c0d686b90016074c00c868f02023f5c2e780110462003c19740118666003e0228102801b008c2e78bb50d224842005c1e90386070400c800901ba001400081ad001a08c4005832e801b001400081ad0666002e03f8102801309b43a4874b0d821ae400440078082367422a4005800e00142fc400781a61b04365826d000a071c35c807907b61d243a581ad0e760cec2ff838b02aa02840a884371b3a150417e8259057a23548df8ceb001635e2002c151038e078400386cb04da1d2c3a485ff000a0f6c0b781ad0e763f5c70685cf04b20bf405082bd1b3a235446b91bf121a0034253800b1a1500366d4841d04f9002e4fc84a7050e13b2003c26d0e921d2c36086b906860e14331400584da) (q (ReplayFast.packedGroup 4 0x163c03e8805093604ca000c005000201cc0078003000e00445fa8b0b00322634019869701ae01f4055873700150046002885b001f00644c680330d2e035c000807d015601cc003800500122e4c66f8cbd17e6116c39b8b991996072c585800b9b4a0ada001c41b00050006003800500322634019800900160f3404b800f14e2337c5fa8cbf01360002007c00500322634019800b079a025c003800d0d2e035c0898009002600445358bf3001e13a463b400f8c6632f433586210ba206fc5a48807149222bc4588ccb0e5224cc00780ab098a167c30f80250a09004642d8004801f18cc3f28c4705f5002e0028019131a00cc006869701ae19dc004800f00160044009c0050012390a008c6210302116c0d488a3114a46cc49b947b03de03bc08c863f0c86216c65e8ccb0a961314066400b800a006434b80d7001e0cfc19c8007131a00cc00686210012337c5ca8bf5197e19b40c081a91616228c45291b3126e2d2463c8c532516025ca1b800b22e1003e003800500322634019800d0c421a5c06b81130cee00240078cdf172a2fd465f866d0136060409c81a918f2228c45288a923661ca4448842f028e025c0559437240a1e52007c00500322634019800d0c421a5c06b800910b64c1c5c9858f030239840d44007800a002472780050032) (ReplayFast.packedGroup 2 0x128260062000c1a5001200140018e43000600040028019131a00cc00686210012116c4c680330d2e035c42d819923064c1c665802d0b1e03bc09940038002001400c898d00660034310869701ae044c5ca819923064c1c3ca8ccd0156)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40817 : (runProg 6 (evenMask 217) (s40817,get4 s40817 0) p40817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [20] [40, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h70 h78 h87 h90 h92 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40817 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 Z3108 45),(R (R Z7333 u16 16) u92 92),(R u1 Z3 1)⟩,⟨Z774,(R (R Z4298 u56 56) u120 120),Z774,Z774⟩,⟨Z1506,Z5454,Z1506,Z1506⟩,⟨(R u107 Z2228 107),Z6418,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z161,Z3353,(R Z7447 u92 92),Z161⟩,⟨Z998,(R (R Z4747 u56 56) u120 120),Z998,Z998⟩,⟨(R u87 Z1612 87),(R (R Z5757 u56 56) u120 120),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6574,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u87 Z334 87),Z3585,(R Z7648 u92 92),(R u87 Z334 87)⟩,⟨(R u70 Z1141 70),Z4950,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1859,(R Z5990 u92 92),Z1859,Z1859⟩,⟨(R u49 Z2578 49),Z6789,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3810,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1338 90),(R (R Z5273 u56 56) u120 120),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2038,(R Z6242 u16 16),Z2038,Z2038⟩,⟨(R Z2784 u120 120),Z7142,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u64 Z3169 64),(R (R Z7353 u16 16) u92 92),(R u65 Z24 65)⟩,⟨Z820,Z4536,Z820,Z820⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z5499 u56 56) u120 120),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u43 Z2246 43),(R Z6454 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z185,Z3420,Z7483,Z185⟩,⟨Z1022,Z4797,Z1022,Z1022⟩,⟨(R u64 Z1638 64),Z5781,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R Z2484 u128 128),Z6612,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R Z378 u16 16),Z3632,Z7701,(R Z378 u16 16)⟩,⟨(R u87 Z1189 87),Z5012,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1884,Z6102,Z1884,Z1884⟩,⟨(R (R Z2650 u56 56) u60 60),Z6830,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z579,Z3848,Z579,Z579⟩,⟨Z1360,(R (R Z5323 u56 56) u120 120),Z1360,Z1360⟩,⟨Z2064,(R Z6288 u16 16),Z2064,Z2064⟩,⟨(R u87 Z2832 87),Z7199,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u64 Z3216 64),(R Z7377 u16 16),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z908 u26 26),(R (R Z4606 u56 56) u120 120),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u78 Z1559 78),(R (R Z5689 u56 56) u120 120),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2306 45),Z6486,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3495,Z7537,(R u65 Z231 65)⟩,⟨Z1067,Z4862,Z1067,Z1067⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5837,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),Z6680,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z396,Z3680,Z7773,Z396⟩,⟨Z1218,Z5049,Z1218,Z1218⟩,⟨Z1944,Z6148,Z1944,Z1944⟩,⟨(R u49 Z2693 49),Z6863,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4008,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1408 u92 92),Z5373,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2100 u120 120),Z6334,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2971 u26 26),(R Z7294 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 (R (R Z3290 u56 56) u60 60) 64),(R Z7413 u92 92),(R u65 Z116 65)⟩,⟨(R u87 Z969 87),Z4688,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1588,Z5723,Z1588,Z1588⟩,⟨(R u109 Z2327 109),(R Z6536 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3547,Z7598,(R u78 (R u70 Z293 70) 78)⟩,⟨Z1108,Z4897,Z1108,Z1108⟩,⟨Z1782,Z5902,Z1782,Z1782⟩,⟨(R u49 Z2529 49),(R Z6767 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3758,Z7819,(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1253 u120 120),(R (R Z5218 u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u70 Z1985 70),(R Z6194 u92 92),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2755 u56 56),(R Z7066 u16 16),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z4116,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1469,(R (R Z5399 u56 56) u120 120),Z1469,Z1469⟩,⟨Z2201,Z6378,Z2201,Z2201⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7311 u16 16),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u109 Z3134 109),(R Z7337 u16 16),(R u1 Z7 1)⟩,⟨(R u78 Z805 78),Z4352,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1513,(R (R Z5469 u56 56) u120 120),Z1513,Z1513⟩,⟨(R u107 Z2233 107),Z6426,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z165,Z3382,Z7454,Z165⟩,⟨Z1002,Z4773,Z1002,Z1002⟩,⟨(R u87 Z1616 87),(R (R Z5764 u56 56) u120 120),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6582,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u87 Z342 87),Z3598,Z7655,(R u87 Z342 87)⟩,⟨(R u87 Z1177 87),Z4960,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1869,Z6000,Z1869,Z1869⟩,⟨(R u49 Z2591 49),Z6800,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3817,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 Z1342 90),Z5297,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2046,(R Z6252 u16 16),Z2046,Z2046⟩,⟨Z2801,(R Z7174 u16 16),Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3176,(R (R Z7357 u16 16) u92 92),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4552,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1547,Z5654,Z1547,Z1547⟩,⟨(R u107 Z2269 107),Z6459,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z189,Z3436,Z7503,Z189⟩,⟨Z1031,(R (R Z4809 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1659,Z5797,Z1659,Z1659⟩,⟨(R u49 Z2491 49),Z6624,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u70 Z382 70),Z3639,(R Z7735 u92 92),(R u70 Z382 70)⟩,⟨(R u87 Z1193 87),Z5019,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1888,Z6118,Z1888,Z1888⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6842 u92 92),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R Z590 u16 16),Z3866,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1371,Z5356,Z1371,Z1371⟩,⟨Z2077,Z6302,Z2077,Z2077⟩,⟨(R u49 Z2902 49),Z7223,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3248,(R Z7386 u16 16),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u90 Z924 90),Z4632,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u90 Z1563 90),Z5700,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 Z2314 109),Z6498,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3501,Z7569,(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1072 87),Z4867,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1754,Z5846,Z1754,Z1754⟩,⟨(R u113 Z2516 113),Z6694,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z404,Z3688,Z7779,Z404⟩,⟨(R (R Z1225 u23 23) u56 56),Z5193,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z1964,Z6156,Z1964,Z1964⟩,⟨(R u113 Z2712 113),Z6872,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4034 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1412,(R (R Z5378 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6350,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 (R u90 Z2976 90) 124),(R Z7298 u16 16),(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3320,Z7418,(R u65 Z126 65)⟩,⟨(R u87 Z980 87),Z4708,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1596 u23 23),Z5737,(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u45 Z2332 45),(R Z6544 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z304,Z3553,Z7602,Z304⟩,⟨Z1125,Z4921,Z1125,Z1125⟩,⟨(R u107 Z1815 107),Z5964,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),(R Z6773 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3762,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1276 u26 26),Z5251,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z1990,Z6208,Z1990,Z1990⟩,⟨Z2759,Z7086,Z2759,Z2759⟩⟩,⟨⟨(R u78 Z720 78),Z4207,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1475,Z5406,Z1475,Z1475⟩,⟨Z2205,Z6386,Z2205,Z2205⟩,⟨(R u107 Z3041 107),(R Z7318 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u109 Z3143 109),(R Z7341 u16 16),(R u1 Z14 1)⟩,⟨Z811,Z4476,Z811,Z811⟩,⟨Z1517,(R (R Z5477 u56 56) u120 120),Z1517,Z1517⟩,⟨(R u107 Z2237 107),Z6434,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z173,Z3395,Z7458,Z173⟩,⟨Z1006,Z4787,Z1006,Z1006⟩,⟨Z1625,(R (R Z5770 u56 56) u120 120),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6587,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z348,Z3608,Z7663,Z348⟩,⟨(R u87 Z1181 87),Z4994,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1875,Z6007,Z1875,Z1875⟩,⟨(R u113 Z2605 113),Z6809,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3823,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1352 90),Z5306,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨Z2050,(R Z6264 u16 16),Z2050,Z2050⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z7178 u16 16) u92 92),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3202,(R Z7363 u16 16),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4570,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u90 (R u78 Z1551 78) 90),Z5661,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u107 Z2273 107),Z6468,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z194,Z3463,(R Z7526 u92 92),Z194⟩,⟨Z1038,Z4848,Z1038,Z1038⟩,⟨(R Z1675 u128 128),(R (R Z5812 u56 56) u120 120),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2499 49),Z6640,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z386,Z3653,(R Z7744 u92 92),Z386⟩,⟨(R u87 Z1197 87),(R (R Z5025 u56 56) u120 120),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u45 Z1904 45),Z6126,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u124 Z2668 124),Z6849,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z612 u92 92),Z3880,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1397,Z5363,Z1397,Z1397⟩,⟨Z2084,Z6314,Z2084,Z2084⟩,⟨(R u113 Z2930 113),(R Z7248 u92 92),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3260 u128 128),(R Z7395 u16 16),(R u65 Z70 65)⟩,⟨Z936,Z4648,Z936,Z936⟩,⟨Z1573,Z5708,Z1573,Z1573⟩,⟨(R u109 Z2319 109),Z6510,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u70 Z283 70),Z3517,Z7576,(R u70 Z283 70)⟩,⟨Z1095,Z4875,Z1095,Z1095⟩,⟨Z1769,Z5855,Z1769,Z1769⟩,⟨(R u113 Z2521 113),Z6739,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3712,Z7785,(R u1 Z414 1)⟩,⟨(R u87 Z1229 87),Z5199,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R Z1969 u6 6),Z6176,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2719 113),(R Z7053 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 Z664 109),Z4048,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1430,Z5385,Z1430,Z1430⟩,⟨Z2155,Z6358,Z2155,Z2155⟩,⟨(R u124 (R u90 Z2985 90) 124),(R Z7302 u16 16),(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩⟩,⟨⟨⟨Z139,Z3324,Z7426,Z139⟩,⟨Z990,(R (R Z4718 u56 56) u120 120),Z990,Z990⟩,⟨Z1602,(R (R Z5743 u56 56) u120 120),Z1602,Z1602⟩,⟨(R u109 Z2356 109),(R Z6552 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z318,Z3560,Z7619,Z318⟩,⟨(R u70 Z1131 70),(R (R Z4933 u56 56) u120 120),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u107 Z1828 107),Z5972,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),Z6779,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3767,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1281 90),Z5259,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2008,Z6218,Z2008,Z2008⟩,⟨Z2770,(R Z7128 u92 92),Z2770,Z2770⟩⟩,⟨⟨(R Z748 u16 16),Z4220,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1490,Z5411,Z1490,Z1490⟩,⟨(R u43 Z2214 43),Z6396,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z3092 124),(R Z7323 u16 16),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3151 109),(R Z7347 u16 16),(R u65 Z20 65)⟩,⟨(R u78 Z816 78),Z4510,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1528,Z5493,Z1528,Z1528⟩,⟨(R u107 Z2241 107),Z6442,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z177,Z3413,Z7475,Z177⟩,⟨Z1016,Z4792,Z1016,Z1016⟩,⟨Z1630,(R (R Z5775 u56 56) u120 120),Z1630,Z1630⟩,⟨(R Z2457 u16 16),Z6594,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z363,Z3614,Z7678,Z363⟩,⟨(R u87 Z1185 87),Z5003,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1880,Z6016,Z1880,Z1880⟩,⟨(R u113 Z2617 113),Z6822,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3842,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R u90 Z1356 90) u92 92),Z5315,(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨Z2056,(R Z6278 u16 16),Z2056,Z2056⟩,⟨(R u87 Z2828 87),(R Z7183 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3209,(R Z7367 u16 16),(R u1 Z39 1)⟩,⟨(R Z904 u26 26),Z4582,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u78 Z1555 78),Z5671,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u107 Z2277 107),Z6476,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3488,Z7533,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1042,Z4857,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5824 u56 56) u120 120),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2507 113),Z6664,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u70 Z392 70),Z3671,Z7769,(R u70 Z392 70)⟩,⟨Z1201,(R (R Z5038 u56 56) u120 120),Z1201,Z1201⟩,⟨(R u109 Z1930 109),Z6136,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2677 u120 120),Z6853,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z616 u92 92),Z3886,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1401,Z5368,Z1401,Z1401⟩,⟨(R Z2096 u120 120),Z6324,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2946,Z7260,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 Z3267 64),Z7402,(R u1 Z91 1)⟩,⟨Z960,Z4668,Z960,Z960⟩,⟨Z1579,(R (R Z5713 u56 56) u120 120),Z1579,Z1579⟩,⟨(R u109 Z2323 109),Z6524,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3524,(R Z7589 u92 92),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1100,Z4887,Z1100,Z1100⟩,⟨Z1778,(R (R Z5864 u56 56) u120 120),Z1778,Z1778⟩,⟨(R u49 Z2525 49),Z6758,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z455,Z3733,Z7791,Z455⟩,⟨(R u87 Z1235 87),(R (R Z5204 u56 56) u120 120),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u70 Z1979 70),Z6184,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2731,(R Z7059 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R Z4105 u56 56) u120 120),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R (R Z1439 u26 26) u60 60),(R (R Z5393 u56 56) u120 120),(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨Z2177,Z6368,Z2177,Z2177⟩,⟨(R u90 Z2991 90),(R Z7307 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨Z156,Z3328,Z7432,Z156⟩,⟨Z994,Z4740,Z994,Z994⟩,⟨(R u87 Z1606 87),(R (R Z5749 u56 56) u120 120),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2360 109),(R Z6562 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z325 u23 23),Z3578,Z7634,(R Z325 u23 23)⟩,⟨Z1136,Z4942,Z1136,Z1136⟩,⟨Z1850,Z5980,Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z6784,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3795,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1287 90),Z5269,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2021,(R Z6234 u16 16),Z2021,Z2021⟩,⟨Z2780,Z7138,Z2780,Z2780⟩⟩,⟨⟨Z753,Z4248,Z753,Z753⟩,⟨Z1497,Z5444,Z1497,Z1497⟩,⟨(R u43 Z2224 43),(R Z6410 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7328 u16 16),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 Z3115 45),(R Z7334 u16 16),(R u1 Z4 1)⟩,⟨Z775,(R (R Z4300 u56 56) u120 120),Z775,Z775⟩,⟨Z1507,Z5458,Z1507,Z1507⟩,⟨(R u107 Z2229 107),Z6420,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z162,Z3355,(R Z7448 u92 92),Z162⟩,⟨Z999,Z4749,Z999,Z999⟩,⟨(R u87 Z1613 87),Z5759,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6576,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨(R u87 Z336 87),Z3586,Z7652,(R u87 Z336 87)⟩,⟨Z1143,Z4951,Z1143,Z1143⟩,⟨Z1862,(R Z5992 u92 92),Z1862,Z1862⟩,⟨(R u49 Z2579 49),Z6790,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3811,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1339 90),Z5275,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2041,(R Z6244 u16 16),Z2041,Z2041⟩,⟨Z2785,Z7143,Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u64 Z3171 64),(R (R Z7354 u16 16) u92 92),(R u65 Z25 65)⟩,⟨Z822,(R (R Z4538 u56 56) u120 120),Z822,Z822⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R Z5504 u56 56) u120 120),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u43 Z2247 43),(R Z6456 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z186,Z3432,Z7484,Z186⟩,⟨Z1025,Z4798,Z1025,Z1025⟩,⟨(R u64 Z1640 64),(R (R Z5784 u56 56) u120 120),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R Z2485 u128 128),Z6614,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z3633,Z7708,(R (R Z379 u6 6) u16 16)⟩,⟨(R u87 Z1190 87),Z5015,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1885,(R Z6108 u16 16),Z1885,Z1885⟩,⟨(R Z2651 u56 56),Z6833,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z587 u16 16),Z3849,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1361,Z5352,Z1361,Z1361⟩,⟨Z2067,Z6296,Z2067,Z2067⟩,⟨(R u87 Z2833 87),Z7206,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z3220 64),(R Z7379 u16 16),(R u65 Z63 65)⟩,⟨(R u90 Z920 90),(R (R Z4608 u56 56) u120 120),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1560,Z5692,Z1560,Z1560⟩,⟨(R u45 Z2310 45),Z6488,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3496,Z7546,(R u65 Z232 65)⟩,⟨(R Z1068 u23 23),Z4863,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1731,(R (R Z5839 u56 56) u120 120),Z1731,Z1731⟩,⟨(R u113 Z2513 113),Z6682,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z397,Z3682,Z7776,Z397⟩,⟨(R Z1222 u23 23),(R (R Z5052 u56 56) u120 120),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z1949,Z6150,Z1949,Z1949⟩,⟨(R u49 Z2694 49),Z6869,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4012,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1409 u92 92),Z5374,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2101 u120 120),Z6336,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R (R Z2972 u26 26) u60 60),(R Z7295 u16 16),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3317,Z7414,(R u65 Z117 65)⟩,⟨Z970,(R (R Z4694 u56 56) u120 120),Z970,Z970⟩,⟨Z1591,Z5724,Z1591,Z1591⟩,⟨(R u109 Z2328 109),(R Z6538 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u70 Z296 70),Z3548,Z7599,(R u70 Z296 70)⟩,⟨Z1110,(R (R Z4899 u56 56) u120 120),Z1110,Z1110⟩,⟨Z1784,Z5906,Z1784,Z1784⟩,⟨(R u49 Z2530 49),(R Z6768 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z3759,Z7835,(R (R Z482 u14 14) u26 26)⟩,⟨Z1254,Z5221,Z1254,Z1254⟩,⟨(R u70 Z1987 70),(R Z6196 u92 92),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R Z2756 u56 56),Z7069,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4120,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1470,Z5401,Z1470,Z1470⟩,⟨Z2202,Z6380,Z2202,Z2202⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7313 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3137 109),(R Z7338 u16 16),(R u1 Z8 1)⟩,⟨(R u78 Z806 78),(R (R Z4354 u56 56) u120 120),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1514,Z5472,Z1514,Z1514⟩,⟨(R u107 Z2234 107),Z6428,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z166,Z3388,Z7455,Z166⟩,⟨Z1003,Z4774,Z1003,Z1003⟩,⟨Z1617,Z5766,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6584,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u87 Z343 87),Z3601,Z7656,(R u87 Z343 87)⟩,⟨(R u87 Z1178 87),Z4961,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1870,Z6002,Z1870,Z1870⟩,⟨(R u113 Z2602 113),Z6801,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3818,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1343 90),Z5302,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2047,(R (R Z6256 u16 16) u92 92),Z2047,Z2047⟩,⟨Z2804,(R Z7175 u16 16),Z2804,Z2804⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3183,(R (R Z7358 u16 16) u92 92),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4560,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u78 Z1548 78),Z5656,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2270 107),Z6460,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z190,Z3437,Z7507,Z190⟩,⟨Z1034,Z4812,Z1034,Z1034⟩,⟨(R Z1672 u92 92),(R (R Z5798 u56 56) u120 120),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u49 Z2492 49),Z6630,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u70 Z383 70),Z3641,(R Z7736 u92 92),(R u70 Z383 70)⟩,⟨(R u87 Z1194 87),Z5020,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1889,Z6120,Z1889,Z1889⟩,⟨(R u124 Z2662 124),(R Z6843 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z596,Z3868,Z596,Z596⟩,⟨Z1378,(R (R Z5359 u56 56) u120 120),Z1378,Z1378⟩,⟨Z2079,Z6304,Z2079,Z2079⟩,⟨Z2916,Z7224,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3252,(R Z7388 u16 16),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u90 Z926 90),(R (R Z4634 u56 56) u120 120),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z5701,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u109 Z2315 109),Z6500,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u70 Z276 70),Z3503,Z7572,(R u70 Z276 70)⟩,⟨(R u87 Z1082 87),Z4870,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1755,(R (R Z5848 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u113 Z2517 113),Z6696,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z406,Z3691,Z7782,Z406⟩,⟨(R (R Z1226 u23 23) u56 56),Z5196,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R Z1965 u6 6),Z6160,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2713 113),Z6879,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4036 u56 56) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1418,Z5380,Z1418,Z1418⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6352,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2978,(R Z7299 u16 16),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3321,Z7419,(R u65 Z127 65)⟩,⟨(R u87 Z981 87),(R (R Z4714 u56 56) u120 120),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1599,(R (R Z5739 u56 56) u120 120),Z1599,Z1599⟩,⟨(R u45 Z2334 45),(R Z6546 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z305,Z3555,Z7603,Z305⟩,⟨(R u70 Z1127 70),Z4926,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u107 Z1818 107),(R Z5966 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),(R Z6774 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3763,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1278 u26 26),(R (R Z5254 u56 56) u120 120),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z1996,Z6212,Z1996,Z1996⟩,⟨(R Z2760 u56 56),Z7098,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z724,Z4208,Z724,Z724⟩,⟨Z1477,Z5407,Z1477,Z1477⟩,⟨Z2206,Z6388,Z2206,Z2206⟩,⟨(R u107 Z3042 107),(R Z7320 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u109 Z3145 109),(R (R Z7343 u16 16) u92 92),(R u1 Z16 1)⟩,⟨Z813,Z4496,Z813,Z813⟩,⟨Z1519,(R (R Z5484 u56 56) u120 120),Z1519,Z1519⟩,⟨(R u107 Z2238 107),Z6436,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z174,Z3397,Z7459,Z174⟩,⟨Z1007,Z4788,Z1007,Z1007⟩,⟨Z1626,Z5772,Z1626,Z1626⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6588,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z353,Z3609,Z7667,Z353⟩,⟨(R u87 Z1182 87),(R (R Z4998 u56 56) u120 120),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1876,Z6008,Z1876,Z1876⟩,⟨(R u113 Z2612 113),Z6812,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3825,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u90 Z1353 90),(R (R Z5308 u56 56) u120 120),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2051,(R Z6266 u16 16),Z2051,Z2051⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z7179 u16 16),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩⟩,⟨⟨⟨Z35,(R Z3206 u128 128),(R Z7364 u16 16),Z35⟩,⟨(R u113 (R u65 Z875 65) 113),Z4572,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u90 Z1552 90),Z5662,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6470,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩,⟨⟨(R u1 Z206 1),Z3464,(R Z7527 u92 92),(R u1 Z206 1)⟩,⟨(R Z1039 u92 92),Z4850,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5813 u56 56) u120 120),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2500 49),Z6646,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z387,Z3654,(R Z7748 u92 92),Z387⟩,⟨(R u87 Z1198 87),Z5028,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1913,(R Z6130 u92 92),Z1913,Z1913⟩,⟨(R u124 Z2669 124),Z6850,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z613,Z3881,Z613,Z613⟩,⟨Z1398,Z5364,Z1398,Z1398⟩,⟨Z2086,Z6316,Z2086,Z2086⟩,⟨(R u113 Z2934 113),(R Z7251 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3261 u128 128),Z7398,(R u65 Z71 65)⟩,⟨(R Z957 u23 23),(R (R Z4658 u56 56) u120 120),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1575,Z5710,Z1575,Z1575⟩,⟨(R u109 Z2320 109),Z6514,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3519,Z7579,(R u78 (R u70 Z284 70) 78)⟩,⟨Z1096,(R (R Z4879 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1771,(R (R Z5858 u56 56) u120 120),Z1771,Z1771⟩,⟨Z2522,Z6742,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z434 65),Z3716,Z7787,(R u65 Z434 65)⟩,⟨(R u87 Z1230 87),Z5200,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z1972,Z6178,Z1972,Z1972⟩,⟨(R u113 Z2720 113),(R Z7054 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z4056,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R Z1434 u26 26),(R (R Z5386 u56 56) u120 120),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2174,(R Z6362 u92 92),Z2174,Z2174⟩,⟨(R u124 Z2986 124),(R Z7303 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨Z141,Z3325,Z7428,Z141⟩,⟨Z991,(R (R Z4719 u56 56) u120 120),Z991,Z991⟩,⟨(R u87 Z1603 87),Z5745,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2357 109),(R Z6554 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z321 u23 23),Z3561,Z7623,(R Z321 u23 23)⟩,⟨(R u70 Z1133 70),Z4936,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1837,Z5974,Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z6780,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3769,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1283 90),(R (R Z5264 u56 56) u120 120),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2012,Z6220,Z2012,Z2012⟩,⟨Z2777,(R Z7129 u92 92),Z2777,Z2777⟩⟩,⟨⟨(R Z749 u16 16),Z4236,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1491,(R (R Z5413 u56 56) u120 120),Z1491,Z1491⟩,⟨(R u43 Z2216 43),Z6402,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7325 u16 16),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3153,(R Z7348 u16 16),(R u65 Z21 65)⟩,⟨(R u78 Z817 78),Z4512,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1534,Z5494,Z1534,Z1534⟩,⟨Z2242,Z6444,Z2242,Z2242⟩⟩,⟨⟨Z178,Z3415,Z7476,Z178⟩,⟨Z1018,Z4793,Z1018,Z1018⟩,⟨(R u64 Z1632 64),Z5777,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2479,Z6596,Z2479,Z2479⟩⟩,⟨⟨Z372,Z3616,Z7683,Z372⟩,⟨(R u87 Z1186 87),Z5007,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1881,Z6020,Z1881,Z1881⟩,⟨Z2626,Z6823,Z2626,Z2626⟩⟩,⟨⟨(R u107 Z558 107),Z3843,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R u90 Z1357 90) u92 92),Z5316,(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨Z2058,(R Z6280 u16 16),Z2058,Z2058⟩,⟨(R u87 Z2829 87),(R Z7184 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3210 u128 128),(R Z7368 u16 16),(R u1 Z43 1)⟩,⟨(R Z905 u26 26),Z4584,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u90 Z1556 90),(R (R Z5676 u56 56) u120 120),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6478,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3489,Z7534,(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1063 u23 23),Z4858,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5828 u56 56) u120 120),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2508 113),Z6666,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u70 Z393 70),Z3672,Z7770,(R u70 Z393 70)⟩,⟨Z1212,(R (R Z5043 u56 56) u120 120),Z1212,Z1212⟩,⟨(R u109 Z1931 109),Z6140,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,Z6854,Z2681,Z2681⟩⟩,⟨⟨(R Z617 u92 92),Z3892,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1403,(R (R Z5369 u56 56) u120 120),Z1403,Z1403⟩,⟨Z2097,Z6326,Z2097,Z2097⟩,⟨Z2952,Z7261,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 Z3268 64),Z7406,(R u1 Z100 1)⟩,⟨(R Z962 u23 23),Z4676,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1582,Z5715,Z1582,Z1582⟩,⟨(R u109 Z2324 109),(R Z6533 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u70 Z289 70),Z3525,(R Z7591 u92 92),(R u70 Z289 70)⟩,⟨Z1102,(R (R Z4890 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1779,(R (R Z5865 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u49 Z2526 49),(R Z6764 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z459,Z3735,Z7792,Z459⟩,⟨Z1238,Z5206,Z1238,Z1238⟩,⟨Z1981,Z6186,Z1981,Z1981⟩,⟨Z2734,(R Z7060 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R (R Z4106 u56 56) u120 120),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1466,Z5395,Z1466,Z1466⟩,⟨Z2178,Z6372,Z2178,Z2178⟩,⟨Z2999,(R Z7308 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z158,Z3341,Z7435,Z158⟩,⟨Z995,Z4741,Z995,Z995⟩,⟨(R u87 Z1607 87),Z5752,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2361 109),(R Z6564 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z328,Z3581,(R Z7643 u92 92),Z328⟩,⟨(R u70 Z1137 70),Z4946,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1852,Z5982,Z1852,Z1852⟩,⟨(R u113 Z2558 113),Z6785,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3797,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1290 90),Z5270,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2025,(R Z6235 u16 16),Z2025,Z2025⟩,⟨(R Z2781 u120 120),Z7139,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z758,Z4252,Z758,Z758⟩,⟨Z1500,Z5448,Z1500,Z1500⟩,⟨(R u43 Z2225 43),(R Z6412 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),(R Z7329 u16 16),(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u45 Z3117 45),(R Z7335 u16 16),(R u1 Z5 1)⟩,⟨Z776,Z4312,Z776,Z776⟩,⟨Z1509,Z5459,Z1509,Z1509⟩,⟨(R u107 Z2230 107),Z6422,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z163,Z3357,(R Z7449 u92 92),Z163⟩,⟨Z1000,Z4750,Z1000,Z1000⟩,⟨Z1614,Z5760,Z1614,Z1614⟩,⟨Z2382,Z6578,Z2382,Z2382⟩⟩,⟨⟨(R u87 Z340 87),Z3589,Z7653,(R u87 Z340 87)⟩,⟨(R u87 Z1175 87),Z4955,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1863,Z5994,Z1863,Z1863⟩,⟨(R u49 Z2587 49),Z6794,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u43 Z525 43),Z3813,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u90 Z1340 90),Z5276,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2043,(R Z6246 u16 16),Z2043,Z2043⟩,⟨(R Z2786 u120 120),Z7160,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u64 Z3172 64),(R (R Z7355 u16 16) u92 92),(R u65 Z26 65)⟩,⟨Z828,(R (R Z4540 u56 56) u120 120),Z828,Z828⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R Z5505 u56 56) u120 120),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u43 Z2249 43),Z6457,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z187,Z3433,Z7492,Z187⟩,⟨Z1027,Z4807,Z1027,Z1027⟩,⟨(R u64 Z1643 64),(R (R Z5785 u56 56) u120 120),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R Z2486 u128 128),Z6616,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u70 Z380 70),Z3635,(R Z7733 u92 92),(R u70 Z380 70)⟩,⟨(R u87 Z1191 87),Z5016,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1886,Z6112,Z1886,Z1886⟩,⟨(R Z2652 u60 60),(R Z6839 u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z588 u16 16),Z3854,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1362,Z5353,Z1362,Z1362⟩,⟨(R Z2072 u56 56),Z6298,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R Z2834 u120 120),Z7215,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3229,(R Z7381 u16 16),(R u65 Z64 65)⟩,⟨Z922,Z4616,Z922,Z922⟩,⟨(R u78 Z1561 78),(R (R Z5694 u56 56) u120 120),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u45 Z2312 45),(R Z6494 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3498,Z7555,(R u65 Z237 65)⟩,⟨(R u87 Z1070 87),(R (R Z4864 u56 56) u120 120),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1742,Z5841,Z1742,Z1742⟩,⟨(R u113 Z2514 113),Z6684,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z398,Z3683,Z7777,Z398⟩,⟨(R (R Z1223 u23 23) u56 56),(R (R Z5053 u56 56) u120 120),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z1955,Z6152,Z1955,Z1955⟩,⟨(R u49 Z2700 49),Z6870,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4030,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1410 u92 92),Z5375,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2102,Z6338,Z2102,Z2102⟩,⟨(R u124 Z2973 124),(R Z7296 u16 16),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3318,Z7415,(R u65 Z118 65)⟩,⟨Z971,(R (R Z4696 u56 56) u120 120),Z971,Z971⟩,⟨(R Z1593 u23 23),Z5733,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u45 Z2330 45),(R Z6540 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z300,Z3550,Z7600,Z300⟩,⟨Z1113,(R (R Z4900 u56 56) u120 120),Z1113,Z1113⟩,⟨(R u43 Z1789 43),Z5960,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2531 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3760,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1273,Z5247,Z1273,Z1273⟩,⟨(R u70 Z1988 70),Z6198,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2757 u56 56),Z7073,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4192,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1471,Z5402,Z1471,Z1471⟩,⟨Z2203,Z6382,Z2203,Z2203⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7314 u16 16),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u109 Z3139 109),(R Z7339 u16 16),(R u1 Z9 1)⟩,⟨(R u78 Z807 78),(R (R Z4356 u56 56) u120 120),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1515,Z5475,Z1515,Z1515⟩,⟨(R u107 Z2235 107),Z6430,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z167,Z3392,Z7456,Z167⟩,⟨Z1004,(R (R Z4780 u56 56) u120 120),Z1004,Z1004⟩,⟨(R u87 Z1618 87),Z5768,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6585,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u87 Z345 87),Z3602,Z7657,(R u87 Z345 87)⟩,⟨(R u87 Z1179 87),(R (R Z4962 u56 56) u120 120),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1873,Z6005,Z1873,Z1873⟩,⟨(R u113 Z2603 113),Z6802,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3820,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1350 90),(R (R Z5303 u56 56) u120 120),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2048,(R Z6258 u16 16),Z2048,Z2048⟩,⟨(R Z2808 u56 56),(R Z7176 u16 16),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3189,(R (R Z7360 u16 16) u92 92),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4566,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1549,Z5658,Z1549,Z1549⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6464,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨Z192,Z3460,Z7513,Z192⟩,⟨(R Z1036 u92 92),Z4838,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5805,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2495 49),Z6632,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z384,Z3649,(R Z7737 u92 92),Z384⟩,⟨(R u87 Z1195 87),Z5023,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1890,Z6122,Z1890,Z1890⟩,⟨(R u124 Z2663 124),(R Z6844 u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z602,Z3874,Z602,Z602⟩,⟨Z1383,Z5361,Z1383,Z1383⟩,⟨Z2080,Z6308,Z2080,Z2080⟩,⟨(R u113 Z2924 113),Z7229,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3255,(R Z7390 u16 16),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u90 Z927 90),(R (R Z4636 u56 56) u120 120),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u78 Z1565 78),(R (R Z5703 u56 56) u120 120),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u109 Z2316 109),Z6506,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3505,Z7573,(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1083 87),Z4871,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1756,(R (R Z5849 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R Z6732 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3707,Z7783,(R u1 Z408 1)⟩,⟨(R Z1227 u56 56),Z5197,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R Z1966 u6 6),Z6162,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2714 113),(R Z7037 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u109 Z660 109),Z4044,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1419,Z5381,Z1419,Z1419⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6354,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z2983 124),(R Z7300 u16 16),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3322,(R Z7424 u92 92),(R u65 Z128 65)⟩,⟨Z986,(R (R Z4716 u56 56) u120 120),Z986,Z986⟩,⟨(R u87 Z1600 87),Z5741,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2335 45),(R Z6548 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z307,Z3557,Z7607,Z307⟩,⟨Z1128,Z4927,Z1128,Z1128⟩,⟨(R u107 Z1819 107),(R Z5968 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),(R Z6775 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3764,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1279 u26 26),Z5257,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z1997,Z6214,Z1997,Z1997⟩,⟨Z2768,Z7103,Z2768,Z2768⟩⟩,⟨⟨(R Z746 u16 16),Z4214,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1480,(R (R Z5408 u56 56) u120 120),Z1480,Z1480⟩,⟨(R u43 Z2210 43),Z6392,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u107 Z3044 107),(R Z7321 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z3147 109),(R Z7344 u16 16),(R u1 Z18 1)⟩,⟨(R u78 Z814 78),(R (R Z4498 u56 56) u120 120),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1521,Z5489,Z1521,Z1521⟩,⟨(R u107 Z2239 107),Z6438,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z175,Z3399,Z7464,Z175⟩,⟨Z1008,Z4789,Z1008,Z1008⟩,⟨Z1627,Z5773,Z1627,Z1627⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6590,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z359,Z3610,Z7674,Z359⟩,⟨(R u87 Z1183 87),Z5000,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1877,Z6012,Z1877,Z1877⟩,⟨(R u113 Z2614 113),Z6814,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3830,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R u90 Z1354 90) u92 92),(R (R Z5309 u56 56) u120 120),(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨Z2053,(R Z6270 u16 16),Z2053,Z2053⟩,⟨(R (R Z2812 u23 23) u56 56),(R Z7181 u16 16),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3207 u128 128),(R Z7365 u16 16),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4574 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u78 Z1553 78),(R (R Z5668 u56 56) u120 120),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2275 107),Z6472,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u1 Z211 1),Z3465,Z7531,(R u1 Z211 1)⟩,⟨(R Z1040 u92 92),Z4851,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5816,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2505 49),Z6648,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u70 Z390 70),Z3665,(R Z7755 u92 92),(R u70 Z390 70)⟩,⟨(R u87 Z1199 87),(R (R Z5032 u56 56) u120 120),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u109 Z1918 109),(R Z6132 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2670,Z6851,Z2670,Z2670⟩⟩,⟨⟨(R Z614 u92 92),Z3883,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1399,Z5365,Z1399,Z1399⟩,⟨Z2090,Z6318,Z2090,Z2090⟩,⟨(R u113 Z2937 113),Z7258,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z88,(R Z3262 u128 128),Z7399,Z88⟩,⟨(R Z958 u23 23),(R (R Z4660 u56 56) u120 120),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1576,Z5711,Z1576,Z1576⟩,⟨(R u109 Z2321 109),Z6516,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u70 Z285 70),Z3521,Z7584,(R u70 Z285 70)⟩,⟨Z1097,Z4882,Z1097,Z1097⟩,⟨Z1772,(R (R Z5859 u56 56) u120 120),Z1772,Z1772⟩,⟨(R u49 Z2523 49),(R Z6748 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3719,Z7788,(R u65 Z440 65)⟩,⟨(R u87 Z1232 87),Z5201,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u70 Z1973 70),Z6180,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2725 113),(R Z7055 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z700 78),Z4084,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R Z1435 u26 26) u60 60),Z5388,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨Z2175,(R Z6364 u92 92),Z2175,Z2175⟩,⟨(R u124 (R u90 Z2987 90) 124),(R Z7304 u16 16),(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩⟩,⟨⟨⟨Z148,Z3326,Z7429,Z148⟩,⟨Z992,(R (R Z4720 u56 56) u120 120),Z992,Z992⟩,⟨Z1604,Z5746,Z1604,Z1604⟩,⟨(R u109 Z2358 109),(R Z6556 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z323 u23 23),Z3572,Z7627,(R Z323 u23 23)⟩,⟨Z1134,Z4937,Z1134,Z1134⟩,⟨Z1841,Z5976,Z1841,Z1841⟩,⟨(R u113 Z2555 113),Z6781,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3793,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1284 90),Z5267,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2018,Z6226,Z2018,Z2018⟩,⟨Z2778,(R Z7131 u92 92),Z2778,Z2778⟩⟩,⟨⟨Z750,(R (R Z4240 u56 56) u120 120),Z750,Z750⟩,⟨Z1493,(R (R Z5414 u56 56) u120 120),Z1493,Z1493⟩,⟨(R u43 Z2218 43),Z6404,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R Z7326 u16 16),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3158,(R Z7349 u16 16),(R u65 Z22 65)⟩,⟨(R u78 Z818 78),Z4514,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z5495 u56 56) u120 120),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u43 Z2243 43),Z6450,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z182,Z3417,Z7477,Z182⟩,⟨Z1019,Z4794,Z1019,Z1019⟩,⟨(R u64 Z1634 64),Z5778,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R Z2482 u128 128),Z6604,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z3618,Z7698,(R (R Z375 u6 6) u16 16)⟩,⟨(R u87 Z1187 87),(R (R Z5008 u56 56) u120 120),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1882,Z6022,Z1882,Z1882⟩,⟨Z2628,Z6824,Z2628,Z2628⟩⟩,⟨⟨Z559,Z3845,Z559,Z559⟩,⟨(R u90 Z1358 90),Z5317,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z2060,(R Z6284 u16 16),Z2060,Z2060⟩,⟨Z2830,(R Z7186 u16 16),Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3211,(R Z7370 u16 16),(R u1 Z44 1)⟩,⟨Z906,Z4588,Z906,Z906⟩,⟨(R u90 (R u78 Z1557 78) 90),Z5679,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u45 Z2299 45),Z6480,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3491,Z7535,(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1064 u23 23),Z4859,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5833 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),Z6674,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u70 Z394 70),Z3674,Z7771,(R u70 Z394 70)⟩,⟨Z1213,Z5045,Z1213,Z1213⟩,⟨Z1939,Z6142,Z1939,Z1939⟩,⟨(R u49 Z2682 49),Z6856,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z618,Z3984,Z618,Z618⟩,⟨Z1404,Z5371,Z1404,Z1404⟩,⟨(R Z2098 u120 120),Z6328,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R (R Z2968 u26 26) u60 60),Z7262,(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u64 Z3274 64),Z7407,(R u1 Z104 1)⟩,⟨(R u87 Z967 87),(R (R Z4678 u56 56) u120 120),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1584,Z5716,Z1584,Z1584⟩,⟨(R u109 Z2325 109),(R Z6534 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3545,(R Z7593 u92 92),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1104,(R (R Z4894 u56 56) u120 120),Z1104,Z1104⟩,⟨Z1780,Z5868,Z1780,Z1780⟩,⟨(R u49 Z2527 49),(R Z6765 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z463,Z3737,Z7794,Z463⟩,⟨Z1241,Z5207,Z1241,Z1241⟩,⟨(R u70 Z1982 70),Z6188,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2753,(R Z7062 u16 16),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z709 78),(R (R Z4107 u56 56) u120 120),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1467,Z5396,Z1467,Z1467⟩,⟨Z2195,Z6374,Z2195,Z2195⟩,⟨(R u43 Z3018 43),(R Z7309 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z159,Z3351,(R Z7444 u92 92),Z159⟩,⟨Z996,Z4745,Z996,Z996⟩,⟨Z1608,Z5755,Z1608,Z1608⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6570,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z331,Z3582,(R Z7646 u92 92),Z331⟩,⟨(R u70 Z1138 70),Z4947,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1853,Z5984,Z1853,Z1853⟩,⟨Z2575,Z6787,Z2575,Z2575⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3799,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1293,Z5271,Z1293,Z1293⟩,⟨Z2029,(R Z6236 u16 16),Z2029,Z2029⟩,⟨(R Z2782 u120 120),Z7140,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z772,Z4272,Z772,Z772⟩,⟨Z1501,Z5449,Z1501,Z1501⟩,⟨(R u107 Z2226 107),Z6414,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),(R Z7330 u16 16),(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u45 Z3121 45),(R Z7336 u16 16),(R u1 Z6 1)⟩,⟨(R u78 Z804 78),Z4350,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1510,(R (R Z5460 u56 56) u120 120),Z1510,Z1510⟩,⟨(R u107 Z2232 107),Z6424,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z164,Z3359,Z7453,Z164⟩,⟨Z1001,Z4768,Z1001,Z1001⟩,⟨(R u87 Z1615 87),Z5763,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6580,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z341,Z3591,Z7654,Z341⟩,⟨(R u87 Z1176 87),Z4956,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1866,Z5996,Z1866,Z1866⟩,⟨(R u49 Z2588 49),Z6797,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u43 Z530 43),Z3814,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u90 Z1341 90),(R (R Z5288 u56 56) u120 120),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2044,(R Z6248 u16 16),Z2044,Z2044⟩,⟨Z2787,(R Z7173 u16 16),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 Z3173 64),(R (R Z7356 u16 16) u92 92),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4548,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u90 Z1546 90),Z5653,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u43 Z2251 43),Z6458,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z188,Z3434,(R Z7502 u92 92),Z188⟩,⟨Z1028,Z4808,Z1028,Z1028⟩,⟨(R Z1646 u16 16),(R (R Z5792 u56 56) u120 120),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2490 49),Z6620,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u70 Z381 70),Z3637,(R Z7734 u92 92),(R u70 Z381 70)⟩,⟨(R u87 Z1192 87),(R (R Z5017 u56 56) u120 120),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1887,Z6116,Z1887,Z1887⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6840 u92 92),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z589,Z3861,Z589,Z589⟩,⟨Z1365,Z5355,Z1365,Z1365⟩,⟨Z2076,Z6300,Z2076,Z2076⟩,⟨Z2893,Z7218,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3237,(R Z7385 u16 16),(R u65 Z65 65)⟩,⟨(R u90 Z923 90),Z4620,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R (R Z5698 u56 56) u120 120),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u109 Z2313 109),(R Z6496 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3500,(R Z7568 u92 92),(R u65 Z239 65)⟩,⟨(R u87 Z1071 87),Z4866,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1746,(R (R Z5843 u56 56) u120 120),Z1746,Z1746⟩,⟨(R u113 Z2515 113),Z6692,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z399,Z3684,Z7778,Z399⟩,⟨(R (R Z1224 u23 23) u56 56),Z5056,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z1960,Z6154,Z1960,Z1960⟩,⟨(R u113 Z2708 113),Z6871,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4032,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1411 u92 92),Z5377,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6340,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z2975 124),(R (R Z7297 u16 16) u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3319,Z7417,(R u65 Z125 65)⟩,⟨(R u87 Z979 87),Z4704,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R Z1594 u23 23),(R (R Z5734 u56 56) u120 120),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2331 45),(R Z6542 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z302,Z3551,Z7601,Z302⟩,⟨(R u70 Z1124 70),Z4903,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1807,Z5962,Z1807,Z1807⟩,⟨(R u49 Z2532 49),(R Z6770 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3761,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1275 u26 26),Z5248,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u70 Z1989 70),Z6204,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2758 u56 56),Z7078,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z4206,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1474,(R (R Z5404 u56 56) u120 120),Z1474,Z1474⟩,⟨Z2204,Z6384,Z2204,Z2204⟩,⟨(R u107 Z3037 107),(R Z7315 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3141 109),(R Z7340 u16 16),(R u1 Z12 1)⟩,⟨Z809,Z4368,Z809,Z809⟩,⟨Z1516,Z5476,Z1516,Z1516⟩,⟨(R u107 Z2236 107),Z6432,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z172,Z3394,Z7457,Z172⟩,⟨Z1005,Z4783,Z1005,Z1005⟩,⟨Z1621,Z5769,Z1621,Z1621⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6586,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u87 Z346 87),Z3604,Z7658,(R u87 Z346 87)⟩,⟨(R u87 Z1180 87),Z4993,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1874,Z6006,Z1874,Z1874⟩,⟨(R u113 Z2604 113),Z6806,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3821,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1351 90),Z5305,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2049,(R Z6260 u16 16),Z2049,Z2049⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7177 u16 16),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3201,(R Z7362 u16 16),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4568,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u90 Z1550 90),(R (R Z5659 u56 56) u120 120),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u107 Z2272 107),Z6466,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z193,Z3462,(R Z7522 u92 92),Z193⟩,⟨(R Z1037 u92 92),(R (R Z4845 u56 56) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5807 u56 56) u120 120),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2496 49),Z6638,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z385,Z3651,(R Z7738 u92 92),Z385⟩,⟨(R u87 Z1196 87),Z5024,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u45 Z1892 45),Z6124,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2664,Z6848,Z2664,Z2664⟩⟩,⟨⟨Z609,Z3875,Z609,Z609⟩,⟨Z1385,Z5362,Z1385,Z1385⟩,⟨Z2082,(R Z6312 u92 92),Z2082,Z2082⟩,⟨(R u113 Z2928 113),Z7234,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3258 u128 128),(R Z7393 u16 16),(R u65 Z69 65)⟩,⟨Z932,Z4644,Z932,Z932⟩,⟨Z1572,(R (R Z5704 u56 56) u120 120),Z1572,Z1572⟩,⟨(R u109 Z2317 109),Z6508,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3506,Z7574,(R u78 (R u70 Z282 70) 78)⟩,⟨Z1093,(R (R Z4872 u56 56) u120 120),Z1093,Z1093⟩,⟨Z1768,(R (R Z5853 u56 56) u120 120),Z1768,Z1768⟩,⟨(R u113 Z2520 113),Z6735,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3708,Z7784,(R u1 Z411 1)⟩,⟨(R u87 Z1228 87),Z5198,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R Z1967 u6 6),(R Z6170 u16 16),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2718 113),Z7044,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u109 Z663 109),Z4046,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1421,Z5384,Z1421,Z1421⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6356,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z2984 124),(R Z7301 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3323,Z7425,(R u65 Z130 65)⟩,⟨Z989,(R (R Z4717 u56 56) u120 120),Z989,Z989⟩,⟨Z1601,Z5742,Z1601,Z1601⟩,⟨(R u45 Z2337 45),(R Z6550 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z309,Z3559,Z7608,Z309⟩,⟨(R u70 Z1129 70),Z4928,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u107 Z1827 107),Z5970,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),(R Z6777 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3765,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1280,Z5258,Z1280,Z1280⟩,⟨Z2006,Z6216,Z2006,Z2006⟩,⟨Z2769,Z7109,Z2769,Z2769⟩⟩,⟨⟨(R Z747 u16 16),Z4216,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1489,Z5410,Z1489,Z1489⟩,⟨(R u43 Z2212 43),Z6394,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z3080 124),(R (R Z7322 u16 16) u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3150 109),(R Z7346 u16 16),(R u65 Z19 65)⟩,⟨(R u78 Z815 78),(R (R Z4500 u56 56) u120 120),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1523,(R (R Z5490 u56 56) u120 120),Z1523,Z1523⟩,⟨(R u107 Z2240 107),Z6440,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z176,Z3412,Z7468,Z176⟩,⟨Z1009,Z4791,Z1009,Z1009⟩,⟨(R u64 Z1629 64),Z5774,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2435,Z6592,Z2435,Z2435⟩⟩,⟨⟨Z360,Z3613,Z7676,Z360⟩,⟨(R u87 Z1184 87),Z5002,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1879,Z6014,Z1879,Z1879⟩,⟨(R u113 Z2616 113),Z6820,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3837,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R u90 Z1355 90) u92 92),Z5312,(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨Z2054,(R Z6272 u16 16),Z2054,Z2054⟩,⟨Z2827,(R Z7182 u16 16),Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3208 u128 128),(R Z7366 u16 16),(R u1 Z38 1)⟩,⟨Z883,(R (R Z4576 u56 56) u120 120),Z883,Z883⟩,⟨Z1554,Z5670,Z1554,Z1554⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6474,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3467,Z7532,(R u1 Z213 1)⟩,⟨(R Z1041 u92 92),(R (R Z4855 u56 56) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5819 u56 56) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),Z6662,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u70 Z391 70),Z3670,(R Z7756 u92 92),(R u70 Z391 70)⟩,⟨(R u87 Z1200 87),Z5034,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u109 Z1924 109),Z6134,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2674 124),Z6852,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z615 u92 92),Z3885,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1400,Z5366,Z1400,Z1400⟩,⟨Z2093,Z6320,Z2093,Z2093⟩,⟨Z2942,Z7259,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3263,(R Z7401 u92 92),(R u1 Z89 1)⟩,⟨(R Z959 u23 23),Z4666,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1578,Z5712,Z1578,Z1578⟩,⟨(R u109 Z2322 109),Z6518,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3522,(R Z7588 u92 92),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1099,(R (R Z4885 u56 56) u120 120),Z1099,Z1099⟩,⟨Z1774,Z5862,Z1774,Z1774⟩,⟨(R u49 Z2524 49),Z6755,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3724,Z7789,(R u65 Z446 65)⟩,⟨(R u87 Z1233 87),Z5203,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u70 Z1976 70),Z6182,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2726 113),(R Z7056 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4104,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R Z1437 u26 26) u60 60),Z5389,(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨Z2176,Z6366,Z2176,Z2176⟩,⟨(R u124 (R u90 Z2988 90) 124),(R Z7305 u16 16),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩⟩,⟨⟨⟨Z154,Z3327,Z7430,Z154⟩,⟨Z993,Z4732,Z993,Z993⟩,⟨Z1605,(R (R Z5748 u56 56) u120 120),Z1605,Z1605⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6560 u92 92),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R Z324 u23 23),Z3575,Z7628,(R Z324 u23 23)⟩,⟨(R u70 Z1135 70),Z4941,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1849,Z5978,Z1849,Z1849⟩,⟨(R u113 Z2556 113),(R Z6783 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3794,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1286 90),Z5268,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2020,(R Z6233 u16 16),Z2020,Z2020⟩,⟨Z2779,Z7137,Z2779,Z2779⟩⟩,⟨⟨Z752,Z4246,Z752,Z752⟩,⟨Z1494,Z5417,Z1494,Z1494⟩,⟨(R u43 Z2223 43),Z6406,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),(R Z7327 u16 16),(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3160 64),(R Z7351 u16 16),(R u65 Z23 65)⟩,⟨(R u78 Z819 78),Z4516,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R Z1541 u26 26),Z5497,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u43 Z2244 43),Z6452,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z184,Z3418,Z7479,Z184⟩,⟨Z1021,(R (R Z4795 u56 56) u120 120),Z1021,Z1021⟩,⟨Z1636,(R (R Z5779 u56 56) u120 120),Z1636,Z1636⟩,⟨Z2483,Z6608,Z2483,Z2483⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z3620,Z7700,(R (R Z377 u6 6) u16 16)⟩,⟨(R u87 Z1188 87),Z5011,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1883,Z6024,Z1883,Z1883⟩,⟨(R (R Z2649 u56 56) u60 60),Z6825,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z565,Z3847,Z565,Z565⟩,⟨(R (R u90 Z1359 90) u92 92),Z5321,(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨Z2062,(R Z6286 u16 16),Z2062,Z2062⟩,⟨(R u87 Z2831 87),Z7193,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 Z3213 64),(R Z7375 u16 16),(R u1 Z45 1)⟩,⟨(R Z907 u26 26),Z4604,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u90 Z1558 90),(R (R Z5683 u56 56) u120 120),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u45 Z2301 45),Z6484,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3493,Z7536,(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1065 u23 23),Z4860,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5834 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),Z6676,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u70 Z395 70),Z3675,Z7772,(R u70 Z395 70)⟩,⟨Z1215,(R (R Z5047 u56 56) u120 120),Z1215,Z1215⟩,⟨Z1943,Z6144,Z1943,Z1943⟩,⟨(R u49 Z2688 49),Z6857,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u45 Z634 45),Z4004,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1407 u92 92),Z5372,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2099 u120 120),Z6332,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z7293 u16 16),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 Z3280 64),Z7411,(R u65 Z115 65)⟩,⟨(R u87 Z968 87),(R (R Z4680 u56 56) u120 120),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1585,(R (R Z5721 u56 56) u120 120),Z1585,Z1585⟩,⟨(R u109 Z2326 109),(R Z6535 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3546,Z7597,(R u78 (R u70 Z291 70) 78)⟩,⟨Z1106,Z4896,Z1106,Z1106⟩,⟨Z1781,(R (R Z5871 u56 56) u120 120),Z1781,Z1781⟩,⟨(R u49 Z2528 49),(R Z6766 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z474,Z3756,Z7818,Z474⟩,⟨Z1244,Z5217,Z1244,Z1244⟩,⟨(R u70 Z1984 70),Z6190,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2754,(R Z7064 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),(R (R Z4108 u56 56) u120 120),(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1468,Z5398,Z1468,Z1468⟩,⟨Z2198,Z6376,Z2198,Z2198⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7310 u16 16) u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨Z160,Z3352,(R Z7445 u92 92),Z160⟩,⟨Z997,Z4746,Z997,Z997⟩,⟨(R u87 Z1609 87),Z5756,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2363 109),Z6572,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u87 Z332 87),Z3583,(R Z7647 u92 92),(R u87 Z332 87)⟩,⟨(R u70 Z1140 70),(R (R Z4948 u56 56) u120 120),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1856,Z5986,Z1856,Z1856⟩,⟨(R u49 Z2576 49),Z6788,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z512,Z3800,Z512,Z512⟩,⟨Z1306,Z5272,Z1306,Z1306⟩,⟨Z2032,(R Z6240 u16 16),Z2032,Z2032⟩,⟨(R Z2783 u120 120),Z7141,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z773,Z4276,Z773,Z773⟩,⟨Z1503,(R (R Z5450 u56 56) u120 120),Z1503,Z1503⟩,⟨(R u107 Z2227 107),Z6416,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3105,(R Z7332 u16 16),Z3105,Z3105⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40817 ok40817)
