import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s27179 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 57349) (lf 57349)) (node (lf 8633913990596238000266) (lf 864793392700719162) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162629) (lf 8855337980866691924032) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 1062942977796046890) (lf 16040943787) (lf 16040943787))) (node (node (lf 7379454313395251101828) (lf 139648916652158) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 132503030833297) (lf 900803493190025240) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085524113) (lf 1044957720103157796) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419363561) (lf 1153052360450097232) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 115460667523219) (lf 136352529055790) (lf 115460667523219) (lf 115460667523219)) (node (lf 991273) (lf 8264979101420431556638) (lf 991273) (lf 991273)) (node (lf 15101272217) (lf 7674611221371986198536) (lf 15101272217) (lf 15101272217)) (lf 8523833459)) (node (node (lf 1026913085091496068) (lf 918817896531591192) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 140750441922736) (lf 8265060173910305767468) (lf 140750441922736) (lf 140750441922736)) (node (lf 15638241477) (lf 6567788577942053109796) (lf 15638241477) (lf 15638241477)) (lf 3211529))) (node (node (node (lf 1597587) (lf 3244397) (lf 1597587) (lf 1597587)) (node (lf 11611234469) (lf 927851484065415240) (lf 11611234469) (lf 11611234469)) (node (lf 61028331806735) (lf 7600977402648716738632) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823949) (lf 8781451916583824146480) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13758734475) (lf 1008895936929988632) (lf 13758734475) (lf 13758734475)) (node (lf 1089973376418857106) (lf 8265006119719660945432) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762089264516544363790356) (lf 140752455024682) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9445818464107210014928)) (node (node (lf 12282224791) (lf 1116994973108994106) (lf 12282224791) (lf 12282224791)) (node (lf 104466155454634) (lf 8265069173412979130398) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510321749) (lf 8707800026287440527368) (lf 6510321749) (lf 6510321749)) (lf 140754267570412)) (node (node (lf 26940786663461) (lf 954849992085504030) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670172896167502018) (lf 900825483422728238) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 8707655926492527198244) (lf 15638257863) (lf 15638257863)) (lf 3309861))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 61027123601455) (lf 1144027564714475598) (lf 61027123601455) (lf 61027123601455)) (node (lf 131405532684431) (lf 9371954912317672259668) (lf 131405532684431) (lf 131405532684431)) (node (lf 110620845065368920025317422) (lf 9003074054247129382960) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9961448981879698046982) (lf 927848736225869854) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 958501) (lf 8855364980474223640600) (lf 958501) (lf 958501)) (node (lf 1777875) (lf 129756532932668) (lf 1777875) (lf 1777875)) (lf 136905641205973)) (node (node (lf 10671546511) (lf 1080973874818842696) (lf 10671546511) (lf 10671546511)) (node (lf 35738356146207) (lf 9150359772062875484200) (lf 35738356146207) (lf 35738356146207)) (node (lf 15101272273) (lf 140747018305550) (lf 15101272273) (lf 15101272273)) (lf 140204578889919)) (node (node (lf 3288670217) (lf 1144006673993547816) (lf 3288670217) (lf 3288670217)) (node (lf 57729796874309) (lf 1144037459110920238) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751456828358694338600) (lf 8707800041680603316260) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3326257))) (node (node (node (lf 9740205152082650513412) (lf 13087408174) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35737416622121) (lf 7084306412609045069848) (lf 35737416622121) (lf 35737416622121)) (node (lf 62128917192777) (lf 116010288283668) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946257) (lf 1044949469739221052) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9731956873) (lf 1008913530189774888) (lf 9731956873) (lf 9731956873)) (node (lf 1107989974220161174) (lf 8264916051025648255006) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288981) (lf 140753327775852) (lf 6510288981) (lf 6510288981)) (lf 17114783975)) (node (node (lf 15101075609) (lf 1117009268907638868) (lf 15101075609) (lf 15101075609)) (node (lf 105015911309471) (lf 8855392010868080934952) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990891) (lf 1062946276330831892) (lf 1990891) (lf 1990891)) (lf 17249018081)) (node (node (lf 1044928033423917192) (lf 109960827043886) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262142083443769540) (lf 7822320309438543102010) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789159081) (lf 140748628918310) (lf 132506789159081) (lf 132506789159081)) (lf 3457353)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 33538393350187) (lf 1080966174814896186) (lf 33538393350187) (lf 33538393350187)) (node (lf 12249124504285802504266) (lf 8265060184905422045248) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1941613) (lf 8707718980185845383210) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 774708756306296856) (lf 1138699) (lf 1138699)) (node (lf 132504104607889) (lf 7084369463003828371480) (lf 132504104607889) (lf 132504104607889)) (node (lf 8855378520966094717072) (lf 140752454975524) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 141303419363505)) (node (node (lf 1237015) (lf 927848737836482614) (lf 1237015) (lf 1237015)) (node (lf 8120705049) (lf 8265006123018195828766) (lf 8120705049) (lf 8120705049)) (node (lf 761931) (lf 7231916385199915925512) (lf 761931) (lf 761931)) (lf 2056435)) (node (node (lf 88859811120685952419553314) (lf 1080947483117223960) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630403) (lf 8265096202707324796972) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 6567806592340562624548) (lf 15906676901) (lf 15906676901)) (lf 3162383))) (node (node (node (lf 4630585349) (lf 3244399) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577765) (lf 1117002668415320136) (lf 130304007577765) (lf 130304007577765)) (node (lf 100948774286038799349235726) (lf 8265069196502723313736) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906676941) (lf 1044931877553012784) (lf 15906676941) (lf 15906676941))) (node (node (lf 1679505) (lf 1116999920173121560) (lf 1679505) (lf 1679505)) (node (lf 417813) (lf 7527172385566955733016) (lf 417813) (lf 417813)) (node (lf 1098997070630109380) (lf 950367285326413872) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 9445818464106941382832)) (node (node (lf 10330573011789929414664) (lf 918841539252813888) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575931) (lf 9371954882630858309662) (lf 4362575931) (lf 4362575931)) (node (lf 778319) (lf 738668408241160206) (lf 778319) (lf 778319)) (lf 17181868268)) (node (node (lf 3288670247) (lf 1144001176435408926) (lf 3288670247) (lf 3288670247)) (node (lf 8412670172895966150788) (lf 927851479636181038) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 7674647265562168016932) (lf 16577781927) (lf 16577781927)) (lf 3227943))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810471) (lf 1144030863249358932) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125265038) (lf 1004393985495842824) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192058063) (lf 1062947375842558002) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113809185431691) (lf 1080971123556745246) (lf 113809185431691) (lf 113809185431691)) (node (lf 7852236821) (lf 8855446045267516456984) (lf 7852236821) (lf 7852236821)) (node (lf 1777815) (lf 17180549180) (lf 1777815) (lf 1777815)) (lf 8523817079)) (node (node (lf 1302673) (lf 954875284275494988) (lf 1302673) (lf 1302673)) (node (lf 34638576148511) (lf 1008898681950552104) (lf 34638576148511) (lf 34638576148511)) (node (lf 843877) (lf 801730896981164052) (lf 843877) (lf 843877)) (lf 9445881521099733975230)) (node (node (lf 97318121824421) (lf 864785696119324716) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874249) (lf 8855301946572114755638) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404873) (lf 9003074047650059616292) (lf 132506789404873) (lf 132506789404873)) (lf 3350935))) (node (node (node (lf 84122371432583) (lf 107215269789760) (lf 84122371432583) (lf 84122371432583)) (node (lf 62125695672361) (lf 6715389545532692463640) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912858316945) (lf 127557509644308) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856716849) (lf 1062977062656868412) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14026940559) (lf 864785690750451747) (lf 14026940559) (lf 14026940559)) (node (lf 532535) (lf 837756396002197534) (lf 532535) (lf 532535)) (node (lf 6510288969) (lf 936823494652624904) (lf 6510288969) (lf 6510288969)) (lf 8121131113)) (node (node (lf 352291) (lf 1144037463741677664) (lf 352291) (lf 352291)) (node (lf 864796144299327646) (lf 7379562415175108132908) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8929278100447367282850) (lf 1098976173398310932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 17248821441)) (node (node (lf 32438747504683) (lf 123154966773806) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560262142083443769480) (lf 8265060181606887161914) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8855486620552901755048) (lf 792726996932493354) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359055)))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 1597573) (lf 1597573)) (node (lf 59927477723179) (lf 918839886764146752) (lf 59927477723179) (lf 59927477723179)) (node (lf 14027432139) (lf 8855365002464456196160) (lf 14027432139) (lf 14027432139)) (node (lf 13429720636300764741676) (lf 8560226092389193351210) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1663115) (lf 864774695634100248) (lf 1663115) (lf 1663115)) (node (lf 1080969475564863632) (lf 7084387477402337886232) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 696403) (lf 140752454991910) (lf 696403) (lf 696403)) (lf 132507057856689)) (node (node (lf 3691241495) (lf 878307492936286266) (lf 3691241495) (lf 3691241495)) (node (lf 33539064487979) (lf 7822320294045380313118) (lf 33539064487979) (lf 33539064487979)) (node (lf 614427) (lf 882780298319200264) (lf 614427) (lf 614427)) (lf 17114816747)) (node (node (lf 127005875314855) (lf 774706006990356510) (lf 127005875314855) (lf 127005875314855)) (node (lf 55530505183301) (lf 900819985864507438) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 8560054952304818077732) (lf 1892455) (lf 1892455)) (lf 3408159))) (node (node (node (lf 1122437) (lf 3482023) (lf 1122437) (lf 1122437)) (node (lf 26941189349415) (lf 1008918476381487180) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858300615) (lf 9150666034429723279432) (lf 114912858300615) (lf 114912858300615)) (node (lf 1957999) (lf 140749300006960) (lf 1957999) (lf 1957999))) (node (node (lf 13758734469) (lf 107212987285534) (lf 13758734469) (lf 13758734469)) (node (lf 7852236851) (lf 8855337958876459368472) (lf 7852236851) (lf 7852236851)) (node (lf 729159) (lf 1071979318672736304) (lf 729159) (lf 729159)) (lf 9224480056519836713138)) (node (node (lf 2080595987) (lf 1008913531800387648) (lf 2080595987) (lf 2080595987)) (node (lf 1564735) (lf 6862963506918730334248) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 765690006005432334) (lf 1827023) (lf 1827023)) (lf 14093884496544365527102)) (node (node (lf 7046766631) (lf 864783497096069160) (lf 7046766631) (lf 7046766631)) (node (lf 15503794375) (lf 1144024264971190318) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642343) (lf 882795691481989156) (lf 66528037642343) (lf 66528037642343)) (lf 3195179))) (node (node (node (lf 13355835527) (lf 107213658325027) (lf 13355835527) (lf 13355835527)) (node (lf 34637770711055) (lf 1117024658647875696) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412365) (lf 116008006352910) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372026984762366017742) (lf 1153025970157371442) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 927820697673220230) (lf 878296496611885096) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4228309031) (lf 6346436652957855711262) (lf 4228309031) (lf 4228309031)) (node (lf 1827015) (lf 1071972722542493758) (lf 1827015) (lf 1827015)) (lf 8523800679)) (node (node (lf 12953313425) (lf 1144026468625399884) (lf 12953313425) (lf 12953313425)) (node (lf 69823216705567) (lf 8855274917277769089064) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925349) (lf 1062939679260966932) (lf 1925349) (lf 1925349)) (lf 17249067249)) (node (node (lf 128104984289447) (lf 954857688666898476) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455614661) (lf 9371846809433940754486) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608430249) (lf 8560081975002093977638) (lf 128108608430249) (lf 128108608430249)) (lf 3547567))) (node (node (node (lf 92919001325701) (lf 113262785069134) (lf 92919001325701) (lf 92919001325701)) (node (lf 91882494649641645491191848) (lf 7527046284777389129752) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 132506252353743) (lf 1004396186398179364) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129454063665) (lf 140753326932028) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940553) (lf 105564055535662) (lf 14026940553) (lf 14026940553)) (node (lf 4362526745) (lf 1144001175226794014) (lf 4362526745) (lf 4362526745)) (node (lf 5973286937) (lf 738665109706276872) (lf 5973286937) (lf 5973286937)) (lf 141303956185305)) (node (node (lf 1400995) (lf 711652313672171544) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 8265006130714777223212) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 129749620326420) (lf 7047258181) (lf 7047258181)) (lf 9482770504547611443392)) (node (node (lf 90068884478223274941366282) (lf 837769595913191478) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167996939) (lf 8855392020763685584954) (lf 5167996939) (lf 5167996939)) (node (lf 7449960491) (lf 9002803834970951778346) (lf 7449960491) (lf 7449960491)) (lf 3375445)))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 59927477723173) (lf 1080969473349779520) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906513101) (lf 9150593972437638709312) (lf 15906513101) (lf 15906513101)) (node (lf 132507057873069) (lf 8781713122063677227050) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1187979) (lf 900827138058944536) (lf 1187979) (lf 1187979)) (node (lf 102816619585683) (lf 7379562404179991855128) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728659) (lf 950373881993625642) (lf 1728659) (lf 1728659)) (lf 141303419314385)) (node (node (lf 12282175639) (lf 927848738104918074) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550600218) (lf 9371846796239801221150) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728715) (lf 1071931485487333384) (lf 1728715) (lf 1728715)) (lf 17249034485)) (node (node (lf 1035920284480454790) (lf 864777999537930270) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681115943859833552900) (lf 900822184887795758) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798631) (lf 792723698397610020) (lf 7986798631) (lf 7986798631)) (lf 3522847))) (node (node (node (lf 1613957) (lf 3424633) (lf 1613957) (lf 1613957)) (node (lf 34637904994343) (lf 954876380364570702) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858267791) (lf 8855446073854818779212) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826438324303) (lf 8560172052492199690288) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 25840603750411) (lf 878304192522305566) (lf 25840603750411) (lf 25840603750411)) (node (lf 499749) (lf 7822338305145354944536) (lf 499749) (lf 499749)) (node (lf 974919) (lf 122608297689148) (lf 974919) (lf 974919)) (lf 16712114419)) (node (node (lf 10551960982613777399830) (lf 918844288233209928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956091) (lf 7600833269868454576168) (lf 69823350956091) (lf 69823350956091)) (node (lf 12986944728738600517712) (lf 8781442890692871716878) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304358985919)) (node (node (lf 57727649128485) (lf 954855489643642920) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486430125394151096454) (lf 1008922871206674478) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500509225) (lf 1071946878650122276) (lf 66527500509225) (lf 66527500509225)) (lf 3457327))) (node (node (node (lf 1122313) (lf 107212988088350) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122169870) (lf 7379409281792660979736) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192783) (lf 1071979316391034894) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788341966) (lf 1044942872669356092) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 9731956873) (lf 878307491728326696) (lf 9731956873) (lf 9731956873)) (node (lf 105015642841239) (lf 7084324430306089467934) (lf 105015642841239) (lf 105015642841239)) (node (lf 1630359) (lf 140751650029648) (lf 1630359) (lf 1630359)) (lf 16712130791)) (node (node (lf 1581201) (lf 1117005970372755534) (lf 1581201) (lf 1581201)) (node (lf 69823216607263) (lf 7600959370658021179432) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925351) (lf 792726996127137812) (lf 1925351) (lf 1925351)) (lf 141304358969569)) (node (node (lf 128104447385737) (lf 1144008873016803372) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 7527136375461634375738) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899561) (lf 882796790993616934) (lf 136904835899561) (lf 136904835899561)) (lf 3293509))) (node (node (node (lf 110512261177481) (lf 131952335257712) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318390276241) (lf 8855211858086892765208) (lf 97318390276241) (lf 97318390276241)) (node (lf 114912724066449) (lf 122606552842276) (lf 114912724066449) (lf 114912724066449)) (node (lf 13577312604388730732592) (lf 8707800059272789360708) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879456905) (lf 113262784528430) (lf 11879456905) (lf 11879456905)) (node (lf 532521) (lf 8264961087021922041886) (lf 532521) (lf 532521)) (node (lf 16711885013) (lf 747672308961034248) (lf 16711885013) (lf 16711885013)) (lf 1121531563521933528)) (node (node (lf 125905692598437) (lf 819738704729260056) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575601) (lf 7600959372857044434988) (lf 12953575601) (lf 12953575601)) (node (lf 7852564549) (lf 140751447654420) (lf 7852564549) (lf 7852564549)) (lf 3293443)) (node (node (lf 129205167038635) (lf 954863186225037366) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772278987) (lf 7527172407557188288576) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 855777391849996330) (lf 15906726091) (lf 15906726091)) (lf 3424599))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 90117) (lf 90117)) (node (lf 1053944578863022218) (lf 900822189719748666) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827939109294114947140) (lf 9150485886046581620800) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846250155) (lf 1071950177185005610) (lf 16846250155) (lf 16846250155))) (node (node (lf 7379454317793297612932) (lf 139651064135806) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 106114751733905) (lf 1008889885857529880) (lf 106114751733905) (lf 106114751733905)) (node (lf 132505178546321) (lf 1062965521542905892) (lf 132505178546321) (lf 132505178546321)) (lf 132507192074449)) (node (node (lf 46730922074131) (lf 139651063988270) (lf 46730922074131) (lf 46730922074131)) (node (lf 991257) (lf 8855274911780210950174) (lf 991257) (lf 991257)) (node (lf 16711885001) (lf 8560054936911655288840) (lf 16711885001) (lf 16711885001)) (lf 8523833403)) (node (node (lf 1026915284114751620) (lf 927825095786348568) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1597507) (lf 8855355984270085161004) (lf 1597507) (lf 1597507)) (node (lf 15638241445) (lf 747687702123823140) (lf 15638241445) (lf 15638241445)) (lf 3227913))) (node (node (node (lf 7158066364012550996100) (lf 3309933) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 954873081829687368) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197556239) (lf 8265060189303468556360) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057823917) (lf 855780690384879664) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1187973) (lf 1008913529116033048) (lf 1187973) (lf 1187973)) (node (lf 8929061901273685835922) (lf 8855301930079440338968) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400632852) (lf 116010288382000) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445818464107210014896)) (node (node (lf 12282159239) (lf 1116999922454822970) (lf 12282159239) (lf 12282159239)) (node (lf 137451705688242) (lf 8265096195010743402526) (lf 137451705688242) (lf 137451705688242)) (node (lf 6510321741) (lf 8707908112678497615880) (lf 6510321741) (lf 6510321741)) (lf 17181917428)) (node (node (lf 2751782949) (lf 1008893187614048286) (lf 2751782949) (lf 2751782949)) (node (lf 7822338331541218279556) (lf 1008911876090232878) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 1153018272636338212) (lf 15638257831) (lf 15638257831)) (lf 3326245))) (node (node (node (lf 2617368583) (lf 3359103) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060943) (lf 1008922874427998292) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781650092566125297862) (lf 9150666047623862812768) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735787) (lf 1153051258790969392) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9961593105863866925062) (lf 954870333990141982) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 958485) (lf 8265096191712208519192) (lf 958485) (lf 958485)) (node (lf 1827033) (lf 129757338239036) (lf 1827033) (lf 1827033)) (lf 16443547861)) (node (node (lf 12819095695) (lf 1117002671837872200) (lf 12819095695) (lf 12819095695)) (node (lf 69823350956079) (lf 9371720700947792756776) (lf 69823350956079) (lf 69823350956079)) (node (lf 17248821465) (lf 8781505941087655018510) (lf 17248821465) (lf 17248821465)) (lf 140204578824383)) (node (node (lf 7046832169) (lf 94567664042028) (lf 7046832169) (lf 7046832169)) (node (lf 44535120437257) (lf 1144050653250650158) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487591464) (lf 1153035864822644772) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359035))) (node (node (node (lf 79791760605869319544422404) (lf 100066498052150) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 62125695688745) (lf 8264898033328603856920) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912858317001) (lf 14160461844) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946225) (lf 1062963868517138492) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 97316511015049) (lf 1144021519011135528) (lf 97316511015049) (lf 97316511015049)) (node (lf 1107986125593821334) (lf 8855211861385427648542) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973385289) (lf 140753327874156) (lf 5973385289) (lf 5973385289)) (lf 17114783927)) (node (node (lf 1008911880251703440) (lf 1144030866671910996) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 140200551866551) (lf 9371954888128416448552) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925315) (lf 1098975073886666772) (lf 1925315) (lf 1925315)) (lf 17249018049)) (node (node (lf 1044931881915957384) (lf 112159850332206) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7969930299079227113608) (lf 8265042167208377647162) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835670185) (lf 7231979452087373643814) (lf 136904835670185) (lf 136904835670185)) (lf 3375437)))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 1138821) (lf 1138821)) (node (lf 59926672416811) (lf 1116994971833925690) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249124504285802504260) (lf 8855355995265201438784) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 62129722466349) (lf 8781505956480817807402) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 2885804043) (lf 774702703288090648) (lf 2885804043) (lf 2885804043)) (node (lf 864788446778294416) (lf 8264961083723387158552) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8855446076609906966672) (lf 1004399485067329574) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 132507191877809)) (node (node (lf 2080579607) (lf 1008913531129298998) (lf 2080579607) (lf 2080579607)) (node (lf 8120508441) (lf 8855301933377975222302) (lf 8120508441) (lf 8120508441)) (node (lf 1007709) (lf 7674638242969750470664) (lf 1007709) (lf 1007709)) (lf 2056427)) (node (node (lf 88859811084653856798556166) (lf 1116976280136253464) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 9150593961442522431532) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 765702100633337892) (lf 16443547845) (lf 16443547845)) (lf 3293455))) (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (node (lf 15906250925) (lf 1144024266179592264) (lf 15906250925) (lf 15906250925)) (node (lf 100949364644900102929465358) (lf 8855365006862502707272) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676909) (lf 1062946276330930224) (lf 15906676909) (lf 15906676909))) (node (node (lf 13758734481) (lf 1144021517937393688) (lf 13758734481) (lf 13758734481)) (node (lf 958515) (lf 7600959361861928157208) (lf 958515) (lf 958515)) (node (lf 118761551708356) (lf 1044957720908464176) (lf 118761551708356) (lf 118761551708356)) (lf 9445818463007429755056)) (node (node (lf 10268893321) (lf 927848738507571264) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026797) (lf 9372026940224896368670) (lf 35738222026797) (lf 35738222026797)) (node (lf 1040479) (lf 8707601871202370748430) (lf 1040479) (lf 1040479)) (lf 2089087)) (node (node (lf 26940786663433) (lf 774711504548495400) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630279) (lf 1008916274136809518) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 9002812838871671652388) (lf 15503777959) (lf 15503777959)) (lf 3309863))) (node (node (node (lf 11208302727) (lf 3473791) (lf 11208302727) (lf 11208302727)) (node (lf 34637770743823) (lf 1080987065535823968) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092016033906830) (lf 1004399483054063624) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735759) (lf 1098976173398392882) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113809185431687) (lf 1116999920575774750) (lf 113809185431687) (lf 113809185431687)) (node (lf 7852040213) (lf 9150593950447406153752) (lf 7852040213) (lf 7852040213)) (node (lf 1728711) (lf 17181597756) (lf 1728711) (lf 1728711)) (lf 8121147447)) (node (node (lf 1581215) (lf 1008918479804039244) (lf 1581215) (lf 1581215)) (node (lf 69823216705591) (lf 1080956277062221864) (lf 69823216705591) (lf 69823216705591)) (node (lf 876647) (lf 90163980304404) (lf 876647) (lf 876647)) (lf 9445881521099197104318)) (node (node (lf 92919941079177) (lf 900814493138354220) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877828) (lf 9150449851752004452406) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789404841) (lf 1153051257985663012) (lf 132506789404841) (lf 132506789404841)) (lf 3375425))) (node (node (node (lf 92919001325703) (lf 109964250185800) (lf 92919001325703) (lf 92919001325703)) (node (lf 62126769446957) (lf 6862963498122637312024) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573321) (lf 129756532932628) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695761) (lf 140753058463804) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114910844559503) (lf 864785690951942188) (lf 114910844559503) (lf 114910844559503)) (node (lf 450601) (lf 864777994169073694) (lf 450601) (lf 450601)) (node (lf 8120967257) (lf 6125057697579801018376) (lf 8120967257) (lf 8120967257)) (lf 13872496543863466164312)) (node (node (lf 417827) (lf 1117024662070427760) (lf 417827) (lf 417827)) (node (lf 1144019871287689374) (lf 7527136367765052981292) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1876069) (lf 140749434142740) (lf 1876069) (lf 1876069)) (lf 141303956250849)) (node (node (lf 58827831894059) (lf 131951059927086) (lf 58827831894059) (lf 58827831894059)) (node (lf 8560262142083443753096) (lf 8855355991966666555450) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1925227) (lf 7010555475006696325162) (lf 1925227) (lf 1925227)) (lf 3457359)))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 1138823) (lf 1138823)) (node (lf 33538393350181) (lf 927847086018904128) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980293) (lf 8265096213702441074752) (lf 13758980293) (lf 13758980293)) (node (lf 13429734148748914294828) (lf 8707800044979138199594) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 11476787339) (lf 864780748853870616) (lf 11476787339) (lf 11476787339)) (node (lf 1080969475564830864) (lf 7379535382582227583000) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1745107) (lf 1004399485335765034) (lf 1745107) (lf 1745107)) (lf 141303419347153)) (node (node (lf 10268893331) (lf 900822190994817082) (lf 10268893331) (lf 10268893331)) (node (lf 94902964506261946789871642) (lf 8265042151815214858270) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1007643) (lf 936823494652952584) (lf 1007643) (lf 1007643)) (lf 17114816699)) (node (node (lf 127005875298439) (lf 86871082647582) (lf 127005875298439) (lf 127005875298439)) (node (lf 42336097181701) (lf 1008906378532012078) (lf 42336097181701) (lf 42336097181701)) (node (lf 7449944167) (lf 8707628904894762926116) (lf 7449944167) (lf 7449944167)) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3506545) (lf 11074084997) (lf 11074084997)) (node (lf 34637904994347) (lf 1080976070419546188) (lf 34637904994347) (lf 34637904994347)) (node (lf 131405666967755) (lf 9372026963314640552008) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574799) (lf 8707718983484380266544) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1679533) (lf 819744752982736926) (lf 1679533) (lf 1679533)) (node (lf 3422855189) (lf 9150485864056349065240) (lf 3422855189) (lf 3422855189)) (node (lf 974937) (lf 1098994319367241776) (lf 974937) (lf 974937)) (lf 2007157)) (node (node (lf 3959676955) (lf 1080971125838446656) (lf 3959676955) (lf 3959676955)) (node (lf 35738356244535) (lf 7084324435803647606824) (lf 35738356244535) (lf 35738356244535)) (node (lf 2089183) (lf 8707628892800135020558) (lf 2089183) (lf 2089183)) (lf 14093884494345342271550)) (node (node (lf 57727112241161) (lf 900812294115098664) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512007) (lf 1008918473160097838) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642341) (lf 936838887815741476) (lf 66528037642341) (lf 66528037642341)) (lf 3244331))) (node (node (node (lf 11208417415) (lf 13086605347) (lf 11208417415) (lf 11208417415)) (node (lf 61027123585063) (lf 1144046256412147824) (lf 61027123585063) (lf 61027123585063)) (node (lf 62127843434573) (lf 1004392886386851854) (lf 62127843434573) (lf 62127843434573)) (node (lf 1144046262788374758) (lf 1062953972912341052) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 927828394321764490) (lf 92369915854888) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 30239992635415) (lf 7084306415907579953182) (lf 30239992635415) (lf 30239992635415)) (node (lf 2023647) (lf 140751649882174) (lf 2023647) (lf 2023647)) (lf 8523800631)) (node (node (lf 1253521) (lf 954876383787122766) (lf 1253521) (lf 1253521)) (node (lf 34638307647519) (lf 8265006128515753967656) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990885) (lf 1098968476816801812) (lf 1990885) (lf 1990885)) (lf 17249067233)) (node (node (lf 128104447402121) (lf 1008900884195442732) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035271) (lf 9150593966940080570422) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803301) (lf 8781442903887011250214) (lf 136905372803301) (lf 136905372803301)) (lf 3178821))) (node (node (node (lf 110511187370117) (lf 116559172468820) (lf 110511187370117) (lf 110511187370117)) (node (lf 11216124826914795126824) (lf 7600833261072361553944) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 123709085573265) (lf 950356289404665892) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510992464) (lf 140753461166140) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1450129) (lf 107215269134382) (lf 1450129) (lf 1450129)) (node (lf 8120705079) (lf 6863008537417445982238) (lf 8120705079) (lf 8120705079)) (node (lf 8120901657) (lf 8560027915313891016712) (lf 8120901657) (lf 8120901657)) (lf 9445854497302812360920)) (node (node (lf 1466531) (lf 756688309945958424) (lf 1466531) (lf 1466531)) (node (lf 4362592305) (lf 8855301941074556616748) (lf 4362592305) (lf 4362592305)) (node (lf 7047258149) (lf 130849266171924) (lf 7047258149) (lf 7047258149)) (lf 3187075)) (node (node (lf 90068884532266470469812234) (lf 864791193677463606) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893214411) (lf 9150593969139103825978) (lf 13893214411) (lf 13893214411)) (node (lf 7181262891) (lf 1153018273038991402) (lf 7181262891) (lf 7181262891)) (lf 3391829)))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 1116998270368809024) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906480325) (lf 9371954901322555981888) (lf 15906480325) (lf 15906480325)) (node (lf 15906726093) (lf 9003074050948594499626) (lf 15906726093) (lf 15906726093))) (node (node (lf 11611021451) (lf 918841536568459288) (lf 11611021451) (lf 11611021451)) (node (lf 133603213631667) (lf 7527136356769936703512) (lf 133603213631667) (lf 133603213631667)) (node (lf 1744981) (lf 1004417077522071594) (lf 1744981) (lf 1744981)) (lf 141303419314353)) (node (node (lf 10671546515) (lf 1008913531397734458) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276715) (lf 8265060166213724373022) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056403) (lf 140746615652360) (lf 2056403) (lf 2056403)) (lf 17249034477)) (node (node (lf 8486322021408760414342) (lf 900806796556959774) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747322053) (lf 1008908577555300398) (lf 117111747322053) (lf 117111747322053)) (node (lf 6912794663) (lf 7010555471708161441828) (lf 6912794663) (lf 6912794663)) (lf 3178789))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 26941189316623) (lf 1008919575893114958) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967695) (lf 9371954907919625748556) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438291535) (lf 8560226095687728234544) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 43432789794827) (lf 878307491057238046) (lf 43432789794827) (lf 43432789794827)) (node (lf 499733) (lf 8265060162915189489688) (lf 499733) (lf 499733)) (node (lf 581655) (lf 116011630624828) (lf 581655) (lf 581655)) (lf 16443662549)) (node (node (lf 10551960982613777399822) (lf 927851487487967304) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356211759) (lf 7822194198753371848744) (lf 35738356211759) (lf 35738356211759)) (node (lf 1585320401457348696) (lf 8781451897892126474254) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304358953199)) (node (node (lf 2751766537) (lf 1008898685172187176) (lf 2751766537) (lf 2751766537)) (node (lf 1646665) (lf 1080980466318344238) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487820872) (lf 1098968476816998436) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3178801))) (node (node (node (lf 40133852209157) (lf 94568939913260) (lf 40133852209157) (lf 40133852209157)) (node (lf 1450033) (lf 8264852997332330070040) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 140752454795278) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144045712696983758) (lf 1062957271447273532) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1187983) (lf 900827139132686376) (lf 1187983) (lf 1187983)) (node (lf 135802505322675) (lf 7379472335485979164702) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023575) (lf 140752455336016) (lf 2023575) (lf 2023575)) (lf 16712130743)) (node (node (lf 1843345) (lf 1144027568137027662) (lf 1843345) (lf 1843345)) (node (lf 106115691405495) (lf 8855355982071061905448) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990887) (lf 93462515236884) (lf 1990887) (lf 1990887)) (lf 141304358969537)) (node (node (lf 128104984289417) (lf 100065222246446) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595131529) (lf 8265006138411358617658) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 936839987327369254) (lf 128108474212521) (lf 128108474212521)) (lf 3342661))) (node (node (node (lf 110512261243017) (lf 131954482741360) (lf 110512261243017) (lf 110512261243017)) (node (lf 132503030833321) (lf 9150359763266782461976) (lf 132503030833321) (lf 132503030833321)) (node (lf 132506252353741) (lf 1004407181514620964) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107241) (lf 1153035866970128452) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14026940553) (lf 116561319460910) (lf 14026940553) (lf 14026940553)) (node (lf 532505) (lf 9371765731446508404766) (lf 532505) (lf 532505)) (node (lf 14564368537) (lf 8560036922513145774088) (lf 14564368537) (lf 14564368537)) (lf 1153058410315186392)) (node (node (lf 774711505958748292) (lf 837753103238774808) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 141300197744817) (lf 8265042159511796252716) (lf 141300197744817) (lf 141300197744817)) (node (lf 6778560549) (lf 1099008059235991572) (lf 6778560549) (lf 6778560549)) (lf 3350935)) (node (node (lf 837764100167843978) (lf 1008906381753581622) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893197963) (lf 7600959383852160712768) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 882798990016872490) (lf 15906726059) (lf 15906726059)) (lf 3490135))))) (node (node (node (node (node (lf 90119) (lf 3473761) (lf 90119) (lf 90119)) (node (lf 1417261) (lf 954865385248292922) (lf 1417261) (lf 1417261)) (node (lf 12249052440094493458500) (lf 9371846814931498893376) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15772246187) (lf 1098971775351881770) (lf 15772246187) (lf 15772246187))) (node (node (lf 7379454317793767399558) (lf 878288798956634136) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 132504104607913) (lf 1080947480969199640) (lf 132504104607913) (lf 132504104607913)) (node (lf 8855446076609906966728) (lf 1062972118612672548) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132507192074417)) (node (node (lf 5704458261) (lf 878307492667850806) (lf 5704458261) (lf 5704458261)) (node (lf 4362412057) (lf 9371783745845017919518) (lf 4362412057) (lf 4362412057)) (node (lf 14564270233) (lf 8707628889501600137224) (lf 14564270233) (lf 14564270233)) (lf 8255332411)) (node (node (lf 30239724216359) (lf 954846693550620696) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 8265069181109560524844) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 8560036937906308562980) (lf 16443613413) (lf 16443613413)) (lf 3293449))) (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (node (lf 15906218155) (lf 1008916277358231624) (lf 15906218155) (lf 15906218155)) (node (lf 61028197523471) (lf 8855355999663247949896) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175177933) (lf 882802288551755824) (lf 16175177933) (lf 16175177933))) (node (node (lf 11611021445) (lf 1080953530968047640) (lf 11611021445) (lf 11611021445)) (node (lf 499763) (lf 9150449835259330035736) (lf 499763) (lf 499763)) (node (lf 102762974708232082422267924) (lf 122607358148656) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8892402629997261095088)) (node (node (lf 1253401) (lf 900825489529700416) (lf 1253401) (lf 1253401)) (node (lf 137451705688234) (lf 8855446048566051340318) (lf 137451705688234) (lf 137451705688234)) (node (lf 6241820749) (lf 78069352267790) (lf 6241820749) (lf 6241820749)) (lf 17181917420)) (node (node (lf 22542605918217) (lf 1080950781652107294) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412634141899923931268) (lf 1144019866924613678) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 801730897652367396) (lf 16040911047) (lf 16040911047)) (lf 3162407))) (node (node (node (lf 2617434119) (lf 3383707) (lf 2617434119) (lf 2617434119)) (node (lf 34637770743847) (lf 1080980468466057300) (lf 34637770743847) (lf 34637770743847)) (node (lf 8191291231262545068174) (lf 9372063005305799114848) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192090831) (lf 882803388063383602) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9961593105864873598986) (lf 1008895937332641822) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4093943829) (lf 8855392002071987912728) (lf 4093943829) (lf 4093943829)) (node (lf 1777863) (lf 130856849883196) (lf 1777863) (lf 1777863)) (lf 1117027414004498644)) (node (node (lf 999903581552427150) (lf 1144024269602144328) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823350956063) (lf 918826688060964904) (lf 69823350956063) (lf 69823350956063)) (node (lf 17248821457) (lf 765702099425329172) (lf 17248821457) (lf 17248821457)) (lf 140204310388927)) (node (node (lf 57727649128457) (lf 819749699845537836) (lf 57727649128457) (lf 57727649128457)) (node (lf 57730333745221) (lf 7084387493895012302902) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751488355205353373736) (lf 8707908128071660404772) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3391803))) (node (node (node (lf 9740205152083657170950) (lf 107214867136570) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 62126769446959) (lf 8855193843688383250456) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085573325) (lf 14965768212) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913489) (lf 1071971067906097212) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114908697059465) (lf 819749701120606252) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107989974220062870) (lf 9150359766565317345310) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901717) (lf 140753462091886) (lf 8120901717) (lf 8120901717)) (lf 16577781943)) (node (node (lf 303139) (lf 1080987068958376032) (lf 303139) (lf 303139)) (node (lf 140200551866527) (lf 9372026945722454507560) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925283) (lf 97860561813524) (lf 1925283) (lf 1925283)) (lf 17248952545)) (node (node (lf 1044931881915941000) (lf 113259361976366) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8560226109437932765320) (lf 8855337977568157040698) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052579048063176) (lf 8560145025396877279270) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391821)))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1204357) (lf 1204357)) (node (lf 33538124898341) (lf 1144016569598197818) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912724082885) (lf 9371864829330008408128) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429734148749317144620) (lf 7674728333653995716650) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1171595) (lf 878296495538143256) (lf 1171595) (lf 1171595)) (node (lf 1080969475564863656) (lf 8855256894083166552088) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8855446076609906933904) (lf 116009617293350) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 141303419347177)) (node (node (lf 2080563219) (lf 1116999922186387510) (lf 2080563219) (lf 2080563219)) (node (lf 1531963) (lf 9371810767442782191646) (lf 1531963) (lf 1531963)) (node (lf 761883) (lf 8560081958509419560968) (lf 761883) (lf 761883)) (lf 2056379)) (node (node (lf 88859811120682653817520134) (lf 1143997877900525592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 837769590141796398) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 7010528450110397169700) (lf 16443547813) (lf 16443547813)) (lf 3424537))) (node (node (node (lf 4630683653) (lf 3375473) (lf 4630683653) (lf 4630683653)) (node (lf 15906218149) (lf 927853683088670796) (lf 15906218149) (lf 15906218149)) (node (lf 100949364644900102929432590) (lf 8855446071655795523656) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906480301) (lf 1071953475719888944) (lf 15906480301) (lf 15906480301))) (node (node (lf 1417349) (lf 878294296917508126) (lf 1417349) (lf 1417349)) (node (lf 4094058533) (lf 7822320290746845429784) (lf 4094058533) (lf 4094058533)) (node (lf 134154915848402) (lf 1062965522348212272) (lf 134154915848402) (lf 134154915848402)) (lf 16577896691)) (node (node (lf 14563877001) (lf 954870336271843392) (lf 14563877001) (lf 14563877001)) (node (lf 4094124077) (lf 774711497971826728) (lf 4094124077) (lf 4094124077)) (node (lf 778271) (lf 747675607495917582) (lf 778271) (lf 778271)) (lf 14093884496544902529118)) (node (node (lf 57727649128487) (lf 92368640786472) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302198343) (lf 1080973869248479278) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 1153019372147982372) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326247))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (node (lf 61027123585067) (lf 1117015862554853472) (lf 61027123585067) (lf 61027123585067)) (node (lf 1712209) (lf 116007604027400) (lf 1712209) (lf 1712209)) (node (lf 140203773485263) (lf 140749434224690) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113810124972175) (lf 1144021518340046878) (lf 113810124972175) (lf 113810124972175)) (node (lf 1499191) (lf 9150666008041444212760) (lf 1499191) (lf 1499191)) (node (lf 2023635) (lf 17180647484) (lf 2023635) (lf 2023635)) (lf 8523800691)) (node (node (lf 1843359) (lf 1080976073842098252) (lf 1843359) (lf 1843359)) (node (lf 34638576082975) (lf 1144006672784932904) (lf 34638576082975) (lf 34638576082975)) (node (lf 106994141370981130044981282) (lf 855774093314916372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9408965512754617893054)) (node (node (lf 128104447402149) (lf 918828891647868972) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135164195684672269221896) (lf 9371810780636921724982) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835915977) (lf 765703200144965670) (lf 136904835915977) (lf 136904835915977)) (lf 3506497))) (node (node (node (lf 110512261111943) (lf 112161125957708) (lf 110512261111943) (lf 110512261111943)) (node (lf 62126769446953) (lf 7084324427007554584600) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178595529) (lf 1004393987374891044) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695729) (lf 1071986461069115452) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1187977) (lf 102265520603182) (lf 1187977) (lf 1187977)) (node (lf 450585) (lf 900806791724908574) (lf 450585) (lf 450585)) (node (lf 6510288921) (lf 6272631650169745866760) (lf 6510288921) (lf 6510288921)) (lf 141303956300021)) (node (node (lf 1351843) (lf 1144046259834699888) (lf 1351843) (lf 1351843)) (node (lf 1144019871287656606) (lf 7600923344060025405484) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7315726437) (lf 104457765879828) (lf 7315726437) (lf 7315726437)) (lf 141303956250817)) (node (node (lf 90067113590792198824411146) (lf 136349106503726) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 8265069188806141919290) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 8707655929791062081578) (lf 7449976939) (lf 7449976939)) (lf 3490127)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 59926672416805) (lf 954868683783176256) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906480331) (lf 8855392024062220468288) (lf 15906480331) (lf 15906480331)) (node (lf 16175177963) (lf 1153035865225297962) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624270987) (lf 864774695835664408) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 8264979098121896673304) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 116009885728810) (lf 1728707) (lf 1728707)) (lf 141303419347121)) (node (node (lf 10671562903) (lf 900827140340645946) (lf 10671562903) (lf 10671562903)) (node (lf 94905178124558541550665770) (lf 8855337962174994251806) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827019) (lf 1044909887320457224) (lf 1827019) (lf 1827019)) (lf 16846315707)) (node (node (lf 819747502366670982) (lf 819742003264143390) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 97926681079912863791333380) (lf 1144014369366392878) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 8781415881189735350308) (lf 7047274535) (lf 7047274535)) (lf 3473695))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 26941189349391) (lf 1117004867438575692) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858300559) (lf 8265069198701746569292) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574767) (lf 8781505959779352690736) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918828891648376964) (lf 878301993499017246) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 7852154917) (lf 9371846792941266337816) (lf 7852154917) (lf 7852154917)) (node (lf 729111) (lf 140751649767472) (lf 729111) (lf 729111)) (lf 7852679253)) (node (node (lf 1302559) (lf 1116999922857476160) (lf 1302559) (lf 1302559)) (node (lf 35738356244527) (lf 7379472340983537303592) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826975) (lf 8781415869095107444750) (lf 1826975) (lf 1826975)) (lf 115457101795695841518534718)) (node (node (lf 3288670245) (lf 918826692624613416) (lf 3288670245) (lf 3288670245)) (node (lf 15503843527) (lf 1080976068271767598) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642313) (lf 1044925280483246116) (lf 66528037642313) (lf 66528037642313)) (lf 3326251))) (node (node (node (lf 13356032135) (lf 89620399390744) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 1144050654458658936) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412361) (lf 122605076447246) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080995317913796814) (lf 140750239547452) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 927828394321764486) (lf 819747502097350696) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 34638307581975) (lf 7379454321087469649950) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826967) (lf 1062965523690389572) (lf 1826967) (lf 1826967)) (lf 16712130803)) (node (node (lf 1581209) (lf 1008919579315667022) (lf 1581209) (lf 1581209)) (node (lf 69823216672815) (lf 8855301938875533361192) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876163) (lf 140748494503956) (lf 1876163) (lf 1876163)) (lf 17249067201)) (node (node (lf 97318121808009) (lf 1080958478233501740) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147913) (lf 9371954895824997842998) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388489) (lf 1153018272770555942) (lf 132506789388489) (lf 132506789388489)) (lf 3195205))) (node (node (node (lf 92919001391241) (lf 116561319952468) (lf 92919001391241) (lf 92919001391241)) (node (lf 11216124835161333678120) (lf 7822194189957278826520) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 132505178595473) (lf 1004399484933111844) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510795824) (lf 140753863868476) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1712273) (lf 109964249595950) (lf 1712273) (lf 1712273)) (node (lf 3691323417) (lf 7084369466302363254814) (lf 3691323417) (lf 3691323417)) (node (lf 15101272277) (lf 8707601867903835865096) (lf 15101272277) (lf 15101272277)) (lf 1153058410315284712)) (node (node (lf 3020234789) (lf 774702708455473176) (lf 3020234789) (lf 3020234789)) (node (lf 4362575921) (lf 9150449846254446313516) (lf 4362575921) (lf 4362575921)) (node (lf 7315693637) (lf 134148203708436) (lf 7315693637) (lf 7315693637)) (lf 3195139)) (node (node (lf 90068884532267569981440010) (lf 900819990696493110) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15772262603) (lf 9371954898024021098554) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 801734196187250730) (lf 16040960235) (lf 16040960235)) (lf 3473749)))) (node (node (node (node (lf 1335435) (lf 3178861) (lf 1335435) (lf 1335435)) (node (lf 11879686315) (lf 1144019868133081152) (lf 11879686315) (lf 11879686315)) (node (lf 1062963875027697860) (lf 9150666030031676768320) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906726061) (lf 1153051258388316202) (lf 15906726061) (lf 15906726061))) (node (node (lf 1417355) (lf 927848735823216664) (lf 1417355) (lf 1417355)) (node (lf 1089973376620322978) (lf 7600923333064909127704) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135043605) (lf 1062965521945559082) (lf 64327135043605) (lf 64327135043605)) (lf 132506789224625)) (node (node (lf 12282159251) (lf 1080966176089964602) (lf 12282159251) (lf 12282159251)) (node (lf 138001528610995) (lf 8855355976573503766558) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056395) (lf 7231979435594699227144) (lf 2056395) (lf 2056395)) (lf 16846332141)) (node (node (lf 1035927981061849222) (lf 918821195066474526) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377215173) (lf 1080966172666970158) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 7674638258362913259556) (lf 16040927463) (lf 16040927463)) (lf 3195173))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 61026184060967) (lf 1080977169931173966) (lf 61026184060967) (lf 61026184060967)) (node (lf 113813078204559) (lf 8855446074954330406990) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826438094895) (lf 8707800048277673082928) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43432789794823) (lf 900827138461597726) (lf 43432789794823) (lf 43432789794823)) (node (lf 958525) (lf 8855355973274968883224) (lf 958525) (lf 958525)) (node (lf 974871) (lf 116012436029500) (lf 974871) (lf 974871)) (lf 16712114405)) (node (node (lf 10551960982613777367054) (lf 954873085252239432) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356211743) (lf 8264916056523206393896) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457348688) (lf 1062927584633257998) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304358953151)) (node (node (lf 7046766629) (lf 1080956279210246184) (lf 7046766629) (lf 7046766629)) (node (lf 57729259987013) (lf 1144030862041055278) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820840) (lf 140748494700580) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3211569))) (node (node (node (lf 40134926082057) (lf 107213927612460) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416622125) (lf 8855148807692109463576) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843418185) (lf 122606552645652) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 1071964470836232252) (lf 1974385) (lf 1974385))) (node (node (lf 11879456911) (lf 918841537642201128) (lf 11879456911) (lf 11879456911)) (node (lf 105015642742935) (lf 7527046288075924013086) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002143725928598) (lf 140753059438696) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114783987)) (node (node (lf 1843393) (lf 1008922877850550356) (lf 1843393) (lf 1843393)) (node (lf 140200686117051) (lf 8855364989270316662824) (lf 140200686117051) (lf 140200686117051)) (node (lf 1892547) (lf 1062942977795899412) (lf 1892547) (lf 1892547)) (lf 141304358904033)) (node (node (lf 792726454291169416) (lf 102264245534766) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128107668971721) (lf 8855301948771138011194) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905372803273) (lf 1062940778772791334) (lf 136905372803273) (lf 136905372803273)) (lf 3375433))) (node (node (node (lf 6198790635083801870468) (lf 136350381768824) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 106114751766673) (lf 9371720692151699734552) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178579089) (lf 950373881590972452) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107217) (lf 8707908145663846449220) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114910844559497) (lf 123158389325870) (lf 114910844559497) (lf 114910844559497)) (node (lf 991297) (lf 7084387480700872769566) (lf 991297) (lf 991297)) (node (lf 15101272265) (lf 765686707470549000) (lf 15101272265) (lf 15101272265)) (lf 1153058410180968664)) (node (node (lf 1026915284316102818) (lf 864774701003046936) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 17248559295) (lf 8855337969871575646252) (lf 17248559295) (lf 17248559295)) (node (lf 15906709733) (lf 140753863868436) (lf 15906709733) (lf 15906709733)) (lf 3514795)) (node (node (lf 1053944578930204834) (lf 1080963975791640630) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8634004080183119200394) (lf 7822320312737077985344) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846282987) (lf 936842186350624810) (lf 16846282987) (lf 16846282987)) (lf 3318163))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 1008908580776837178) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124497688531386436) (lf 7822338327135587500096) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9224444023324234301610) (lf 140748897353770) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7379454317793767399556) (lf 774702701744513048) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 132503030800529) (lf 1143997876691910680) (lf 132503030800529) (lf 132503030800529)) (node (lf 8265082710607389065360) (lf 140751649669156) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 141303419363537)) (node (node (lf 5704425477) (lf 918841538581725238) (lf 5704425477) (lf 5704425477)) (node (lf 8120705065) (lf 7379562407478526738462) (lf 8120705065) (lf 8120705065)) (node (lf 16711884953) (lf 792708305234821128) (lf 16711884953) (lf 16711884953)) (lf 2089211)) (node (node (lf 88858040197222780681601030) (lf 1008889889079164952) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1614019) (lf 8855364991469339918380) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 6494019616045590200356) (lf 15906676933) (lf 15906676933)) (lf 3326217))) (node (node (node (lf 2483101701) (lf 3162479) (lf 2483101701) (lf 2483101701)) (node (lf 11879686309) (lf 1080973871396290632) (lf 11879686309) (lf 11879686309)) (node (lf 100949364644900102929465414) (lf 9150503904843137646664) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177901) (lf 936845484885508144) (lf 16175177901) (lf 16175177901))) (node (node (lf 1417361) (lf 1080971123154092056) (lf 1417361) (lf 1417361)) (node (lf 417829) (lf 9371810764144247308312) (lf 417829) (lf 417829)) (node (lf 102762974726246480931749908) (lf 950363986791481392) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 9445818464107209818288)) (node (node (lf 1677893641) (lf 900827140743299136) (lf 1677893641) (lf 1677893641)) (node (lf 137451504287914) (lf 9150593953745941037086) (lf 137451504287914) (lf 137451504287914)) (node (lf 794719) (lf 6272631653468280750094) (lf 794719) (lf 794719)) (lf 16779215084)) (node (node (lf 57727112241189) (lf 1116979578671136798) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670170696942895236) (lf 918844280247222318) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 7010564478907416199204) (lf 16040911015) (lf 16040911015)) (lf 3211559))) (node (node (node (lf 4765048839) (lf 3408255) (lf 4765048839) (lf 4765048839)) (node (lf 25841409253391) (lf 1117009265485086804) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297806) (lf 1004392885984198664) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735783) (lf 1044932977064640562) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9961593105864873598982) (lf 1008913529518686238) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 7852236837) (lf 9150539907251877609496) (lf 7852236837) (lf 7852236837)) (node (lf 2023641) (lf 134154579509308) (lf 2023641) (lf 2023641)) (lf 2023543)) (node (node (lf 1302681) (lf 927853686511222860) (lf 1302681) (lf 1302681)) (node (lf 34638576148527) (lf 927833887449923624) (lf 34638576148527) (lf 34638576148527)) (node (lf 1153045214564909264) (lf 792723697592205332) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 9445881521099734106334)) (node (node (lf 7046766601) (lf 837764098355052588) (lf 7046766601) (lf 7046766601)) (node (lf 57729259970569) (lf 7527136373262611120182) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 8781713118765142343716) (lf 136905372803303) (lf 136905372803303)) (lf 3506491))) (node (node (node (lf 9740205152083657170948) (lf 105564056191040) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 35737416605737) (lf 774702701878804504) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178595533) (lf 122608297689108) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856913457) (lf 140751447654460) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879456911) (lf 837764099630121004) (lf 11879456911) (lf 11879456911)) (node (lf 9076653868811560468630) (lf 819741997224280094) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 639585917903945736) (lf 5973385241) (lf 5973385241)) (lf 2039929)) (node (node (lf 319523) (lf 1117015865977405536) (lf 319523) (lf 319523)) (node (lf 140200551833759) (lf 1008900880973807660) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990851) (lf 936846584397053972) (lf 1990851) (lf 1990851)) (lf 17248952513)) (node (node (lf 1400875) (lf 116557896908846) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 9150485882748046737466) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052579048063144) (lf 8781505954281794551846) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457357)))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 1335429) (lf 1335429)) (node (lf 59926403964965) (lf 900825488254632000) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323595) (lf 8265069192104676802624) (lf 130306155323595) (lf 130306155323595)) (node (lf 110016382146554406048989228) (lf 8560172049193664806954) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1400971) (lf 107212584632344) (lf 1400971) (lf 1400971)) (node (lf 1080961228892078224) (lf 9150404799263056248856) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8855446076609772716176) (lf 122606687060006) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 132507057856721)) (node (node (lf 2080563207) (lf 1144021519950659638) (lf 2080563207) (lf 2080563207)) (node (lf 34638710399019) (lf 7527172388865490616350) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007691) (lf 8707655911099364409352) (lf 1007691) (lf 1007691)) (lf 17114816755)) (node (node (lf 100616656707719) (lf 756691608480841758) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412161093) (lf 864791188308672558) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 7674611236765148987428) (lf 15369543845) (lf 15369543845)) (lf 3359007))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693907620) (lf 954875280852942924) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644899552838074382) (lf 9371954905720602493000) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855504637150434525356) (lf 1098975073886765104) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1679493) (lf 878296495940796446) (lf 1679493) (lf 1679493)) (node (lf 4094058517) (lf 8265042148516679974936) (lf 4094058517) (lf 4094058517)) (node (lf 134154714497220) (lf 1062972119417978928) (lf 134154714497220) (lf 134154714497220)) (lf 16443662515)) (node (node (lf 118757524684936) (lf 1008911880586788928) (lf 118757524684936) (lf 118757524684936)) (node (lf 4362575917) (lf 6715389554328785485864) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 8781397854696597929998) (lf 1843423) (lf 1843423)) (lf 14093884496544902398014)) (node (node (lf 2751782921) (lf 837761899331797032) (lf 2751782921) (lf 2751782921)) (node (lf 13893181639) (lf 1117002666804314158) (lf 13893181639) (lf 13893181639)) (node (lf 1908841) (lf 855774093315112996) (lf 1908841) (lf 1908841)) (lf 3162411))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810447) (lf 1144037460319125600) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523156041) (lf 140752454746120) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773452495) (lf 8560145031993947045938) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 711647915559436422) (lf 774711505823563816) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3691405351) (lf 9372026936926361485336) (lf 3691405351) (lf 3691405351)) (node (lf 1728663) (lf 17181696060) (lf 1728663) (lf 1728663)) (lf 7986896951)) (node (node (lf 12953313433) (lf 1117004870861127756) (lf 12953313433) (lf 12953313433)) (node (lf 69823216705583) (lf 8264979106917989695528) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892581) (lf 936838887815544852) (lf 1892581) (lf 1892581)) (lf 17249067257)) (node (node (lf 97318121824393) (lf 927836090902626348) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485877768) (lf 9150485880549023481910) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835915945) (lf 792724797909237798) (lf 136904835915945) (lf 136904835915945)) (lf 3522881))) (node (node (node (lf 84122371432581) (lf 112163273441356) (lf 84122371432581) (lf 84122371432581)) (node (lf 11215908654132681343016) (lf 7379472332187444281368) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 114912858284177) (lf 950352990869733412) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129722499121) (lf 1099008059235991612) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11879456905) (lf 107214866432046) (lf 11879456905) (lf 11879456905)) (node (lf 991287) (lf 1008893184392413214) (lf 991287) (lf 991287)) (node (lf 8120901705) (lf 6493992579054663139336) (lf 8120901705) (lf 8120901705)) (lf 141303956283625)) (node (node (lf 1368227) (lf 1144050657881211000) (lf 1368227) (lf 1368227)) (node (lf 1144019321196298398) (lf 7822284272944942678060) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7852597349) (lf 107756703416340) (lf 7852597349) (lf 7852597349)) (lf 141303419248833)) (node (node (lf 90068884532267570048622626) (lf 139647641436206) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 5302231115) (lf 8265096210403906191418) (lf 5302231115) (lf 5302231115)) (node (lf 7315742763) (lf 8781442906086034505770) (lf 7315742763) (lf 7315742763)) (lf 3539279)))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 1335431) (lf 1335431)) (node (lf 59927477755949) (lf 1008911879311720512) (lf 59927477755949) (lf 59927477755949)) (node (lf 14027432133) (lf 8855446067257749012544) (lf 14027432133) (lf 14027432133)) (node (lf 132507057873101) (lf 8707908131370195288106) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624500363) (lf 878307490654584856) (lf 13624500363) (lf 13624500363)) (node (lf 3959873587) (lf 8855274908481676066840) (lf 3959873587) (lf 3959873587)) (node (lf 1990867) (lf 122606955495466) (lf 1990867) (lf 1990867)) (lf 132507057660081)) (node (node (lf 10268893319) (lf 918841538850160698) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550665754) (lf 9150485867354883948574) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056415) (lf 1062924286098374664) (lf 2056415) (lf 2056415)) (lf 16846250171)) (node (node (lf 1035927981128999074) (lf 837756401773658142) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 97926681115941660810297348) (lf 864793387331960878) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 1153014974101405732) (lf 7449927719) (lf 7449927719)) (lf 3490079))) (node (node (node (lf 1351813) (lf 3408249) (lf 1351813) (lf 1351813)) (node (lf 61026184060971) (lf 1144026465202847820) (lf 61026184060971) (lf 61026184060971)) (node (lf 131405666967751) (lf 8855365009061525962828) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856700463) (lf 7674728336952530599984) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1171471) (lf 837759151492251678) (lf 1171471) (lf 1171471)) (node (lf 7852154901) (lf 7600977376260437671960) (lf 7852154901) (lf 7852154901)) (node (lf 778263) (lf 140752455073840) (lf 778263) (lf 778263)) (lf 8121131093)) (node (node (lf 10551960965571011592206) (lf 1144021520621748288) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356244511) (lf 7527046293573482151976) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843297) (lf 792711603769704462) (lf 1843297) (lf 1843297)) (lf 141304358985967)) (node (node (lf 26940786647049) (lf 927833891879370792) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893165191) (lf 1144027563506122798) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642281) (lf 1062939679261163556) (lf 66528037642281) (lf 66528037642281)) (lf 3359023))) (node (node (node (lf 7305658333200028598407) (lf 107212585435160) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61027123585039) (lf 6346391613663047041048) (lf 61027123585039) (lf 61027123585039)) (node (lf 62127843434569) (lf 1062972117136277518) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144046262788374734) (lf 936856480001851452) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 927828394254614662) (lf 837761900606865448) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015642841255) (lf 8264898036627138740254) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023623) (lf 140752455237700) (lf 2023623) (lf 2023623)) (lf 17114800375)) (node (node (lf 1843353) (lf 1080977173353726030) (lf 1843353) (lf 1843353)) (node (lf 69823216672799) (lf 9371810772940340330536) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876131) (lf 91263491948564) (lf 1876131) (lf 1876131)) (lf 141304358969585)) (node (node (lf 128104984289445) (lf 1116987275252531244) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035269) (lf 7379562422871689527354) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388457) (lf 8560090982201348735014) (lf 132506789388457) (lf 132506789388457)) (lf 3227973))) (node (node (node (lf 110511187435657) (lf 123158389719136) (lf 110511187435657) (lf 110511187435657)) (node (lf 106114751766697) (lf 8264916047727113371672) (lf 106114751766697) (lf 106114751766697)) (node (lf 132505178579145) (lf 116009483075620) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488242360368) (lf 7674728344649111994430) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14027202705) (lf 112163272884270) (lf 14027202705) (lf 14027202705)) (node (lf 8120623129) (lf 7379517371482252951582) (lf 8120623129) (lf 8120623129)) (node (lf 14564368585) (lf 6494001586253917896712) (lf 14564368585) (lf 14564368585)) (lf 1153058410315284696)) (node (node (lf 88255274378863047984037892) (lf 83572547764248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702576) (lf 7527172396562072010796) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693605) (lf 17180360724) (lf 7315693605) (lf 7315693605)) (lf 3252619)) (node (node (lf 102815948431499) (lf 918834389206007862) (lf 102815948431499) (lf 102815948431499)) (node (lf 13758980235) (lf 9372026955618059157562) (lf 13758980235) (lf 13758980235)) (node (lf 16846266603) (lf 8560090984400371990570) (lf 16846266603) (lf 16846266603)) (lf 3359063)))) (node (node (node (node (lf 1597579) (lf 3195245) (lf 1597579) (lf 1597579)) (node (lf 130304007577771) (lf 918844284810657864) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 9372026958916594040896) (lf 1695823) (lf 1695823)) (node (lf 16175177957) (lf 1153052357899960362) (lf 16175177957) (lf 16175177957))) (node (node (lf 1679499) (lf 954870333587488792) (lf 1679499) (lf 1679499)) (node (lf 1089971177395601554) (lf 7822284261949826400280) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632900) (lf 1062972119015325738) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303419117745)) (node (node (lf 10671546503) (lf 1080971125435793466) (lf 10671546503) (lf 10671546503)) (node (lf 138001528610987) (lf 9371864810638310735902) (lf 138001528610987) (lf 138001528610987)) (node (lf 137453853360330) (lf 8707745983091911983112) (lf 137453853360330) (lf 137453853360330)) (lf 17248985325)) (node (node (lf 1384489) (lf 927828394321231902) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 1144016568389681198) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577798375) (lf 8560081973902582349860) (lf 16577798375) (lf 16577798375)) (lf 3227941))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 34637904994319) (lf 1117005966950203470) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405532717199) (lf 9150593983432754987092) (lf 131405532717199) (lf 131405532717199)) (node (lf 110621361578709332567834670) (lf 8707908134668730171440) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 43433863667727) (lf 918841536971112478) (lf 43433863667727) (lf 43433863667727)) (node (lf 303125) (lf 8265069170114444247064) (lf 303125) (lf 303125)) (node (lf 103367511432038938879508502) (lf 122609505796156) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16712114389)) (node (node (lf 86441664369572064459407374) (lf 1008916280780783688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956087) (lf 8855211866882985787432) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457315920) (lf 1071934784022216718) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141304358887615)) (node (node (lf 57727112224777) (lf 1116985076229275688) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453641) (lf 1117015860944044078) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807456308923179341512744) (lf 8707718976887310499876) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3244337))) (node (node (node (lf 9740061028098481635332) (lf 10939924526) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62125695688749) (lf 6346436649659320827928) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192781) (lf 116009885581332) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 140750642249788) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14026940559) (lf 1008898686447255592) (lf 14026940559) (lf 14026940559)) (node (lf 135802505322663) (lf 7600833264370896437278) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 1099008065611399276) (lf 1777753) (lf 1777753)) (lf 16577880247)) (node (node (lf 12953264273) (lf 1080980471888609364) (lf 12953264273) (lf 12953264273)) (node (lf 140200686117047) (lf 9371873823335123632168) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892515) (lf 96761050169364) (lf 1892515) (lf 1892515)) (lf 17249018097)) (node (node (lf 1044931881915957412) (lf 105562780467246) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107132035209) (lf 9371810782835944980538) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803241) (lf 1071947978161750054) (lf 136905372803241) (lf 136905372803241)) (lf 3424585))) (node (node (node (lf 7379382255801213173892) (lf 136352529252472) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 132504104607917) (lf 864774695634190360) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353737) (lf 1004417077119418404) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107185) (lf 8707908152260916215888) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14027202705) (lf 131954482479150) (lf 14027202705) (lf 14027202705)) (node (lf 335897) (lf 7379535385880762466334) (lf 335897) (lf 335897)) (node (lf 16711950553) (lf 7231889363602151653384) (lf 16711950553) (lf 16711950553)) (lf 2056315)) (node (node (lf 8412490009117514285188) (lf 900803498022076440) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17248559281) (lf 7600977387255553949740) (lf 17248559281) (lf 17248559281)) (node (lf 16443580645) (lf 6494001601647080685604) (lf 16443580645) (lf 16443580645)) (lf 3178761)) (node (node (lf 1053936882281627786) (lf 1116992772810670134) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1679437) (lf 8265042170506912530496) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 1044928579018129450) (lf 16040943819) (lf 16040943819)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p27179 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ccc2308f73100d3efe2d185e8900f3e9c3af8b3f16663e845a18f6f0f2e2cbc36d86f91f3a2b441a285af0a5614fc4038809106619e430487270a361c347b18b308f2f2ccc7d08b43067e1e5c7ce8ad09ec73e845a1852b1ede1c0c0998f631f12211429085230ffe2cec59b853f095211841cd8b349f4f3e9c4d5c15913553ee638487229f4f3dbc5998fb9167a13fc37b86db029a2cbc7d38ad09f732ccc7b78fbf1f713f0623a84489f7f3e845a18f6f0e060ce47ce8ad10f2e04cc5978f630db6211437b87ff09f22f2c59d4fbd8db61bda7d9c47b0a8d3e6e3e587cd108a20243c788071f3604e27bacf750216202c09c87998fa21e623c6c83b0f193eae36c86d50ad11e5e7d08b430a563dbc7d98f771086213442288090ffe1e5c7d5850d1d0d3eee4228f629f4f3e845a18f6f1f721c0c7d38e991eed3ee6391870d16613ede38687229f6b1f2c3e6884510121e3c40381390a1a14ea7d9cfa1168614ac7b785130a163a1c7c78faa9eb33d644214f8d8a4e04cc29c87ff108a042c1a68f8c9f63117c22d8b3f0bba2cd27c7cf8f0f1d3e2e3cb8f8b06ed3ebe299871306ca1d327d0c74f1f413eb61cd84a89f57149c5e5853b1676137c7d4c49309593e9e0888f689f4b124c2544fa39012201a7d0cf6f1f3f1c1c3914f9d829226aa043c3b309b902160428009010d1c462e987109f3712d429d4f9984ca38c27cbc59d0df53e4e3ab86d70a661ae435e87071f253e5638387489f271d1c7c8c6430c8e15a27c4c52b1f113e3e42287fe9ec714ac7b14f8d8f1e04e27c4c53b0ffe21147b1c78f10863d8a7b7cf6f1f120bec5994f8b90121f327c4c15514be1afc59d815d167a3e1e3598f6a9f0b140c2ee86fa9f071ffc7c0c84510853dfe3868f7d8c4a1c927bdc7ff17953de615d81289eef14ac36983570e5d3dd6276853a9ee709945964f71875e0fa27b7ca5f1edb054c4d54f6b89ce3d9624885211ec93da62968337026604e27b2c1051ec93d9e24884e11ecb128c3f98bca9ec704e425e872e9ec31c4c36b85330eb60d743a44f5f8b3a1d1a388c6d70a66171c2b487110c861d1a7aec6b90d7a15a27adc8090f2d3d6642287ca82ef00bc0bb4f5789ee12aa7aac39b09553d4e0478ed48f4b01842d5c7a5107a1dfa2d4c5ab0b5213727a8c6010ca53d3e3898f4d8dc61d227a5c5650ab2012c0cc4f498afa179a7a3c57d0c5d3d162fd808f044a0802412c8250f393cbe16885971e5d3c762d18f1c9e87140c26e4f418bf607f279fc6910afa168c0e885e69e7b17c4127808b03e13cee2d181d11e093ce604a843d1e6f033c02684dc9d7f13142638ebe9e6b16743294f338116091c0f8437b8d120dec1494f318db6140c2f186f89e5f05940d1825303113cb604981fe9e5705cc357829e8fb31ff43ec4f299e061e6a793c4150a3d3c96209851e9e4717bc3084f0d8cbe3c32790c3b300451bf627b84dc8deb1bd426386fc9e3f1efc40bc835102d3c76027819c9e371d0c3294f198f661ddc7684f17809e07fc2ac819c8eeb1dd40034f158cce16f2789c83510413c463dd827487530e1c20d83a89e1f0e142bc849d07313c362f685931e1906060b681809e1b18342a6881d107a20320c0c58303013c2e0b681809e130e1c1d44f07904a207a782c04f0331209641f87bc82fb05b40be46138c261dee3bd88249e0720f43d24f0182da00ec2c781808f53167437785e68ee71e943b9881d0c191dde3bb87a888830e2402884410b4a0ee277fc5ef03dd3bf62fb85f90a3d1eee3d2883d0f753bee1c5851e9df315a401181930ad2008c3728ef782460b920c1c16d006e060a3d7c7af0ee63bd63dd82729de705b42c686af0306003414f4ef18f4e1ec641f87b09dc707240b68ef102fe153c2a88ee29de3002400581990ab207fa777c5fb03fd3bb60b681829dd70e1c01d858f07493ba61c3803b0b1e0e9a773c16d0b0605f2772c83d0f5d3b8e0cc801303fd3b8627b84ac9dbf20d43eb4edd8d5e0a820bdc16d02f53b6e0b6803b0b1e05fa76cc8210f3f20d43cf4ce999d20aec6894ed781263b5630081fe9da71ebc41e881c9da305a4021824703153b3e422878e81ab161c39040d381a6004c06a4ecd8d5e1b12765cecd1d9611742278a3c9d9b3b2c513845314413b2e5168a3308ae287a764c0410b2a062a763cc031d8b0bec5594ec3812e147a760c4c30982025428f4ebf8a5e150c2a087470a3a110a3f0c8310fc13af600c80090b160e9a75dc69f052533ce0d681a119e53a9e2988ea69d73180432a4eb78c0607fa75ac5fd0ca13ace19383eb8e2e1c542b443e587d613141f24eb182da163c0c14eaf8e7a1dc22fec5ff0bfa147a756c505025d1fce40085c590821fca2e1c5c50a92170a755c16d02de07823f6c53309ba1d063a0851e8efb1df43f644b7897a12dc3974ea98a620ebc1f9846308893a9e1d784489d4b1c4c3a54ea38e1a1c9a750c3f30839196630082028caf19642ac86569d3f1b8c1b54e9d8a5a04cc381813b1d371cbc74cc7971012213274bc1ff0c06181428f4e958bde1832749c5930be21902748c57f0bc93a3e30d86290ad13a3630e862b0ad13a2e1c2846108be0e52744c6650cc239a25e5c52709c2148429d4a8f951e0bec1768bca951f2a941748a8e9d0f044409c4e858122147a741c16502ed) (q (ReplayFast.packedGroup 6 0xf2a7a0cecf1e671ffc29f4f178e1a0c8a56cc64b11d71c1c3a348e99f221d1a3cbc3ef084d1b0631a83550e65103e207851e820703d408145298d7e3e92081cfdd020614a427c80a91f5212ac67486c1006a01e41d2452994da056c5b884ed02922b640858b6f0a423f94401878d0f2d040e0ad8b7102922b642568a6d09da2dbc2908fe50ffe200476787e90b8a040c5b480a916d60e3c1d5c1050941040e02c8a6d02163f740cf88eb11d20eec28185e31fae0fa41f28b6d07560e3429484a1017602f4012810300c21dd63ba87809dff0ebc1f04ec9806a12aa08ec11d00451f8e20184270fd21f8a294c5291fb13ac67ca8fa08a4f149c7da4e9d8a4e3e6a74bc1711d2d33ce0998f9c908b13b47c647118eae1c42420c5211ecd20fe01b8eb0907b0d4474e483b84ce3d3a41cc5311f8105de2bd8176906b05bc7a0483182e23c5a415c1711e81209e0b38f32903f06ac679480983663b22296c1691dfd04ee296813a830f059c0c3453f8a4e14fa0c5c167031506260b3818883e305a40f841ed82d207b20f9c16903e507be0b481ee83eb05a40fa4395870a0e521cbc385072d0e661c28398894b124425244298a5210a2251c4910945127e248849e894f1244253453d8a4e14f2397c52b0e5d04fe296813e826f14b409b413d8a5a04f2398c52b0e611cb6295872c8e6b14ac39a442f8a5210ba216c5290859109e2948426885714a421547fb90121fea3c1c8350f051fe641f87f88eeb20fc3ba47d5907e1f523cec83f0f39206e41f881e8fcf20c43f344bf907612fa408c83b10711f9642087e48f8721143e147b7908a1eda3e4c7c910551ff63e4881a8fb71f243ed478b8ffa1e2a3c2c7fd0f09153641e854c901b20f44134789907a1e222a6c80d0a99203e408854c8ff3203c2a644bf8ff212fa3fdc7fb097d3fae3648b3d8e0604cc59e4fe98b2a06360b3818c9fcf044409cc52d02713f9627685398a4e14e27f1c01b05413b5e27b8ed68e6714ac3994f5f8a663d7a7d3c5071f4d3d5e2498f569e1f00b47874f1d82de3c7279ec1691e793cb60b88f2c9e0b05bc7824f5382e23d4a7f0c58d1d993b760b98edc9d73169c75c4eb782e23ada752c5331d4919660b8865887430e1c1d043a7870e0e9a358c4970d61040624c810082ff05b40bf419b82de066a0cec16f033907ee0b881fa8a8f14bc2a3419982de06620cbc16f032d06560b78194895f124c25744ab892612aa1fec38b07f90e8e1c383a2874b0e1c1d244458a6211121dcc3890771080e0b8820283fb05c40fe420182e208020ffc17103fd111e2988446888714c422144498a621122225c53108951d36299874c8e8f14cc3a3474b8a661d2a150c17305410a8e0b982a2853f05cc14f429d82e60a723a4c5330e913f7e1b08b3296871c1c5a14f4582e23d1279dc16f1e753b8e10d8ee29fbb3f7453641458a6a05127eec2ff0f1d3f6e1d884dc9fb304dc28884289faf0ebc23783e89fab140c3af8fd38bba1bca7e8c7070e9e1c8a7e7c03100f912a624986c309513d7e3708f5e9f231b0c35d8f909f9b18545684fcb8132008a789c531075e1372659c49d19651f5e78987d69f6714bc7d9453b8a4e14ea7e4c52d021604e27bac4551ee93f1e3e583769f8b1c2c38485688fbf20ec3ef4fb18c3e18542b44b81889e2e021a5c7030a560d2c369872e9f133e247d6c4b509662cea7d3c6db0df53e86299864b0e8e1d2c37183689f3b13ac38183511f113d3629a83671e993e5629a864b019a1d1c26b8fc0894312442504f778bea2b427bac3ad079d12b627c84ac9ee71bec2d084dc9edf1d3c59bc6d70ded1de6299874f166d001e00387fd0ef13db62968f749dab05c476a4e878a5a0d5c7434f638a662cda7aac52d06a63a1a3f4c8450fd13d3e13689d49ddf05c47774ee18eca11fa256c49309593b5e2498fac905f124c7aa44db906220ba264c4c909b61bda74dc6250e4132c636c85c70de512a61ce84a8968714cc3a786d70e91201e37188071f5d12b635f84ac96831d7c7be47b990621ee259fc52f06c61d4c7a748078e260d8c4038b32967b0d4459dc52b167926ae1af8b3a8f1f26ac3c74b338a6a04840a24a5f87e6147a3c7c78f16822ccc7b6830914bd2cf674d813896771b8c59cc5330eaa3e5259bc3631e9d2cd621d80d296633d641bb406f8b8a20da034c06f00d2008a597c4931dc11f1642087c4965b12441c7849e8fef21143fb84be95a31b74370856891a317d42c2862e919f144c7bb47d1892613ec256447f8a5e11fc27e85468f9f1f443e7484390961fae41887ea900f3b5c192478f8f1e2cf43b08fa68f2f0414094478f9f4e1d8c7d3879709f22cec5e5880110821f943ff884510861e3c2908503166a141c52f84c509862ccc29b8fa1168614ac7b7875f167e11847ce8ad102c60d140858f69027204f459885110a2602dc38687310e4e18c43198609167211242348b37071e100a3cbcf6d14be13b45998fa116863e7456883451f4e1d7c59f880716621e5c2988b2d051a195c31a82651961201e7d3875f167e3e845a1870302663d8c7c484930a422cea3cbcf6f0f2e2cbc36d86f91ee62cd42e68fa70ebe2cfc7b68a5f09da2ccc46788d10e1a1c9c5968265100e3ec422c8b3716720fcc7478fc3892e147a7b9cfa70ebe2cfc7b68a5f09da) (ReplayFast.packedGroup 6 0xd4c2db8de491cb239414b88e68d5b1ab415782ad1a8e35141198d4c8d5b1ab41598daf1b0608e46cc46ad9a4a35b411f8d5e81ab056459c87550e0e1d2c2668725098e2d0c35680d50bea43d48829102923f11942a3491d923a247c7bb51058eaa1c1c3928b39099a14cc7935103840a14cc7fa510183d2381a87fc03702f5035636180d51f4943f630081fca1f706cc6bf50f983aa05ea87bcb6d0a3d05f62c4817ca1eb003c0088ad0a077169c81d50f39312117c4c050f189d614ea474c8e90e4943be21590ed8a1214e2875c5e1211d43a62918538a1cf148c22f8538a1cb121c871c6ab08761a8a870c03b0955437e2ae85630ca943760ce86e10b4e1d32365c1110d9613ac1ab909321b741c429d50d98e4a23a439150d789b619d2851d0a3100143567468724a1a717841f450d187f6008a417c4f7105d433e2fc83fca19b13dc1f450cb807212aa474c7071f9a23a284dc0372135432604680d0a0ab13b429d4fe7a0aa3f9a863c5610d8942c603c90b0a18b1d9c7be50c39f1e3f927f7c5211fdd3f2e0518fcaa183415c1ca50bf8c5a1c9285ec5bf00c242ee3c28818a17310ec24550b787de10aa85ac6270e49046e08f811aa16715843175079a0f204fa858c5e109060f92857c207042a084c70050ad841a083c71550aba0f617942ad86c4a0c3163477646ad9f3e1c1c59c87250d5a4182279c4eb09e542a6285853aa14f1ccc7c1853889e713942798ac2a14b149425143d387ba0f4c26e45a18b42167c26e4c3f8a42128a563cac709da30fa851c7e5081141ee2bf907aa1430a5c4fd416982d2081c0bb509f841a084c6f9509d8c4a189c05a509b8b1208b47765099871e128284bc70d0e4a3bbc19341ed811608d40f64eef844a3bba84ac70d064d424e286850b167539166b2849d1c8942463d887bca11f0ebc23683e8a11b1dec3074ffd9dc211ec3128ffd1ef9422e3128ea0a11318c4351505f8db6417a843cf8f20b94216312841ca107140c2ee83e0a103168c0ce507f8c6a1cca418c093106141f61ad8380a0f715f43945079a00e10b283bc703069e1cba7bcc1291ef20aa418b5075811e07fa839cbcb20e33a1c3ff4fcf80963f3a837c29f0036003405a506d9f3e1d5438387250b0a14cc1ae8ea5064a2ce42fa8171099a3bec568506b850a0e0282fc76d1f0941762908538a0b7192c22150559f1e2f2a446c10302ba22327ffce990e652236081888d20b119de2d786769f130d3c7ff4f558a3e0c945c4c605012e07fa446c103111a2e240818f5520bd3d9609983510e063e227aac1031eca3d5408145db8ba2176c2b44f558d66056482a8bcb0ffe3b3c82d8fb70ec61adc82e488d971241644d5906b1112223453a8a691eee2f2c0a5835d0ffe295c5338f5514d541ae8358f659eca41527aacecf02663d527bbcf9f0e0e1d54392858516723ddc3a5506b8d663e7e3aa8f9ea0c31614362505ba0b6418480c89c6a0d316142fa8568a0cf1d6c59b50658e260c8a831c5e30df540660999018a0c305644ec505f82b225d282ec15913ad416e0ac814b13212e2682d8a7509da2e2282dc4e709c229da82cc15913a5415e3ed87a2a0ab05644e850538bbe1bd2828c64f0c9a15a2827c58707491fbe3a387490c620cc43f7842c9f3b04447ce504d8c6e19d2037c49f00de1baa3f7c7ef0f3204ea25fc4bf1091412e2c583a0a0933e8c29d50478e261d32822c4d707d1410e1d78442a0533e8c29e411780d6045c8144fcd8c3e3f32820c0390b160e9a3cbc3ad0f2d40fe283903d8bbe1bea7ecc52109c2116c1c78fd88197032c0114fef9fde128a81dc04f03393a862338ea0a0730d8c3a650379f1e14e281ac74f0e0e40ce36b8746a0630a6c358502f898a1364097502d8bb215a2815c6b31f6d40a6283812ea04f163c78450258fd62012811c4510f2d10161c6840493930d240998fe68207040c4e450218e1a297a80fc633085a10ac25d8511026d40761d7848a8207054c081501b8bea18ba407c04b03bd16c628e8726800f001c2d8880ea0330d447e4501780720e9280ac08d0169404e2368b6aa023064437285aca01f00d403f50038e1a400a7cec1331f394036024807ea0171c4c3a44fed8e263fb2804c7490e8e0cc4318813d0856401e3f58794810f013404350059f8a147a801c7250e46147c2c285f90c5d400620c80b49fff18d43984ffd8a3a107401c83a69ff71fa47c084271ff3143c3964ff78a261cba7face8501693a1e7678f81119f233c7434fdd8ad20fe432284429faf17b42b685bf0c1e206c40a4b7381263b52081c10313912dc63818b6f8d921cba5b6c5fd087e0ff25b5c3af08892da66588fc50e451fe62de87f910290476091811c8207056c0814a6d89fe1dac2a343ab89fe1d842a3410382062dc40548b6b08b62da42268fdd00f22dcc2f0845116da29b427683e5071a3f5c27b8b6f16d6148c29d88010b8a0eaa7f9cbcb0fe71fcc24f4b7396e2040c5b9845f01522daa7f8cf830a753fbe2e288010a753fb63a384330a3d3f6625085c5100214e23bec77d1065046e08d80229f8313b429f4fb58b160e927d0c3f308853e76381834916753e6e1f784289f2b15cc7414f918a721fcc2514f8d800e203a7a7c58107493bde0c78ef696eb3d3c375410394da040c1818b749ecf1c1c3a44f4f8972))) (q (q (ReplayFast.packedGroup 6 0x372415c8e6e88e70e2c2b183890aba11cc8cc4481870e0e242ae855509fa12041f083e300f2179a8bbc6d70eb641aa23cc47922ed419e2839066a33714c48c351998ca6110a8b8c653089533ee0ea817e99d7120c8bb481f99d645c440f8d85036e33ea8cbc387071214141f351958266464e1a891918e5e463e25e8138a31b0a142ef81e288fb11f4842518b91a608ba8c4c70d0e4939163718e44a30f0e2c24a91858e1a147a8c1c467210946062269083210a45fe8bf845108b624ea8bfc94708aa24e2842c387071642128bec4fb095545ee383853322f30e2c24a851ea147148c22883ef214641723f3c7e7100945de1c3838900ee14141f1517588ea45ce1c5838920b545c66758d0d1b3e06946e85083870e0e24841516f83ae3b9a8b6c507092a0e2436d8e4582321372632c2bd055639122dbc5b70271317662e82b918c945ae08a84dca2d324a41c7892ca2cf03241fd8444a2a31d5c8194eff88da3bfa18ac6bf1f6d0c4e18a8513062540b62e7902ca29f14c429a89911edb273c05f89c29ddf3e0c1a54c978a6214bc4e989cf08aa272a649c50b0a263db263acc71011e3bbc6424c7198ea324c64b821318e1324e104915098eb329463a820d192532be0048013016932168a78c85042608646574c8598ea085c64243a98072161c1d4516598fe458e64d820d197d4586650820d199d2396298852f11c9457e298852f19b623946714c59817e18f462c515d99c6333c10c8c88a2b705cc0b88326a2b3023c7774c9f993e325c1078cc2993f083410c8c9ea2af181c2b447bb80861eea404c16710113f3e0778fcea2ab012c03e515382e208042b18022a2a3081c63c514f9986329410a8c78a29b148c7b2514b8aa205fa8a4c08f03f531260dd81a31891451e07380d291bf168c0cb406991c2237c034514582663f228a1c58303b200cc0bf419b83a6066a8a0c061227f1e143d0513d8ab218ba7a4c68d1e9144ee1ef808086eb0dd46675139866e2832645c79b1dca3cf2636cc6d18ea068c6454c6d835206d4636419b8b46012c0cd51378bde07c289ac535160a44d41ac834f15f944d62998535161a0d345ef51339da63cf2898c5a7032d2e7e0278194960b2c145cf512f8bda183a640c34506ae2e3a5cfc5330a6a32045cf834515d132062998535066e0ce45784c4b88423a4a623cc47036a068c0dd8c4a988f32040cf8c75035207046368b65188d312e0cf8c8119162d94625512d80960662895c04b03292d960258b5f8b4606625aec51721692d36298853316ba2d34298853316bd2d7631a8633168d2d2e298853316ca2d2c31e8b5c96bf18dc5af4f9d8da63e72894c5330a6a0c6c1b5512789d22ff25afc63516bd0dd61ba8cb6a24b066400c8568a247064c17151218a423d9288fc5330a6a2e5c5758351174944761b582e0a237010487d5119839e445e02591158b4e0662889c2d1031144463de8272960b14cc29a834306820cd4582510f80820632881c5310a6a440a886c5310a66195a885c5f103e1442633391078b2616fa882c04304aa43ea881c0d901a543ee2cb818aa1ef022c77d50f58ffe4176270905c9f1f3e3c09e50378a4640da3dfc0610f071e0c3df50d78b7e42463fe87ac9ca326dc22889b484df022c11a8e5104dd421e2d38f04a0d7141c37d4cab85760afc6dd4c81990232ac0de8c74990306d40e18c809ff7081c7c8c0271d053e2602a804f08893dde2fd821f1e593c361ec8eea9df717c411b82731ca342440f84e4f808616543ddc23b04e61eec0c54e478a92152c3074e3380c237de3ed87869b5318f43984d67875a11542144c378c6e11642154c2b9856309422a8c369a9f353c6b382bf1b51353e15382a91a9d308622f8c209847114c22b8c22984311642308c209857114422d8c2a8a5313e42944dd78c920ed42214da787e6119c310839f083936262be85850de53606274853e9a9b15b47864b3989d20eb422a863d0a7e3fec3ff49218e063e22476c04f21b9235e25884bb0a723e3c09c472d88b218cc46a872d096612e429c9025084d2356425884d0fd63e8c21384b10a71234e04782028d5b00d42c083db0749155e2fd8589044618ba06ac53301aa3ddc1c58b39099a1c1c28f430f89d614fc86b880481ab056459c86e10eaa1c1c3a58b4301aa0c3c4908724861f155c007801d220a02d206ac0d50d5a0c3c2abc75504ee0e02187c5650aae1c1c3aa91050c5e1c9206ac0d502e205cc190816d02de234c1878d891b4a369c6c082451a9a23b2469c17102e60c844d588d511ae234c0b980d50eaa3942469c34711a50c3e0de817102e60c840b78dd71c8e393c6fb830f048a23b26f2c5870b161ca267bc3c1184933ae67b81b9035a07146754cf79bca06fc0d38cf69bcb43ec6774d9b8c96121c3554d6d8c521c926a6cda7061e3622692c0d300ad248633d8f48923b1c1c39248e782aa2232472c419091522de45b88e51b7e085c6d748e58426085472948b79b3638cc10c8e2290c713847c846ad8eaa41aa2dbc4e1210d035659c84cd0e0e14cc06a81711df63dda06ac53313561c1c59c84cd1df63ddc0ac88630eaa1c1c39289ab01aa0a54190853316862ce42668efb1eee2394316862702da00740b7814b0dc21d2c14b891d116e16dc87b86ad11d916de490816f04ee23b47a488d7030a) (ReplayFast.packedGroup 6 0xe3c56150398dc640e28e2c32b04d60dda3bac0b90eea017a53cd1c5150a097453c529d88c24a7294fc4610a7d4a763ff8d80a5371f243d651afa35e12aa94cc3ad1b021ffc3f49022a09341243e6529784c22a0a94ac0b724692e3619e8b8ca52717843b852918d7640c2947c1ab22350c860b9817106414a361328a80a5172a0405f8aaa9d371d443838e9a96af1bac3648b5680df1b240375289980a0d645d050b789060fa2606c451017e42da5ecc10b17b23fac60652878092008a0fac24f03e9452e01b808f0442452c0ff528582664652941c55500452e361a08b8ca5030e7c257483b907646ec4de4bbd86822ef293fce8507f949f602780ce9f173e2c09c4797889e1e5a8d1c341017e09948d1527b92ee09944c451b989d60d14364810b2372324c937c7ff24de2cea93cc39b22f949de265851ea4eb1ddc87d52739d3a49c61328376a4df143429d4f9b8f921e8a277c45d09dd2dd62288f9a89cb2dd40ab84e4a4db0c044d84b5786022d5a935c2ef13e513be292838f0b6a13ba934d25b0a3d43ae03d90eaa4cf1b947ed5265844233ca931c2051fe9432e27d90cb2361498627d91b11d933b2409747e18dc60d8c82343a18b0e0e82277c4ef0fc1497e08c812ea4bb3d4c19251fd8e0e1d441b4874889cb0bf42724849823201ec75644e5a3fa285c0a98b7480df139403742ab8d9204cc1a8870316de211c42487c510221bac15e82ab062d2dd617e8b74a49f02fc4bb522f8d661baa5bad1fd245e0c0c41bc15b12f91fd627e846b0a8d0e96775924f07491f8624f87f50b8a1f8441b8b74950f0d14543525b8e26477c19292598c0a0ff292bc3eb0a3d2a1e1a08a86a4ab0d6453f525389ea3ea2790c3891e4149463b290b4a49f161c117524d86a62e92203c609080d492e1ac89dea4931d7432584711d7e151a923c6e30e8d49161ac8b969d87081c6de45e59d863a5a2d9c57d0bc9001e2d98006a4872d2412e878e97830d145e052418dc21d32474c70d0ea223a47db523f86820cf45c9523d84d648ee1978ca297830d045e051b79d9e3e048db52398d86187c393523798360d645d1523588de3a9a919c7070ea242d28e1c453017e470a917d1fd245d401e22980bf027e401c8e15231806e3a92917c2fd06062a8278ec1dd1e3a07928b8c55d0712158c1c59170a3fb05548fe522d88961a1c222522b811a4892914c38f17c5489e11381faa44b012406751fd82ba47f2911cf810e65409e01d9026a4430e8c1d08eeb006a16040f2521f9bca0e8290ec08d019d48262578b2f2412405a90dc80f00da07920cac195032e014c2d452199f021b02859c0970405154e2a990b2a42f084c6e552158bf60802909c4f71f493be60b982991df148461c39187098612aa205c7550e49101e20385090815483e3aa891c9e9f07940ee85a31d210f5e1eb8f4e87670ecc03683e6a41b012403e42db843a33ca16cc2db05b21372905c4c30a3d48262c28587095d23561f784510c7a2354399520787660fa2065c2ef019547d622890e88513162477640cb860647d48e591fd0606032c18082890ece41f2679c08f0169032e181815919e5032606480ca85130a241428972a40b07dc1924ea58b1a3c2a5facbf506a20d645cd4bf59d4a2fd2901ce071be6084c6cb520182b2268a8ffc1fb1b7947f61818159130d47ee3648b3ca3f314c41d786fc9d4b0d345e0435d86ba3a928fbc2c51b85203e40781e4a3eb05644bc51e589d6148c8f251f3869a4512679c52312f633cc4d5898ca3e309fc1c0480f901e01fa6cdcd9b0d4547b68f68a0c96e30d445b851ef88a228e28f6d145069a27ba8f5c35d201547a63b38fb6a3cb1adc3f951cba3ca472c8f3501d87ce40741f251e782a628628f2d1cb06062a8a8b3c3af22cd478e02580808fe7116c1c787f30a714786223844b075e123a8efc5330e263b0c19251dd891e110a8edc2210305472e0aa91caa3b3116c51351d7845602d28eac32d23a707a418c51d199261cba8e7c1591495473618182ef1519472e0ac91c9860626228e3c51302754716132826b14cd2cf60858b3c8efb18dc8e1877d0ce9470e31b90b6a383002400580cea37f13f42358f70a37b401c21451bb84da09ac3c751b99d9e3e041a291b796de144c7e44f679d9e3e0409d851316dd37b63a98f669a6736848568dec9a5734f4695820d1a6546d610085511dd946ce1c4849509b946c68be84fb235f3ed47d451ad822604028d5c17302de0b8a8d4c4cd092e0a84171519987d20f8c2c08f08a26b0124018808080cf117c2298a3a80cb01940008066916722cc45a8022a18f154486351258dc61b7414f50998a4a42627fec16f2249393e0d68e4e969b1d947fe4b4b969a2d2a640c3591901447e89a911e985730846154c2388b2308a3d4c57f0f511b0636986c090c714844314ffb836e3fea655c2c3195542b610390ac958f13cc56350f98a6646627e7c1cf1f9d07ee01990f882ef024c0fd416582ca05da41ac21f1069469e08284ed0a42128c3f88ecf1f9112a627b84a8a34b1c0c19c8b6ea32b0c5c3e387c51eb6211c8ca51a39f1604ea868c449088e0edc86846fd89261bf28d0c455075a109a8cfc51f16db02545b647e387de1f8a8cec3ef1acd466624a83890a0e1b5c26e472d8e061cb26e4cdc9057a39bc1608db69b93)) (q (ReplayFast.packedGroup 6 0x148c099853b0ffe3b3c789410d853204d429b80cb02c6104403584eb154e0c0c1808523112a224454c8893152214ec22d91cb02661ffc40185b51d9e1f7c95181390276235c087810d07960f3c1c9877514fd0a6609a85370196058c208870722b614cc8c38a6105322a2618182ef15110a661b186e320ca3bdc14c8fca954f0c0c54d441185fa032c2088153154e493c9354aa78822054c03580cb2196284454eca1523ca283a208c06b019610445ec852306062a447b28aa6882314dc065806b09d61b9c20891cb0ee22a74198830315362a9c29186c90a7629fc3ff863524452a7638686cb8e4a45641924411882204d429b80cb02c601ac275848306062a6c55385230d9214ec3ff8f8124aa3d9c39980b70c623a9c9544411819601ac3658bd90822148c22d8a9d1eca2e945534a9d97be2a449228ff28d9714dc065806b09d61c3436591cb21d214fc40188111d620c0c2da8d67154d1b2e386915b026a14dc065816300d613ac75e8303112e2a6c55386cb1532479429186c9153e14ec91c87ff1f023d9c39980b70c62401454e8b3914fd401638684751072111c26b83b507f24a442b44ff39926042c27586c9236e49ba75ec0cb060649545534e2f817618ec7c64d258a4614ec3ff8ecf1a49326623791668bab175464c4bd997b22a6a6d3c03724c9353e1a0813c978b0d345e24d2593e627245004c998b9215a25b8c32b04ba0dda339d2230ffd01ae17e806a88232a6408592a680d713ac035853f1796032c05484110ce620bc50a4673a572283a208c0a9089a42142088ebd10ce285429883f31bae369c2499004882302a450a80a9105e283a035cb710e0e14cc692925d07763fcc0a988010b8a19cc065809f016602bc15592ab02064ae403586b30e4e426c20c8f271e8a31f41dcccbd041a3262035c4eb0dce49b495587070dc614cc08c91ab142a0a4461f8e2f0e4e4b1c88e851f07e610448308f4f1a9e04b403586af09ba1b142a783b8a23b130424c92c5004538be66c909b0e3e32aa5b8cd251fe6054c3ff80cb16e138167378e05041638ba75ec45514253a8608c911c9a4b19cc8e4870d24ba3fcc0a980cb0dce14dc692877125721c9466cc609082a10648af8cd90a3d349638686250e4e1acc8ad925d07763fcc0a98803102219cc06584eb0dce04d404f80b3015e46b40819211258e008c75e8ea11a4a2d5c2dc89b09a4b0464962806b031e131469252c78aaa159c3625211a35a02bc059809f0e1a18948ad84fb242248e415580231dda321414592c580d6497a95cc4611431497633980cb1fe6054c507924f909249b2917c62508ee10725b8cf8114022dc450e51c98e1a40e41b191c8a35b0a648d651c9816649727f9c0cb0a6e04d47e1c0a902c53c961818a9e9acf1b9c39586c90ee248ba5c6c62d0e4d297e1818a908ce70bbc065867302a60bf41818a888ce70bf4339449f8a42127a4fbc337171920f61f99277089519ce06589f28557124c792917c819714dc1b8815902aa0aac32e80cb0606260418186730d920aac0aa81590ece3df4386885710aa25ec95f883d0dd7493c4c1467382aa0564339898d0ce614dc0aa837105561974065815925562602310c53114bd185e29883f308ce375c75086210c2e3f0a339c6730a6e05541b882ab0cba032c0ac84eb146e220444187670c4a3df495f87290a3a1c3452086b31ace113422a841d14560e344178a490a423fca339c9ab055614dc0aa83710cba032c0ac92ab25710aae0aa8159239205640aa89f706060aac4c684eb258a25fc94f84611006201426d88110b6a1c34364815902aa1bac35987270c1219cc31a8976a58b05640aa89f706064b1c4c686c909d625dc1ac86350e6621347d1853f105e43ca155c98d0d9213ac4bd92c50e060d4441e82ab16de02dc2da884d12fe3e8c754853f08b2260a963c98d0d9226145e587ff1f0225dc1ac907ea58b4b0c2918980a58726347b2897aa5831f5440a49f7a0da05540ac89f7206f26ac177897893ef056496292c313564b0427580d506620bdc8a289f708be40da962c9ab05ee27f2961c159258626ac3aa870701aa102c1bc862d05ee276c41589c503d2097c6f952c382b226ac960c2f713e1001e25e810f021a001c375446387e6118c82152bf8c4a0fcc2338ea11bae3df46f28fc4a1db1e5476787eb0ffe43b421452bd8a62375c7e14d678216283409984eb1ace02fc4f74d67826e1e5476787eb0ffe14e482e85091492359c4178a2a8f7304ec12c87b90f294aee3a387490c620cc4877813b0a1a144429c902508554ae64fb82f713013f0e2b483eb1f854ade28685389fcb1ffc7f250ef8f2a3b3c3f587ff21dd416e1f9846720b54ad67db918722b648cc39292b30c3e156c24b86af0bca3aca959c7250e46187c3624f57876a20e2202c4051ead4ac62e483e49d630c0c54c4c1188c23042423ceb1108d4abe22c8bfaa55b0ed426e4bc785de2f1a46ac52311a948be9178722a5571c1c3a88f7ca5532a7405f8a7e9e2729fc1a681390276042405f8f1315392e964228ba4a54f30147f58bd6a1d3118422f8bf89d631f1418c4c1188aa3042449c893112e13ac3a8870708b647948748a9f0ffe23a43f48eb1153a0bbc3cb8a890c62491a952c5871e114a8e1a68a7e8d972a9c3658a8894c30c0c1808a60a543) (ReplayFast.packedGroup 6 0x31763ca90ef0fd612c42164c3f802e00740674bdf9e8245125a0c4e1187d127e270849e960b1b7c8184a9189c64262520c0d9226923a6582911e8f531a043d446058c0a42ca425c5311fd901a603a80688dc30fd430344b789f212da365c39b0a5112de3b186bf1f7904de0998f811d9e1c0c8c94129825212dc37084b725561c34094815502a6001c50d8a51026e188405989d704d60cbc1488ca2826f04a425b8153000e4aac3868a3f026e27fc3718119152104de29982ab148e2f2c3ff92ab14a2044409b89ec896f001c094815302aa23a4256870d1682212c31086cb148202cc1488bb70a422f2c3ff84b7247a276225bcf811d9e14c41a285270c6220f45ef80b7238e12da5dbc9e713a2099491d4a4193d602cc4ea8291065e097465146cb943a286450a89df17960d64365484b800e04a40a9815511d212b43868b4118ba33644258a4114722edc4f28bcb0d9718d4365484b8252054c386800702aa23a45a084ad18ba336409a80d30cae212c5e580b30ffe0a445de89d913de09ac05f86371a712ef61a286330a4d212e5248bbd1096279a66cca53147a29144f58c11868a2f2c31e86ca89a71c348ad84cd09a61b6436a851f230e3a3c1fa8c1098bb12b43868b41143a286450a8a130c662f2c3ff924b0a4d23a6386853710fe23a451f85310c4207ac15584970ee23edc6b686c491d3295450d834511d21ffc293863d13d923a65e58a4724f223a46c08a28986f0a7c84b46e18a66461c386915b0dae1d3c7db87250d723a3c7af906a8dbb14cc8c3870d22b6133436e86e11d1e1c9439e832501661792155c70d055507ae1f9870d22b607aa30bc5a71ea107ae312846703d6185c393858b257930467ae8726883b044420e4bbd868a2ef25dbc34506822eda5efc621099620f47d080b7089a3e3c29e4bd9817e27b25e6c64b020d2f1e27082bb057a3fba530ce8714c12e960e88292972b12d4259909296770d147dd4b39827604f428984b6867b0cf41a08b94954f32049268bcc953b0ec41f04a9b817e4aea431c10510c504a6054812895230d8c81c83251d720b92094c1290a6e04d483681628e670a6c81641298a6e04d409483711f851b2e3ff85279d9e3e0439887330a26463a0bac3450f961f342938f811f4642a425b41298a6e04d47e1812914be2a440ac80b3015e2a6c44684af02ea2632257c35b0e1a1d8c36541758e1a1d8c8ad8fb70e4a1ae4830861b095e33640ba8a9d08c2215c4b9897f1d1e40b42818a9f8db21bea54ecac520e62a3254dc31515230564003898a94c31ffc29e482f8e1a1d8c85f43158ec60c52407c5cd0df5101615f8d76825302a45308537026a058c0598129080a2232257cc89190e3c9a202c0af0166001c257840505760b0c15f880f0ec636f2407d0610ec639d2202c405101e0ae43b18d54880b02bc059906121361014407c7631aed12be2578105148d12be4078c5d095e35dc6a58c6306fe357c38682151e4e35c2257c2bd0572354c6aa837f0e3e351c10b84ae901f418484d8ea2880b0af46bd8d7d042e0dfc6b14129826a14dc0b180b3015e2a7441781290a52101420d880f0576049c15f8cf11b7a01fc042837f0dde486a407c4af152235dc6a5837d06fe357c10a880e95230ae454882171aaa0dfc6a344af9aa20ae46b84129826a14dc0b180b3015e2a74249809f02520aec15f84ae825302cc0578a9b153a124c24d84ed0216001c0948c5d0f1a200c29f88e9204228fa54ed06125023bb2257cc791b7a3a5c1be839f8e1a0c92094c2ff0252016454e86b3057a0b04257839f1a952a764178a9d1aee35d41bf90611abe3d3c6a582150f1d2a7641782b9153a12bc6a9839f873e3bb254ed0611aaa0dfc6a38f4f042e1e3a54dca9b05760b0c15f8a9d1b6e41847374a9d857e0aec84d8cab0e3e36f254dca9b1ae20af415c8d7b20c2354254dc493213631743868f26826f1fa476780bf026e144461b4a91a0c20aec15c8d5506fa0dfc4074a7f85363be2407d06105fe0e043c786ef101d29860548537026a058c52fc70d218923a622a8a47105e28a214fc499092e0a7a44ad1f71ccd212e31a80bf08b22254425884d0fd63d6c80f48958e621ccc28984bd097241e2449c0bf1a9d22463868b408853409421447e78996112a3bac459017e18dc877813c8e0b1c146088c008e0b118495745d386b218d46498731109a16d67d18f5b20aa14347e444a389da042c1ab86d321b6324c2868b3a883b1b4c59d440589f23ea21f6c5dd07c90e4e814884c862f162c20e430188ce28fa14cc3591b5107ae38b8645020d04e600c801f0712033c222410f8ba61bd2086c10b0279041e29883f308ce49dc7d040b98e0e456c29991870ea223a495a400785fa01ac065800702a602e40838119249e498205cc0cb00d610440038153017213ac6928bc6817302e493581079422493c54e40b98e0e456c299918709d6124c86588e90a3e472c1f68a110a46117c29d87e70809001e03580cb09d614dc09a81630532043452f810f154e148c29d88010b8a0c0c54f86b70946127c083838d1122225427585230a76200c40887ff0f863b3c0998a6105760aa485891cb14fe0d3409c813b06260c5c05c81eb0e0a001a087caa71d624794792410d8532032c208806b09d6124c08684f715121b8c1818a9b1522)))) (q (q (ReplayFast.packedGroup 6 0x281426f875f0bba1c34392908f1dfe01cc952429593f2290c0358a2f08be148c14a84ed130a0a760a3853d20e2268214ac06b145e117c36985230a721ffc7c0842d13cd01ae269806b1bde2852035c06b09a6392c50a406b816601ac2698291016601ac2698295053a291450a89d104d60cbc2838e311946329417486ed0dde1c7c4fc8e291c56046432f866b09ba38b471384370b4a3ad214ac507053a29240358a4509a6285405989d1052a3a8c3938a050dfe1c2c38483390c521be4363872f109e1f3c8e24629942a21d4439902d05f226e214ac1571486141c05989d100d629142698a1504d60a74524887510e61824314859f0e3619e474786d50d620a540a389a1068a04a4502870306564a1233cca430a0e1b6437c85af0b9a288c27484610cf220cc7d1929e8b3f1c8c37a86f70b3e3f12269c155130a134c14e8a49176e28141a8847a976f052c4d0815d0252290a269c29d1492134c523814b13423fcc3dcc15d1485134e0358a45053a29240ae8a4309da2edc51184d3140a1c0c3dc87ff0a7e116451c84630c621cc46a3c84d0b6a11ea269c5030ec621d4439870d1f6e46242698d6d0d72186c4078568976f01ac522829d14924a7c3ff87b9140a052c09489a08f7304dc23dc14b134101ae05989d1053a2924312847b23122814381806b142a052c0aa89a1130a0d440998fc90f221f148ea89e680d721cc23d8d7b147218948c48a05053a29246dd833914861ee40a389a100d60fdc7ce8a4708aa27e46b18a228f7326143dc82f113f11ee623d8dbb148626141848a4709da21cc6bd8a390db61ee44268fa30a7e115466c8a228f730a74524862508f6462450283390e0621cc6bd8a391b52279a23dc7670ebe1d945238a4300d611ec4d046dd9ce236f41078e0688f7051c23d898488171ffc7c0892113cd0fde6a381370ffd0a7643a88730e0e102c523874f1a9e42fc4e889e70dba28140f483f721fa0a7450a825d0816291c3a78dea8dbb102c523874f053a28543838533255646245228291176e3c9a205c29d142a279c1fb85331e3227e485990dd08161b7495583631d4e29141488bb68dbb26844f38a1513a209743188a0521fa07a409986dd1f96192c3dc8a389f97279c50a89d104ba37ae1488df28dbb1d4439f82911bd5102e4f38a1521ba274412e85331f960d9c0908291028a102c5b98ea70dba37aa86ec873066a0d045028807134142ce14e8a150e0e18b439287531486001c4d081470612261278cc29d05e6285236ec1e91409102e653873f19690a764f383f70e0e41b47cf89ab081627e431689d121fa0a741778a46853b27e450286b9053a37d21fbc87510e60fdc38387550dba2d3630d872487ef0fdc50a8f19169942a617989f8969b1c1c29988eb099a147a1fbc87510e60fd436e92ab07ed1b7638387551ada2b4447543f7942a1b741fb8a048dbb1c1c36e8f190e8d0fde50a83f31472279c522863707ee0fd4383830d04062d3431687251e331d3c6f7c2fd148d2d365228a1513ce09944e8829103d237ba23dc30914290c5e23d86250eca1c943948b4d0a3a0c5a3dcc0bf0f7136ee0ab8dbb1309392e17d89849b77057417d8a149b570d142938fc69ad30d0c4f340b18afa1bd2050c0a10162008a1d3cf19104d0b262d18f04858f125424b85190a36455a15bc9b900ba288a15ac581074d0ace102862e83e717bc0f942b188422792157c59703421eea005c01300160202156c2af05660ad416382ad1ad10abe15882af1b760adc6d242af855e0b246d542b19a92352c1588d52856b0acc6b282b51ae90ace16582c50566392a850c663225d35be330912e805b00b4015802f1add00b66a5802d1b61407e014901f00c142663d687b5212f062c00281f0a12702fc088813ca0ff012486448d7817e0d0409d88d723793c8e1078f229b5b42845034d55a0fe424c6aa82af1b59424e16282ad1ad541fe6de8d770566393283ccd1b078e397a839c01f002202d2832c01d001e02d281cc58b202d40c628184ff091d40a61fc844aa04b27ac13689dea043005400d80d0a03f44fc0b250059e023c2c2c183e69ff3490c130826716cd37de2b883c700ca37dc1ca4fef82da4a0c78543138f8a0c4a7f6c6af053904fe0998111069204fa7e5c7070ea23d327e1c56d0b2a0f2433585be9f7715c44048faf872a1f543d348ed8e263ebc5b98324823f4374476811f02893eb60d491128c07180c1004fa99f5236ac15c8e4a9f530a941538dba9beb07a419682971be93e867d08f8323493e86275853e88571fa47c0842a821f1b6436a85691eba043a7c7c64b0e0e45427b3c4ff0a8d3d7e2fd85f706493d562218447076e033a7a8c5070ded3d3e01981809e83010c11d818a8107012c0e580829e5b1c1c3a9872290870dc417e8a8e8a23180c0fe4427905a20cc3f48fa30a7a14fc28484b1084d10b61a1907e885710b421584b91ff112f609e813b097612f42888513085e210c39a4f258e261d1a789c3c70729196618d86589df3088c144439387261b0277bc6d70eae40fa75ec3251d6317ec7964ea78e1a3d5274dc76723e135f6099833702752ce61a28b389af7460c95f4d6782321b6c8d54d638bba3e9a6a7cf931d35351e09987031f5a14fa692c32906ed2ce67c08ecf167133663af8f84896b04f409d84b5256d) (q (ReplayFast.packedGroup 6 0x53c87c88c1021204cc1a4893b0b6d251e84082ed113a254c29084e121b6053c460493ba302255c22f8461128e24ec23c887085070a0c0cc50b58db642d286bc38705da43168be889ca16b14d409091b28197032c0a588c0a167146c28b84dc9eeb13a47ba4ed98bda15dc3068ed91f2142b619b8bf6a15313fc3ac86f2a12f050c9125091843633ea847c22922dd3e0e3818b6f1f0643c25b4cb6921030e1c2944b6989f22da2838c1dd21020792835c265166141a60ae810302ae056c17d8974a0cf0bec08150638eca3eca824c6db209140f636d903ca0af2f247bd504989fe1dac81e4fc7826e3f1a598cb310e613ca67948f909fef43848304ff382de05b40ef4ff18286034a7e6c9cd08b6272a7e5c3df091d3efe0468f549ef3074c5b24a458db2171c37d46d58db21b5435590690d511fbe803845309761fba314c029148902e631480b89b9f0d4c8494d379b9e34dc1238de896d314a435f8de516d12e0638390d895d304145744b7b96f611545c04b7b96f611445bb4ed1807e0f1c03090bb0b85030612380431da203043c587aa9edf17d433f862e87af105c1eb4eb58a3e1c1c75a4f5b8b02405a7a6c127004a018a791c5951e453d1e2c985bf10263c0c12488089e8716540d98f238b7e42447684f19840a37aa789c80d0c81392e27d8fa48c1706cc30545c19e0620643c3910f0b820bdc031460b8b2a0f1c01485751f76202430590d69c8b00dc706c20502f537be102883e9bd7160c0c14dbb840a00cc0bd4d99840a07ea6bdc1d11f7d35b607b82909ad314bc29987709ac71a447a34cfb806633ea6a3c035209d3366317870b1d0910462088a36963f15dc7698f22882333642088b1e9a03189c8c44cd9829228da208c41102b630ea652c32b23a52f261a28526874746c41d14bb78a061b6c8314b978af60e5c5c7d05702c92dc602780d095d32ba454847678ece42d25b3c4fb025d10ae31e842b20b9134e29084d295e718b48c44ae98fe21fa43cb4a8d8dae402a523c5e3148d29261ac813a91ab0d0c46a49fd94922a340a989fc9493292417d8bc88bff17fc1fe4a4982b227f2523c50307d129162b88f1294871c4c1b28324904f165c2f88249212d152e7818ee51da2152c41343d589a2131426c84cb0b42076c1ea85e8947338341e38d00832f065c8989240945f189c3af918894470d945a14a15800e1392502ce731c0e09246f0483d8a6220f24fcd0f9126d27de19a8b7093cf1ce428f483b84ca27b2134c83b020626c41348a1893a30bf417489fe866727dc1998af3066a2b9a199c33306762ba243ac5330e6e3a1443a851e937314cc72249a1972e2bac1a48b8e930b046408a836890eb17f421983fc90e71a7c14847b98f722d9a3e3c31f0bc91ee60ad89c28f273d8c28890fd0e8d179e2f485e70db63d0a3c6c78d215e42b46f4478d9b3236dc1058d8a8e2313e42cf470f9b7a068c6f041618d0a0582376d205004519e63229042895f141c831447b8286451a205c027221e3ca4741435f847a1902035c073148e01ac50a814b1342001c3dc42b788be14f2039c06b142a19e415b89f91b76290c0358a1500e63d84524814b0946268215bc06b142a12bc039429d83a22d7a14ac70302660d448ca407380e60a7414a82b714090d362da884d12410ade0358a15135629144f3806b142a29243dc834f130a01ac50a8d4712410a760358a1508f6279c14e8295140a102c0358a1506be2924381834d0266417c511876d0db621d443986ed13a2189c13f87290d7a01cc4c2810b09e245143c887930f8a1e347bc8059056e46340c885df1eba3f1437d86a30d56431427f8645090d1bb60358a1506be2924381834d026647543e38f5b228a19e60aa89848817279c502834d026601ac50a8295053a26ac52487030816261474d89d123aa1f1c7ad914488171db436d81191ea241ac81f82e505c2171c0cc80151db90a76523829d13420a54502840b00e62612205c10b08163fac524440b80d626ac50a429d80d6052c50a429580e627e41768984827f3f3433f88ea80e701ac0aa8a1480d71bb4035813f00e6292209fc13f148e01ac4fc8679053904fe854806b9bde01ac3ff8ecf052a2924383874f16861de409f8f4d066228144c2914513410a566b4870f0dda0a542058a0480d71c3c3768a430a7613ac52386db09d2288c66c8a450a7a117c035470f8dda290c291806a8deb41241bb46ed85f6055c4c2406b80d628ba358c05503310586388870f22a104fe09f8679142904fe09f89ab13f104fe0a789a122ee419c2bf8f61140a1d6c43a88730dae23ac7c986b902c218c48288a4513ce290c51c8459017e317409f4679828e268433c82e913f119e633c8779140919e6283887510e60ca409987070e9e3dbc8198f930d721af44f38a4520a2468c51c46299f263eda215c42b0ffd102e52184d3148e01ac0398a2f0c52291422f840b0a7918a636d875f05f60be44c2903f1371134e2758ff123490a560358a2f1486148c17d8985028e268414a8a4513ce05d43868629065e134a314c37704ba134e17e89d1148e189c3af872482eb1f2c0ba8e9d1f0212cc7fb429580d628bc291845f0a7a1ffc293863513cd01ce52189f9052a2914039829d85e22612039c9f900d628bc2918147053a26848f7845b05fa3e7486d8a23148e) (ReplayFast.packedGroup 6 0x304444148a7882221aa44fc28310d702a4084886490bb02fc52446738da622ec4648479067e18cc339905c8fe7042449187f30506232a07fc0ff1d011fce3f9887f0212248c0ad812912cd1fce43f8153129e032c084892310fe130c4b388a909da05640a491f5126a232c3ff810b1d9e224c48044118a661c4c8bc41098fe60424208815910fd1fce3f9886b10ba104400388a302163fac4b489ab05ee242a42ec85d0822056442c486b82aa104242ec14b0823227c20845b788b221ea240c5051371104608485b70822259c065885d12c22f2c3ff8f8122f625bc38183391b522402208c10908223b84240887e90bb0e1c284d17d05f622a2208c5b70212032c208885d10d6227c4b3894309d2142494f489f85fa16da435c94112d6259422a8fa122f625b2284c7ff1f0214248bd896e90bb16dc0ad81570212215c184887e882310443f9c15b021221fc23ec53709c910462db8109019610444a1893f09d645ec4a291a5109a3e8c8fa893908fa21aa208c7f30822032c29183ef08aa16dc084885d113e229c0a488ca914f04cc46b8900913f05240a98a150612221242ec5b702120bf443f441181961fcc2db8109082221bc06581090b6e1fcc20880cb08aa13a42db80b310ba14fc40587cf13ee218244ece071c62082c738441188aa13a423e894f1e663e048d2917b082121c619a8ca48fe70424363472d892a0e2427d89b88d8f13944b345b790d216dc0ad89308b6f042449a81490993001c45d434d89c21fca0a8c0cb0ac6157432e86330ca2122c740411592be233c49e4109821205441a688830992045442b80cb0b6e21dc27686c710f6116429f87ff1d9e47cc43046c78dae1d6c2768f8510c221ac8f980bf06eb0eb422a90ec869b0564084c151021221a449b834d08fa080a1a6c109069a249c08a889701960e1c4948529206a24b43188ae8869b233c101d0df20690546084815110d2080c0a488ba84fb1ffc8fa4203822a04240a88897099209f4498415182a2080c0a588b0862314941ba42038406054426488fd04fb0d4409984ed1f923b3c3cc87ff109e032c44e88708407054408a888e82a30d34395855d0ac6196c186801f0406032c31e834f0032054406b86c704fa350c69a83791a7e34e418882311a760b5c697427d8ac60c3400f8203017e09f4705837d1c3d09f60f48247046a22bc13e8e351ba60b5c71683111c411b1e2b1801f0406157400c819d06de350c6f382471c150d361a685b7829621621a6c4c910ee045442b834f02660d3408585b6822b055408a810910d1045626481090196056408a4479870e14a446142eb838206bc6ea4115870e24c4294892d0a420454493807708f233ac8cb89291266178c1f788d90e5a27e408c82eb1209045649883870a5224b4290889f1d9e3e0408a86c71175045628390b5022a24141a589f8913f24c422a90f512591b1e4e48f65120a04644fc44c9821205740ad886882130bec08484c902b6215a264c1570213042417d88a309920c3436382e912151b1e28383710ace125401083891372229a264c10905f6051c0a688a28213032c48c889f0a0e0e1c008849500420e2400f8019021214a44618bcb0ffe3e0426488c90a1223344dc82e91165142619c889c89930dc4186875f0992233438183390e5e1b1c81f82f911591326283849507121b5c4dc91fc8213032c48c889f0a0e0dc41868387092a0e2448484c90dae43e44dc81091ed21e5476787eb0ffe2f2c284853d0a5247f44604509870e1424291917d00d6252481a84790c62468449e4909866e032c1fb8f6508b246042908908899304cc19b853706e20c341c38567004214a426488a78db60a84750489f85f62464442833701960e1c453852907ee227c45584e10dae1d3c3838a9b111d24668bd82fb01960e1c29481471156227c3818339114e41743ff8f811b52223a453c0cb08b24604453490f822a43e2484c3870a52257a2dbc3870a5221ec03591810b6d23e627f876b1f65233e241908290e30e1c2948bcb10e214fa1e6c3ad08aa3dd41e68571060a1fe2460c45912bd227638186330e6121c68c0895e899325a44b18fe7121d0dd61c3852912b90d261b38b4285071c3414140cb8692227406582fb12550d261a4815712a90d261a48959028e001c46043498692051c4604349870e45f44a9893b20ba1ffc767917b12b63e04065892b119e415c484916d0692255c31a88f886931d7c7d383750d3a336a141c53522f1032e14189590692130c0658954898714bc8c3434992320d244a990d7121226ac4ad8387218a0a0c4ac86c902962cf44604349850625641a482ef12110d260108567054224644d5895b0506126c96389590d6e052c1a488c10ed244844aa43498e52426c7d44283a102254c1a489090ec626ac4ad814b11820a0c08c84c9113a1acc261891902660d448d3894689870a0c26a918685070d2448487630db6130c48c835b20fa0b94141887089871d8c1a4890918ca130c7de86b32102254c36d90d912aa052c46089ab12b604cc1a891a702aa2272632d08112a60d2448486db21b225540a588c11356256c1c38567004245b444e918712320a84099835118ca469a86cc52f09fe46ca141c55d00320a0a7a7c1d91e9d0d261a4894782ba25521a4c34905da22721a4c94712b63d8448c908112a6))) (q (q (ReplayFast.packedGroup 6 0x11ae0a180e706f211ec29882910526075c79d8d8303b633c4043808d019e01340048db318ee058c10e822b0166362c6db8ead07460f746d8863908020f0c6dc8249174d0f762988f550b3a147c2fe8f1a810f33c479d8d8306f2050c59a869d1b720a441498205033e021c06780890126362c2f8824910d5021e1bc869d052611ec63c8c771162178c1ee846b010e3abc6de48b186f21a7414888b10a8a36f2460c6db0dae0db2458c0b3091d21ae88d8ef103e121865b38162863f0c7c28f453993d20994525446f87820e0a05dd051206901ce02d846f00e611d44304073918223f423780730176240484188f508b6237205dc07311ae23cc23785b712060e2c02d8389088a230447e865d210a23dc22d8861017603348dc88b080e711bc2db8903118223f446b88f300b614c484288f70a4621ac48084eb0a721ffc7c091a500e521ae237908511ee0e1c294875f210623ec4358e7a91af056446b48dd898623da46bc14b027123562388a6c9183056c430446fa2f611ba239c019003e18ec0a380ce88df11bc2398019003e18ec0a680ce88df23fc02d838b0ac60e242ae88fd10c22304479917b0ca618ec4818443016e033423788b111ea2ce494e48c9878e3482460c15910c122ce8cd805a915f21a443d826510c1227e1e383969127023406f843b16e1223e34590b882eb0d140ba413f8ea204fa437c33313410ac612182b090b30d94476485380523eea428c0291bed0fde19b83f6870700bc1c147f38126425a3f4c75f16d11f860178b968f271b8c3c9477d8986353a1a6c523069910ae24c842a873315ec1cc41b1841606c2188c52306211c5636b90a88cf30364915467387f219e2041c033010519463a88ad882730e2c09c463ba2e2016a239c47300b518e628c8b6c8c6f089c8b7417d845a05f204bc09724b116de8b9805a8a7b45d402d44c3a306016a23cc495223907ae8c181ea88a7114c3be442b899e46a209cc13900b51096274929e873300bc1cc43cd83a644b21c8c71516090e0e2bd90c102c90a0e01c83a90836433482742038aee3a0a0d8c235011644da0d1c203034606a40d88d9e8407080c0da81bd1ba1080e6bf81c31b0904ee2288a3c826343cc4c341098aee3e4207fc5f10e61035e38387510e95032e05f8341027502f6386925080b7016c272805b000e02f414181090292219205ec05b017a0bf445d40bd821222e405e80ff00b647a4373838722fa4b1a05ec0d7019623242b181091172157420888cd0ca218cc05e40d781ae016c08488b901fe1044373811582aa1dc207fc05b0606221206bc109098622e202dc05b0212035c261886481af056c02d4073a30e23ba02dc05b0212246c039841112d101ce395805b00e6231c084891b0196158c00f855d0032461c47e80d70cb63162039c05b029a0424141891a80b701cc0a4805a8177223c47f8ceb11e9016e039842b0fe6016c05d80ff11ee032c4a684590212245c31b85b721be254405f86d70fc2411c4838331022903fe3f9842b00e6016c10180fe822b317484940ff8196114405d80ff12da16dc47f40ff819602ec07f84510a4614f43ff87e9238604545de8902822b1144291853d0ffe1fa48e188f281ff158c2ae86510196114429180bb01fe14f43ff87e92386240a07fc0cb0c66032c228876301ea3a0205dc1090196158c2ae88b9119202ec7b08651119a18cc3b180bd99ca461a05dc0210022006400f80bb116622fc06580bd0406233205ec4510ce502ee2b1855d1192032c45f8109117202ec45d865508a21f84466863308f241743ff87e9204612e446a88b08177158c2ae88c90196114408488b906b63d8432888cd0c661d8c07f838080b701cc21587f30212032c467917f022a227c02d88b9114e21bc466405b819604243f9842b00e6233c8bf8115113e056445788a7119e19741c188c109da042c46b80bb033e21442db863b0c720d14649853f0b6a1ffc4008803109a2ce459d87e50fbe474405e84250846143409886cd11ea214c47b83cd10b2016c1e583911c5d21464a891f50ffe3b3c4498902817702ec18288e2817713b41c1863b0c720d14649853f0b6a1ffc4008803109a2ce459d87e50fbe474405e80bb084a108c28681310d9a0c1446e88db10a221641e6805b1f1a0e441e548d7926e16dc47948c1914e054c45585b7111d22be4678917122a13a48fa87ff0fd2467405f88ee913f233c45788d7121213a494c889f1181242646788a7128a16dc47a48d7919e235a08ac8cf22fe04240658631115e045446bc8bf253222f208ac8cf022a24e4274917f0196158c2ae88c10e56196a460c9510dae1c4c47b875715351e5e6c08bc90ffd0456467917f0196420432e87970fd21ffc8fa905d09d204523cbc631119e1e5c60688f4915f245c48a827d89d21e5c3f4827c914f1b5c3ab8f24913f16dc47b486f8c7a22c2435c38f11e901ce3f9842b00e521663fc85710ada100a0a8c50307cd01ce039815110f516de05f863d06b2317425e4151821221943af8011003e42748c440738cba032c43784510a6e0e1c29480730406220c0a885b70ec621a22dbc45120ba1ffc3f48633204612e446a886088571fcc054886101520e1c2948073113e216443580cb017e229c4348f6114be220c2db842a914f02a444f885901960e1c2948073114e) (ReplayFast.packedGroup 6 0x1c342a1872707f61acc0f5800709d602d413d806b1796200c40882fd16ae0a7c2dc8ad283d714dc50d843d134d02560f7847b0e7a19440f787390e7e050c1bc80e7020e013429b802d08f60a44149848f012a150c1fd92250bb1041e0f7814301ce11ec1bc8107058e07ac15a8739179907ae1b581eb0ee10b1e23d83f303de0de4073814308ca0ad43448fbe820f0de4073810711f20ad2083c14306f207bc083836b0e7e40d2083c14306f2039c0b182c71ace1c340a1837901ce058c23d83f303de4704298810707a60dea083c37901ce11ec08382b4858f050c1bc80e703de0db43ab82b581660a42026c1ef08f614c41bc80e702860ad41b6873d0e7e1ce4163804d02c610ac52687570a0e123c221851907f63cda215c14306f20ad41b6804d142a2be41798b08809b11ec0f78739058e1cfc07381430a8a110c28c804c856b0ad407381432382055c806802d06f21bc43a08293011a10aa3a0c2b50eca07ba378c2b503de039c1bc8765044e0a42296c54f0aa2194a15ac14301ce07bc15a875f09dd0ad6296814306f2039c0b1811906c607bc3b88507056914b60f7814301ce01441bc847b06d614b439f87390de2058c08c86510522123c04a82e31dba08ac39346f183de050c1bc836b0e721cfc01680e7238211ec3ae854502ae0a441498095201a176611381e0812b039c93e80950a870b1c22144ef9346137e50a8a4c88f3124c28f440b8032007c06741ef83de050c0738b35081623ac205847b03de10d429884cd0e8110fe2718b2c887b01ac5268a55179610e659c87fe8817050c1bc836b03de102c0a18379005a039c1488293011a19e4113842ba4fa0782205c69723110a7e5ff8c03000e2c1a14dd0431ee20fec91241ef8286039c1bc829b00a20a7c296912503dd0a7e14d829f11d50f76282807b1ee10ab605991b0853f0a6c156836308f61d0c21f85310a3e0a7c0f742ad82860de407382ad02c611ec14d864b05261d143a1843f238214c41b4898523560f4e04684790a3d0b6650f845f14490ab623d829b0e8610fc29885470982147a14dc0e702860de423d836b0536058c2a391c109821c348c48ec10c42475a14dc14306f20db408c802d1f4e0dac07382ad05ae0a6c18e867916ce0b640f08fe11f6d0b669598292858f14c4265843d0a3d0ab60a1837905590ad6915812e855b0dac0f7c70d23123ddc193408786d2491c1b5402d828611ec1bc802d0d221a6c0434117856a32ac6a582c11ae9021e8c4836b0a5a1942028c0150036033a026c04d07f6033a026c04d00a23afc0f7402d86f2039c14981db08f6050c01684c1099e132c28c851b025e058c08b8369010e0daa08bc02d06f2039c148821d02860234067801709820a4c0ed84cf025e058c11581170b9e17641638b350755045e24b84931d4615fc362402d805a0de4073829303ae0a440a191c1055a058c08b82d906da1dc40598849236242ac15a411786f2039c149814302c6045c90e42d982860de407382ad02c60a4c0ed82d91d5a013490e42d986f2039c14882d90e260f4c10e832687a70b64389837901ce0a4405982ad08f614c48cf80e706f20a44059848f0286058c1b1829303b640bc23d844307f6033c11580151e563a8a16cc2d90286039c1bc8293055a058c0ed898516ce0da492f84df08f602dc04682910166123c1158f550a3a1c9c35983d3146226740038a3487a70f4c291853b00d61ffc1a68ecf1406266c6be8a0e87a7293450a8b13164613bc59242d986f2039c148847b0a621d0c059919e855b0ab42a185410286039c0468379052211ec1ee822b0a3a1c9215accab05720af46a942ad8286039c04680cf009a014400c801706f20a4c0eb829108f614c426e85a10a5a08740f7836d05b23acc2bf82ac83df14c426e873d0fda10d42a34087810e2cd41e9408788861514923402d805a11ec073814303de3efc15a814306f2021c186836b005a11ec29887430a3d0f4e39f854683df0ad4043830d005a0de4073829108f614c40a18439011a02cc067804d03dd0ad61bc8143010e0c341b48f3b0855021e458837901ce0a4c0ed819f0522081479d8087056a323464a88d718990ad60438631005a0de4073829108f614c40a1808d019e3d54028804d0166147c38681ef86d20dac37187ed07a615042474087810e039c0a1808d005a11ec15a8b3507ba0afc631402d9162021c1bc80e70526076c0cf8291040a3cec23d85310286146428e843507f610f421f80cf001200f4026840b005a0c340f782b5857e35ca0f7c5ed056a33e467e81ef049249d43d942b58aee009c7c8879b0f423c0c7728785056a209c6ad812700bd0ad615f8d56805b18241bc829303ae076c0cf8291040a0da41b582cd0dc6491c26e85430de2058c5b38ead0e4e0ad4748802d0b22080c3cd8f03031a377c6ed8cf90cc23b62205c3790526076c0cf8291040a2374186836906d60b34371924709ba150c0b18b671d5a0ad41158ddd1a2e39b472d85970af6102a46ec205045638046ee8d171cda235e2f8824903de3bc488d41ef849207ba458c37901ce0874148486b854e3922296ce9f06d111ae0c38ef10a59021e1bc80e70526075c148822b1b6e08746c5814308f614c479d8d8303b633c4043808d08d636cc63b81570166352c1ee81270c7236e412486611509)) (q (ReplayFast.packedGroup 6 0x24cc72a4cab93620174507476d8eda40f2652c5df2111135e7c0892113bd11b623684d723f12f0613f876d0701235e37288d6823b04748fc4b71932609944d24b2997822dc459447459ce61d146a04bed839a1a925cdcb9b017e2fb264ec077216d3256312908b08c6410439340cd80b6033449d863a991b09744d64c6f8be201042cb824903164a6c31f427984f23e62635c07b071a4072632c9e904c226ea62fc4370ca931761b48e5498b3087c1924ba796ce294a216c42d1eb22e9a626c261204902e63a880b8989720ec50d435f8b2e0d7a608c2fd24d523f64a990d0913f15b447e488f8ae2227a075c0eb111d2f363328bcc91ef06cc7e147f3804e23da070c0e10fe50f5e01c83d68ce711b433946398a2a18e2321d0350c86191c7c7805b1eb92cd60758b34981b027466c47118d7e1c42603c1b31e8d2fd628c925a8183022c0604bcd849e312a47dc59311f50fa679083e889af135c36f8fdc9573108412a81068c8b25ac4d340cb89d2032a0fcc64503f22ae22dbc5310dca4ab209fc13f0d2e16da5c0c751170126861c4838b13412f1619b8f8a97630bec5654b8b83d22e2a5d3c34324e12db602d847512a52bee5b68b3895e32bec19f833b15e12e5e1a092728727117c1c94b8f871e397a0fbc1f903ee15a401186e522452e1618c82370e612dfe1a0825d0de92dee28290ea96f30d147e34b7186860d145774ae786862b9a032c5c3217601922eec5dd1dfd2db61218bc895cf0dc419f8c8115cd2da681484888cef113433b46b189ba16a43584b6784ca27ba5b1c7ef12ed2d5e7778bca8bd316042f44b3ba1660c9a598c2650de92bee57d834315cd1fbe31a834320d51d263a483310fdd1d764f689a714a21d7492480d3147e02fc6a0483b90762942596c9ed04ba275a58cca0b066a27b23a6c6e30e260d8c3a64a8b91d61874568495f92be08ba458d231045d0dd61748a8a819702fc1ba80ca802f0e2c458400f802e05bc007816d1d56077c143807e8e43362435e8720960b09b44dd4ae988aa2ac256cc33b194d1fbe05f87ee95a71c0c5984ac784ca114a55cc3f90c0d29b628e87229493292471883791ca929261be8a4894bf1b6c7a84a4986fe388a189c9c903d20c4c3c849f98c5a483a4f3d15912a92686225805a92cb25940ac806a92db0d6431a852692cb259460346d58bbe1b524b5c63504ca36aa4b2c46505f62ae24b1c097063d0e665c7839892c319247ab495f806e06020dfcd1b1b7a06fc735481192be0a94408495f9c9a0aec6b5495b8512418439449598082165485e495780523b4249dc38b1275255690189551d8638c24aad09f0412368a4a9c3890716110c02d478d8f1a254c4aa8209042e364a4aacda10422361a4a9c78d215e086469946039e8a180c392494f8e1a144221fc525087d253641585110e49252638486bb0e45251e5bd8b8516fe116c5bc493b871224ec02d493392662fd4577834f1651250e28e8dd71f89250611d8dcc927711d4222410f8a0e29147ae810f1ea124e6019828892672fd4580491989f62462423c70303d20d3c4239076923320fc48c492b8066072c0bd49199fee3e9248bc5f50cf63cd22e3c5c71eb908067f1820084b316340c141e7816e079c12c49158b5244b2484c70d1719241e5a48ad706b22d8a481c9bd08be26d2480c459017e317247fcf9311fd21be383874f0e490d1e3eb861086670ccc4378901068e0d4c57e4901978a2bd247fc5030dae1d5c7e946d58eda414c14286d50df50346024843b01ca034247ec65f225d23ee32f8fd681a3024c06848f991f20d0c1a28aec91f32ec41a08b188e9b1d3434487488b57017c2d5911a91ef15cc0df8e8291eb153c89e48f381ba4322477c1cd210d23b60208809079200943d247af841608d43d781b089e72b1c27984e109ce2b2a46ec595074d235e0c882e491630e2402d853d0816192c2254853801a0202411c2551bc120461548d768fdb1be47a781168e8b40ec6f04743848e093c6ef46f1847a1bc23a0c24304e51ce66358cdf093a3352374c23d0e7110f60d6843c847308e47d641a383be068c3c740358926132c26092a5074200d41f4456f8b2615bc0e186e91e291cf60e5912c8e7306a416786f18b2e062234ac18705e2017a328c237221517663ec88231032391c2df45b9820a01aa2c5d2c10b7d150e070920c88f7325415d8c5e88cb054c035443d8b2a3d02215c573034e16542df43fb8cca16fa1e9c68321710dee11e928e858f0f1c429429f807e018214dc031092a1264046928683df07bc641821118dd07be10c820d193907ae260920a820f165c8828095a5361902026c421220a1eac3c580c2805b07bc23d837901ce013401684630d120ad2016c47b009a00b40a180e706f202540b18679237d025623d804d075e07bc016814301ce4704298837902ae141404a84350d3e3aec14f807b07ce041c37e90b31e124a942c58726820f230475740958a0a0f741bd829a809b07bc0a18379009a1ce4386836a809b039c0f78107009a14dc1fd814306f211ec2988163012a230428381eb2382147c26582c706d60db42a1837b22b60f4a1fdc69f091d0b1e39f875723b90a7e267811913ce0db20f5c5310a323ce204ac14301ce47040838379009a14dc0b191b103de11ec05b809506d61dc434f86950d12) (ReplayFast.packedGroup 6 0x95e4f480bf09be28ec32588a6802f06541b680170e26456c05c422384b60a140aa8a491642088c12b874d20be241c175835907410bae52d830b164d095e4d1835906a62f547b08306844718e45a440838106003c053845c835f3024609838f17fd020e041800e81c3292c5828a168107020c0708e310a72285a070c08301c2065672a8195035e3d8c5949236835f48fc6408295151a306a0cacaef16122ca419d8f6315f10386041829302c6268c26f8a4b118212bc247816b1ccd020e22e8155010638c44d184df1ec206541c0835b035e35044f487451c0e038478e8223231106be71881af04761d141218de11c0e185c73941af97260bb454141959642140c0ca8d412382150c68d838106b62e7c17589ba832b38c41c08ccb199e0d6c0ca8de1047606a45a4408382aa020c22e8ccf04b609dc5248b21075e095c8e085431a360d7448381af038e378479d8e6a84af0de412d8a4908ba09dc0aa8d4108f2241c31c824b04ae381c739821b19bd18e617f8a8288f33d8c38981971bc209441688b9286bb47ac1ae8713098e2cd431c8479233111766658ccf2005003e007814d001e052422e46d5840a02d2366c1431ca91176007814b028e285c17d8986860b051c0a58a1713f60bc44c3428197662eac1c78bb884f341e47354261984630a422e8c3482d728c422e82d881ff117451840839496122c73380671461003e13c800f01fe055c0ad8c5d04c205ac140830520920bec4bd898d12e6020c5bc430581fe3174130816b05020dac72a8345068213945e1428188fe056c0ab8ac7209232aa0b5c15b02ae11fc0b58aa484c3317407f847f02b6055c32e924901a635040b0816b04c241240428d1b0dd6017405f8305136d01764f0805d1359098650a875c82d725c46979049010a346c4cd805d131d05864cc89df017e284a07fc0ff19a9020e36d8f85038206a40da808281ff05840a986cd01fe05ac62e826117d22a541408305169e2edc81e8be309f248845c78bee85030a1c07380f9169e350468d805d17362f8c325923484c3098471882810bbe414c7f986428da32aec9508aae85030bec94b8a6284c3096c1408afd0f26042c7038a8303d229da0b5cbdb18ba48cc3c9816b1c0d03fe66a8b1b16022c2462e8aef01fe0a04718826115ae2edc81e9053162613e482587208d9b05840a986cd052a28545d846cd82c2054c5848b270612296a0b0c4ef19aa058c6678ef7142e31746b3916d1f4e31940b08e3087431394622430789ca2f4a14ac4e5183105ae5d181e9020503fe5778d3915c1003e0078279060e0e840ae86e70cba24cc72a836f20be05540ac8a4906f222840cf90530eda177c35984f91cd6488472f8a311a6604cc2b883850a020a5409b870302d61fc436a9019167a1e443cc86cd0da21f1442787f901fe0c6236acaaf087e2b0a280cc41071e30ba1d0c15d24010c1e0ae800f12660e84183813302aa29245658a15228a31145df87910f321c0c3e2884f17090e8659381550606296a007c15d04f214040ac801702aa20dc7c784871642177c142800f0daa366c27c83a100d6397c512838f14612c860428d1b130e289402e89ba9143021468d81c1137520de36b8f848e432e3c591450182ba14022d2c9e3017e28b2280c279246613945c542798a02169413c8b2102b6228441b87211a4233aa390c15b0e422c9617d89888e433cb435c82fb0dae13fc3838721206a056c4c0885710aa25ec828813313061d244bb4837914220dc0ad8a1d14020d446754837914213fc0ad87070dae3cb439086b9106e042c50c8b43066228444338a0110d2277c05d8133200e284a450cb2505f62282592c15b13312c8628085a504f22b1c0ad82fb11892bf60998bc4958f056c55fc4e514352a965868afd06d62bac1a78e54925f139455248c589ca262a450c15b12e109e613c8cd48c0b2ffc60486bf20962e3c6094453820a139c852427984f21c1c43787230c121ae435e84530c0a228417d8bda9143042c09982fb16860cc46048c17125e24c45d180bb200e303a302c6bd0d7240d455088a311422aec5649051157e2a0c05f8ac688a721bc38387230d7a40d42fa862f0d7218246658ccf1612231c4628b2516363a3482885a716422bbc3028de104ca381c123845284f3335413c8acb02160c1c0998a151832310c19b8f8b04ca2efa183c4e517e509e638387250e4616140b18b09164a2c9c62e924720360c1c577827915ad16960ae85a50a02056462fc9331346292c4c38a4f140e45143cc884f124227a22d2c15d0b491d161188235046e1d12302c6050a3d16964d58f9f1fda39340ac8dac8a03055c280815519a914060aa87071a6a14042a387251996317492389b90b4a317a62ec33318b934d60aa8d350a0e40d45a186d70e0e332c66787250e46362435c901b130a0da487c84dd1ace16947464d398f26440269acd3502a6137a69ac15313452e2e4a68e0717e62e2c5df4c5f8bea317a699d22917dd34be4d3830912e1122676584891ccd34861a291389957021468d8cab12f92cae5958d21215a307a595cb0b16560ce45814d21868a0d445ee4ceb86d63952041cd1b1b7a020c6f04cdf9b7a1c3c0dd91191a352b2e2728aca99ab0dac66a4cd9840a0a42623cc470d6121ae1ac885d0c7a3ffa20ec86b1b6d0d5e1ab841c99ab))))) (q (q (q (ReplayFast.packedGroup 6 0xa22072c0e501010c1e1e08394860b00cc02490e303b2020216ec1cb222d0a06140845f23b103f607e848e850328cc2308a1e83db399c73886ab080207b2134c587202d088e1e483c31cd607b67ad8e5e81c3036c6a040bd8c5e17ec4aa408385ae378200bc3bb03b6073c1ec8e6b1bc2399c335842a801f005c0ad800e80bb100472f400f802e055c041800f00ba11fc0428d1b017a038471881c10f1e32340ab828082d7332c6678257113903860ae828a817b005c041800f017a017602e828f1c620574134405d82ae0c346658ccf040a05ac71880e11c0e462477e805d044602142448d1b0e1a22cc7db862b212a456c35785690b2207b43cd817d1b7a06dc6de81652072397a0f6cccb199e147c20f8ee5101a07b46a0919f086a39cc73382370be219a4320405d82ae0a5402e87f5029a034c6a082351359017614a927b010a017468d429586e23132070c16b1c62055c8c485571b7a05740708223195503860ab927b01c2021468d81b700bb26f4132805c85030574655422382ba1fd40a6830681c3332c66787f5029a258c5b88e5501c20d145d3416b82ba0a4a041c017001e05ac04141f3811a35020b5cccb199e05ac05e81f302ba040c7538ccb199e1f1c11141f3817a332c66781f304af023c74b41f3817a05ac7188e0703e6088e44e909b12a907ce3dc874520921394596416b84f6332c6678ea704f611fc32e830d1996333c01687c71a82381c0b58e710d2e19fc73385471ce61314210824f089227920b5c16b041e36f40ea81d703923bac68d8e6b1bc241e42b68f4282d7022c0cf87b903e6091c3d98de10f3e07440e481cf1cd636f468d856d1f21048e6f085ed020d038638992688107005c0ae81231c62003c00b814d02ae020c3fa80d31a82058493d80e1176e0c2441d40e1829a1fd40698d4102c2332c667816b0e26147c04b8327052a0bf441d4083824638c4457800f002e055c6658ccf0912020c07082570642088c27f86db0dee1bec2bf85cf07d6147c19183f90e65095e7b18489115e05340ab8ccb199e088c27f8f670db61bdc37d857f0b9e095c6a08c3f086a495a12bc57f1996333c12b851f063e1c5c1f58e070ca605bc3a188f084af14741fc915b1eb90386718815705f649ea041c489024638c40078017029a055c6658ccf01c20c14389851f0502020c111cc4b060624ba070c489001e005c0a681571996333c0b587130a3e03841404123802e05340ae82230616088c007801702ba095c6658ccf02460b748c242dfa5122c1a16ec15d0522147410e83248247057414882cd061a332c667802d1a82283c091831c8447003c00b815d0522095c7b1814d02ae088c27e87f50a8e195c0698e731a820b7472a82fb150e25c216ec2cd040a067c1868ccb199e258c703833b1e7a36f43d9879f0eee05948828e5f1bc20f4416b82df05ba2cea111c15d0522332c6678223230a147410fc325043e4622111c15d05220b341868ccb199e00b46a08223063b147c18f831d1c0e393419d82a71b790cee102819f03aa07241148d1b1bc239c401f824708d5088e0168d4105220b340cf815702460b0427f86db0df62e940eb8f5b1bc236f41118e5e82470a441028489005a048c6a082cd02ae332c667833b1dd63d6c735900f1a3607841e482df05ba399c2a0843109b90cee148819f1cbe0bac6de82231bc22e940e7827885d707540eb8278844708140b2879b1e06088a160c2fd1d8d088e0218223030d048e166819f001200f4091818f076e378402b81db03aa39ac6de8fe90f4e1e740b28e5f05823ed473a4257801e005c12b814d060a0bac185c7f5060f034c0b08d40860b0db472a8aa715ea2bac1aa8b0c85d712240078017029a055c6658ccf0e26147c17582818e260a02175c08318222a3a12bc14d02ae332c667816b0e26147c12b87f517ea258c1938843052b40cc2f187150bfe006c79542579996333c0a6816b0e26147c244825705031d2c8058433098e151a12bc489029a05ac1b8815719960382111c247043a381a0b5c37106da3954573833d15e1038642180839ece23044254017802e05240418017001e03840a58a170446052c0b542238296051c1b08a171caa3d8c111903d20a62edc27c904b1cbe0a041a18256844739547b18222835f0eec24340e1802e052c0708a1682d731947188d010515038600b8147035d020e00b800f029603840a48a170296052404183611caa3d8c09085391c620a5436d8bb705ca123c5d281cf1cce39ac68d83c902d630b214ac1470447088c1a18a8306122efa111c2fd1889038600b81490609020e14980e11c61005e007808305d6005a0d7c2fb06e9011e2cd80470315065621e8de0802f088c0ca8017052a23041838bb7207a414c81f84f92096397c36882fb035d0c1e18380f31c6234047fc430796a6054c17f8aa0852b088c14a815305f62b2a175c00f0106056411142578a0230ea111c2231c620bac0b181951346095c1b684df1182297c81f8f8518ca181212bc9a304ae3504069864b114e137a175c22320fa05544fd82ed130d088e12d8ccb199e088c0b18195005a350400b874d02320bac18384df149e285c46085071b5640fc3588822860f088c0b1801709ca2efc7d3869123110bae1118195005a35046658ccf15de1c348c48d010bca19fc703824f1ce5) (q (ReplayFast.packedGroup 6 0x28c04c80a700de399c07e8e6b0ce20f242b989591bc205bc05e83e5070e0ea42c3828309b20ec47908b2f1dfa04043578568817b03f4735805d1a3636f405180a700de09a472f80eb017a038207ec05d0146029c0378dbd1c62346c09189e70afa399c07e862f203617e473990430cd21012091c05d0146029c0378dbd1a363d6c72f89e701c3399c1118e31036e407c01f80e080df346c7188dbd036e009c06f8d4100de39ac2b980eb0b0e413c1dd8483053e406c18e878681d736f42b98d1b007e38c40db80271cbe41e414f901f0f0e25543fe91091ea639ca037cdbd1c6215f434783d70c5e406c72f85fb1ce615ec703895519163fea02ecd1b1c6236f40db80271996333c02e8e6700de39ac33883c90ae625646f0816f01d60f941c383a90b0e0a0c1d88efd129215a2075ce6b1c62346c7338dbd036e0f240f289b280df38c46de857d01d601bc102895520ca41cc04785fb242a18bc7db85c91f621abc6aa406f877615f473381b701fa240c2e8806f203602b40918e5f070e3c244a48e8d10da117c43c41239996333c1c1901f08be00fc43c887b1a823f148cf406f9cce06dc07e89030bc60eec2be85af1ce6254c3348879027628cc4ea8a512086148c112851d07f2381c2ed8efb15161c8c4a4800514a61acc035901f00dd03f61dd81b7004e197433d85e11ce61e3c1128e07046e3bec13980050f7d03ae7188e671b7a0a047ad82230cf6397c73989e70af606dc7c8901f13961e6c00282251dca1944703405d9a3638c46de853700ba39ac07583bb01fa279c3f940fd8ae606dc01387a10f461e143fe829f221235041918e7281d736f42b98d1b1c6206dc013848f0cfa39cc1348e5f20f2442440a88190f3a1e140b2829f040a02f64aa80799d62350202ecdbd1c6215f4347805d040a02f202ec3d71cbe15ec29b868f091e0eec22681b7004e18247c887e107061e6c3d0852120ba3b943c28801053e1f946a0840906460fc4739865122b2381a00bc00f030201749138e711b7a005c07585371b7a01e4733819f006203bc16d8e07041e15dc2f786ad1cbe00bc20080fd07760d1c1ca40fd8d5a397c200803101de0b6c70385ef0502290432e86851a82183c8998e7280f301e4075c1bd1cd5005e738803101de0b6c703820f0aee14dc0758e6701fa39ac33581950776005c48186a122323784215881510363a5200bc0eb1cce00c407782db1c0e083c1dd845d1cbe17bc0e7801700f6378440988150b2a3c0c3ce8123040604c400082ed031906567358e671ce200c407782db1c0e17bc7e6828104f61a8452091190742350207ec1db120619741e840eb806203bc16d8e07041e15dc2f780791cd603f41dd83d91cbe03ac0b28e730f461ff41aa40fd80f239ac01880ef05b6381c07e868b1ce6164c0918a410102350402583a71bc1048e01880ef05b6381c0e7827b1bc202d41d381f280f31a741ef80fc80bb06040078e3106ea01747a781c31cd501767188e710a6e048c733866f032a029c8a18e6b0d5607b403c8edb00ba2d6a0f6ceeb1cbe100467b41959ce238c429b81231cce19bc01892651c0e22742f78195077607b473586ab0ada0f4c48181cb1bc107b67338e311ce21ab40ec8e5f12061004353833d1689065629b81231cce0a0435581ed03b226d2091ce31006239c40788f0d1cbe15d49328e07113a048c1dd83df07d639ac6a0866d03623c8c3d98de1102e16fc2c8873c824700c407892651c0e38c4738848f090e107c1828d41024606c473586a30f6619243bb873d0329048e32e81d9228611ac3418221009639cc502812288d700c4078913a88bb10041c143d18aee1ab472f816508020ede30987a283030dd401b8181044e0edc0bdc19f02f50ede68d80f31ce218dc7358227006e0b6c05a8e07011a17bc6a083b707a23784123860b086b20fc72f43d1844e00dc05a8013039205fc2a78198876f1e3c0e483a191ba37820c0c375006e346c0078e310742067c0e281811cd50e861d0816b840a05aa1d0ce311a3639c429b83a11cd619b41e88e670d560edc1f2902709ee3dc409d80a7080b2e0c2288b86827704ec51943d19ce239ac2b68e310cda0f441dd83eb1a821ebc703808f04423b5473991091e3e1d021f5ce711cd615b4718866d006e023406f80b50442381c2f783d31bc2224c73986a32212164c11b848b1026107c78943d3846216542df87fd21310f467188e711cd619b4775907907a235041f587af0132029c7038ed50d462df21e8c0df21ca123a1d0ce311a3639c42c183a11cce19bc1db83d11a821ebc8ed8e0687a3036c0468e711c62399c3378037016a088470383d11206178c52882fd23950f4671886a70bc223bc6f0823113590ede77582231cbe10045bb80a7143d0e8671880371a3614dc1eb8e5f005203d41db83bb0742350414f877f1dca06c41e843a18a6e346c1eb8e5f0aea0f4c73983a10bda198c3b9837a876f0edc6a083eb806e123c32e87af07a3499470343b781be123c24383d30cba107c73985ed06be0e866f085a3039a3c121afc37b25360d7a1bac4051b790d7604782051996333c74b43558cbe441a19ec235046235046f081cb210d0cee0198ef8864f16241148cfa864719f485c40eb81d644646a08de1034e152c3cd8164863b1ff48848e7286173c146a04289840a) (ReplayFast.packedGroup 6 0x39cc07e8de102d608f40d681670b2617b41c2856d0cda23ec44f83c5077a2074410877b1e0620342a688170f821bc40c5863f0d9e1c042de8271067e011425f8b6e81fb03c40198e711c62012c0e58081077638340e188fa81d7005c072cf4f001d034602480e4808f17bc118908d2131005e6de8017008e1aac7388e311cce19bc10a8088802f39c471880471cce19bc0058dbd042a15dc1ff80791bc206840688e7301d6350400b8e070bde08c4307881d10423b943cf91370006080a00bc01716e503ae337823b0f7609cc7838e4681a3068410a85771ade08f440e88211e061e7c87d80010405022600580b3011101e67bc800e808f39c47188dbd042a15dc007800b07fe105c72f802f008e39ac33681b9076e080a023cdbd005e39c471882150aee16bc02e8de10342080c1c183990f361e8c2718f030ef64284739804700f2381a023c44d00b23324666808f01a2350411d80431e82011c0c38599079e1f743fb82d505a6395432c8e4c80bb012c0e9846a801f002c68d800f00ba03ac10280c11cce0ffc20d817d1cbe067c1e181011cd603f442841018052067c0e68de1008201843bf87811e061f541ca85490af2443c73a82cd059e3bcc72640fd824e35da075c05d001e38c468d80c11cce002c1ff841b045a05f472f83c301d60f9405489ca81d700a40cf81cd1bc20104030877f0f023c0c3ea837b072a39cc2a48f53031608c470340c18832002a02ece71001e38c402e8205113a3d4c739883f0181038618f81768183397c2ba8d1b00160ffc6f58e6b038a02f683c862925820d5202ece711c62002c02e8e670cde005c04486a70d56003c718800b1dce07346f08f531c0e08c405489c2811302a44ea405d9ce2003c68d8e3100160ffc20b8e5f0aea005c02e8e6b0cda071483c85d90c5101767188e7100ba39cc20b8e5f00523b9c0cf81cd1bc201047a98e070bde08c40448d41036209bc2a587b30efe1ddc34a408981be270a03cc5ef0aea1e8c3bd861080bb105c72f857507fe428440e88211e063b9476f837b0c52378473585a3039a3b9c1108e0703620c2a007cd1b0016003c7188dbd036e009c1ff84190836399c72f857b07860e0c1ca820512aa1f6c3c3829f00f1003e00583ff1c6239c46de8577042a346c01381b704061e8c3bd90a11ce6003c733866f0c1e17bc70380b31ea5003e00583ff1c6239c46de8577042a346c01381b704061e8c3bd90a11ce61e843ec879b1dca105c72f83950c520eec735800f002e01746a081b11ea6381a02ecdbd1c62085406f8b730876224c703848d1bc214dc11887b8802f02cc005400f8cba1a0c30785ed1ce5002e007801700ba022400583271b79002e6678ccb011208ac02e803101de02d40608e6b0122023416d8e07017a399c005867f050223d45b58eb4801715cc7338d411ce6199421085f1049e3a4c4148817037a164c08385bf1bc20eec0e7800a81831a442be8c0c817b0384044c05d01da0174075822d228639ac0be81cb1bc216540cf85891c6200c429b8ccb199e499405a8e070112023460682311a82197421e80430f561eb43c587c9017a399c06080c3083e11442d240bda28639ac2c48f0d017a397c73985711d263c8c20f81ae81d70174076805d01d6399c01880fd19e602d44aa808d01223f344e6845108be273c80989d481fb01740758e671b7a38c41028225013a381c0808e6b0ce206e409185f503020eec07e8e5f070e0ea42c3818d1bc205bc2d38b2f0d7615a20c6c1b9046215cc2ca842b10262054781879d0316000474140fd9c6203f411a82331a8239540a18678830300c484e828082d3192c51541239cd615cc71881b91cce39cc35482810776442440988151dca1e7432880031d0504061128e07040a1ab472f81011ce619ec0da828107761ab472f83831206117c0e980fd04623782080c669046e06d407ec1690f3a444207bc1690f363c0c77288271e7a37846a081d3148103ae6de8e310062182429b844d01e203ac73581b9020233cc05a8e0712aa022404680f71a8239cc11a867d2036123c6f283bb01f9040629b80f101d639ac0dc844d0c1208141128e0701ee39cc33e90b9091e35041dd83d9046a022c07ece5f02d21f841c1879b0a424174772880103e21f942f9840881ef03ac7358573037203dc1dd83d92212397c40a879d02d103de11b80eb1cd6199c0dc84871a8e107c72f8e931f3605a2075c68f1f9501766658ccf00ba08ac075803702fa18dc2c4819f039239ac7b78e7301ee399c33280f31ce6378401b9265016a381c502808d0be23504210810681ef08ac07b8697181a02d2075c05d0456346c6de802701d6399c07e8e6b037e0f242b9810101ba350401f80610f021e1c3ea87fd0246397c2c38f6f1ce6164c1fd41238792223c74585bf0b86164c35b8e731cea16147b741019b7a03f47358573037e03ac7338d1b004e01741158ccb199e41cc832810107ca00e42c382831fea0ec47e241018792096c29b828104d20b6433f8e5f1ce6164c2df88150faa18a4447852309c226cc142915913c2283c703824d0de903f602e822b1996333c77e8d6281d736f402e80e18d2e03842c28e75059635da070c22b1996333c77e862e80bb426c02e40bd8cfa406a037c0290ae20a7c85d910880bb38c468d8ccb199e36f401381b700ba))) (q (q (ReplayFast.packedGroup 6 0x4ac26e40c3937a0a5450c40c18236051205ed27f0a3d025e04b8d31046234b204bc23512810256019915480fb133428d874680f317b455c406f8286058a02eccc71976127463140599dca209a023c2151cd100ae1e3806e802f0eec1e18f5b1cb5003e04b851e8017165c04a911a801320943a04001801e005c0008375064e08a42c48d1b22de39ac005819f036605fc6f080092229002e007800106ea002c1938d1b07fe106c31b817d1cbe39ac0e482eb0ae200a43148de10fa61f643ed80410b2a1702000c017001e002c738802b1cd600046de8037044e05ec0008dbd044e011c0fd8d1a808f00046de822707fe011c6f0805900f2399a02cc05d1c0e0ffc20b8e5f058e091c02c8d4080f323dc40a87d50c5210d202cc0dd0d162cd40a58290808f01642d381c903323b6c01e8e5f20f218a40148e328003017470385ef07fe083c0238d1b223237840d391191bc2165402e8e07041e17bc2b683a71a820124479843b1cce19ac307881d10423c0c3cf8817040616f400082ef1fd1011e2b683ff0fe61e843d187d90ef618a43078e5f0cd6105c733402b802e003c0158de11ce218dc66f86371b7a0174703820f0aee167434280471a82152c3cd810902ca346c72f81db07b617a2023c05d1c0e18dc6de868501ba01e468d81db0062012433c804700f901e67c8879b1e0601040168e55048a0b440c3405d8c020112015c0170b3a003c342800b1996333c0e891310332015402985e70aa219541f98f8908d202cc1474017801e002c739801700560c9c68d805d1cd601e46f081b30b26346c1ff84190836399c72f90790cca15c42c5862880f3003c00b802b039205f202ec00f002e423c015c0171ce6002c6de802b1cd601746f08419083601e47338e5f0fb219941e08819085501e62b983ff0832106c7338e5f005e0c1a02ece73005639ac2c98dbd0ae6005c007800b07fe02f470384190836399c72f8665005e0f041ca87d30fb2203440c8bcd0b7e350402e81be805736f401580171ce6003c00583ff0d2203046f080bd140a106420d8e671cbe030c68d81db00f1030e2bd802f034a01041e18faf21f503062be86911ce60ffc6658ccf1e7607442d18d7b1a820eec231805b0182381c127808b0832106c7338e5f084200bc2bd83950fa61e240618d1b07aa066c7e781190bcd030e01f80c281833cfc2d181d102de15f42fd88351ffa237c7ae8390817b456400b407981de0a3a015c0170456003a00bc00f1ce2005c102802b06ba381c10791fe8057005c1028e731ce2003c00583ff1a3602f403c8e07006e18dc735856d0cbe03040bd802a818318dc7358edb082e07247338de10792301a05ecdbd1ce2005c107835d1c0d01e66678ccb04ad00ae68d80bd1cbd005e7398e710bda003c00583ff002e39ac2c9865f113e20744108ee5101a3b7c01580791a3603040708e07140a3cf43208d41083e012447940e1a12216342c78e751cbe3c3c6bb40c1806607546658ccf1dc6012c7038f3d1a82038c782920d010244ac08c85050b5101e60158e7300160ffc44f88211dbe205c40e8f03001e332c66786291cbe01e46f081b311ee20248828e67140a094c6a0840d0436038472a4079801e07241138eda805739cc00583ff113e20843cf881d1dca3c0c0078dbd0fe6346c0158e071e7a350402e8de1034e209a02ec1cf009223cc2318a408057002c1ff889f10421e7c6de805d1bc2069c101802b1aed01766de87f31a36003c0e78f4b008b087483a4017802e18dc00740179ce239cc007800b002e011468d4047829e0a4a022c1db1b7a15dc2f683ff008a381c0238de10b2e01746a0870f074d01762bb8049148211ac1dd83db1cce397c6b7802f0fae0e52023cf3b00ba35047338f3d1da635ba022cccb199e087412b40179b7a15dc739800f0016005c70380451bc2281402081a50b2e3ca40c5404587fe3cec6a08b1f1e79005e2bb800f1996333c10e80171bc206947c8879b1e0644147978d411caa2e240704017801e08740e881bb0f1d003e0238e67018239ac03c8045002e003c0058e310ce20ffc20d817d1cbe067c0e585710782378407e85951c0e16fc19e80e59026205478187d5031600041ca40c181ca01e600b89e71b7a38c40608e6b0372011c733801700160ffc03c40c19b7a005c02285f5008e002c2ce867b018208144aa8b73082a3d140b8870d0caa1c8c75484451d220e247ae40c18016003c00b80450182381c71880891bc2068433d859d07fe332c667841b0062397c0b283830f360eec2a585b31a820364220900d0a0e245c33c86d722d503068ac8016811316741e64045802e003c02282051272279a022c0471cce38c47398669002e003c005804501ca39ac0448e070be2106c0be8e5f033e072c1e0857107a63782044c045002e0cec0074045808e399c00b8e3100160ffc6de80451cd606e403cc41b08de397a022cdbd008e399c7188e730cd201146a08079055e3782022ce311ce6005c007800b07fe01146f081a10836456472f8e0707060eec07b4045808a003a023c0c1002d01160e982c8802f05ac738801701d61aac7188e6b0cda022200bc0eb002e003c0058e711cd60ffc20b8045008e08147a9889c808f15b4718866d07fe0b746f081ad0b2a011c70380fd84423d4a022ce5f1ce239ac7188cc9199a) (ReplayFast.packedGroup 6 0x16840d181150636080208ac4fb0f1a09a425540758dca046424984fb02ca0b8c17285b70a5e14cc63681890f1e068c0ee85cf0b96174403a8c97091a045466d4189990a31c418d8f4482cb1b942d48191188e31d43c740638fa20594299853500c604c4372855d0ab6153c164811903120b84171819106d622c48d681f68313059428b80630aba15642a782c90312064416b82d9240a29fa0c4c1650d7e04c403185170e4a35a4372855f0aba156c2ac811909f60b940c485cb0baa257c18d82cf01da04ba0c4c6e502320b940b2813100c60b2489488b103c601ec15641658592124c27d811924ce0ab2031c22d0c5a189c09886e50592046427d8493044a018c72582db0749018e31686270592046427d812509261c7c03192672361018e11282050b220b346448cb71942443467282370be20b742d18c91034206241d387a70f56316c3ce87b10f0a440c0b281f1189e335c0018005074a0eec03142dd99ca13448088cdd03722d2a16dd2670a2e1c8c1688d688593046416442cb8422349a164c4fb1d91024e0498e96855345243c642a5a3962b32098c159026103fe1408a2501fe292a080c10105760a946a4427f8db23e5a13bc31709ea418a10fc51b0a2e16847e2413182ba04c416d876302aa052c10f84b7135601ac13b827f0c4e417c5e087670e520cc437f870b0d6602cc8c583230552261c50389a3026e0d3a154cbcb0ffe3e043988ca5055109de0a5815518be052c5e587ff1f0209dc4cb8993134a24844d4427797961ffc7678521064e0cf48f6421f8296055409882db0ec60bd41a3836f070209dc10f82c900d61afc2948f01022d087e4c3821f13f50b260a58bcb0ffe3e04164899705ba2652164cbcb0ffe3b3c29084e105960c9c16491ec85eb04c416d8f9f1fda1d8c408421f85ea26ea098c15d05b63d8441783150262052c517821f134626a44c9899d134a2654182839282631c34098915b05b60c540358f61105e1d8c10f8fb7231222cc51786b30d720d2c7468331060e0c8c1a78e870a4e27f431a89da869f1fc43ff8bcb08a628c2191c323149d04c60ae821f02620d5210fc70d05b61d8c83e835b043d04c616d83151ec220bc3b18d0102aa25e44c3898d02620c1453042db82ba0b6a180d1fb14110bbe7e290d485b7052c1a78a4d069e0b6c4d582ef04fe269c1ba835685df0d3c4d3834f05b626ac1ab838306620df41ad8c930b6a213452a87310c6227b41ae8a0b0532189c353830105dd0e0e16d89ab069e0d5c74d837594aa0d764f685d314a10d5e0aa898a869f13bc0aa800706060d3a17bc4fb1e0243847528e4a85b7052c17b82db13290bde16d814b134e0bdc16d835582aa0d3e0a5897085b70d3c16d815d14990d3e16d815d026a0baa16dc00713fe055409a8007069e41b44fc923305b6282a1a7c0071316128c52a434b98b20e021a3ce9b1a020dba19fc50b06ad0cf61648f6514110b267bd813705910cee8e58a50864f05549614323946e0d3451543218cd638a218ec5cf153d0c66036920686170e241c5805b081648b2038c4930e5a13ec01189b900e240ba153c503054d0c1e36c8503101d0c16291852112c90bbe52a914d14690b6e4c58a3514a2269c16d89ec85d728544d142dd869626a2139c55102f209ca16dc52308be211216cc8d311610b56205863a85a70c8437642c78c7603a416342d18b9a1be2167cedd025e005442942cb93fa436c52942c992da2772163c55d0ac6194c4a942c18a0e190c59b42af8d661fb409742a9a13648c439442a78db23f6a14ac94d12a90a3e147845915d10a3e560846115550936147845f04990a3e55e8459156d09ce311918a84070dc416041ed889e080a0d7c84303d906960d281ae8337037c0cd42718932147a080c2b9020100ae0e2802a83f31c5c0fc426f8a0a327205cc8b3017102560e5809484d3106c13441f782e207da130c1b312b1043e3af810e84a71b647b94251836623b2126c4511581092e1a2824a810f1d44383808682eb0d140ba424b86ee05d63e581751d9e3e04286850b2321091e364834f108e14347c14245979601aa118c341166108a627091268447143428587c310e108761028b2c81af0d9c5994087810e035a101c38f0a4a0eb43f141ff86722b4a0fdc537157d07ce381831883cb07944be41ed95122a3a0f2c3031435074650e81d11331047664c811c83b709745da41d3873a11b20e8c351140106fe12e8976837b0f248a087f2834f117c508412b8256069a0ddcc711df904ee09d8a4a836b106424740d981b241fa0d7cc2b185a30e42278c3c834f398468983c71cad06966108260833708b40469000832b1ae47dc40b18b0a02c20c6c1cd0319061e06d8186831b160c0b3c16711bd062e0299070830f013c0a1921c830307341ef803323c5059e2d18b5f00aa059a0bfc9eb147a18f4529417d840a07fa0bdc23d1e220dea0b5c1271ae1025e04b8d3682cf014c2f3414f8b1e00ec785827b1dd904b66dc820f1c0504ae0958e5907923442095c3c10786345207bc0f71cd1048e0918d2d048a34c2091c25104963732084ccf11a2e083c67e4107820236941548d4a82030a9c15f8d6481c7038c73140fd9bf236bc1078e5281c303846ee40f79b6a083c6ff40eb9a52083c69840e39bfa083c6d940e19b06083c6e640dd825a)) (q (ReplayFast.packedGroup 6 0x1a6040853d036a01a40a988aa80d306d41b8808100e60d0c034818516da18c429e80cd0152025a0c2c371036a016c0408073068601a42748b6d0c6214f406685310622116c3cb90a7110a1b4c8b688b4812f0e1c44d88bf22fa415c4b240698a56016c040807316da18c429e80cd08ea14c41c38021003e157400c88a3118e45b48be80a903ee242c04b819d06da25744a581110e6a12441c784e3109a378c73b87fb030a0efc0348d1c836b0204039893b016e2db4318853d019a13c40da834303be231c0868799109e1cc40fbc7031166246a0efc08100e60d0c5b686310a7a03340c980a9117e0c4429d87ff1f021cc438188b3117106d60408073127602dc29e80cd12d223340548341021a2544767831108b63f920c9c4ed068a16d4649884d0e6218c44a989a1089a02dc21c853e8103020442b818f05f621a20c8c2191b45063e4598763026200442b380210aaa0a847768d54819f0a4c715407780ee22746f982111c85025e48586d312d1020600c805b0a6245b4008838b0712007c2aa8081012e063c3ac905b0eb6243c067813908963aa40da873f016610440818eed05220ccc45b418f831e020204bc081012e063e0a380b580b60b542338138812f025c040890f0272016c00c801f019e3aa41c4905b0a0e247c0da80b3241e0a4204bc081121e04e402d8019003e033c754838920b6141c48f81b500b614c40088495003e15540598e9702063bb43c640818022007c05a8131010243e4459898516850206040814706160b52040c0970102051c09c409780b6007c00880b508e604c4298916d0aba00640ce80730bbe09ec0ef909b044228bc871809710d20ca4432408180b6141c1c3801f002202d423985dd02ae04c42ae80190a6245b40ce80211fde051c00c80110102113402d838b0712007c067844b0c621a2c341881f11b2238445688e30f2e236a08ac4190a8d040e0c8818f0326040c386915b03ee29f44ba80b90292295c0948007022a29ea0fbc1030e1a456c0c8818f028e054c4c889d9000e04a405c89d7022b1d3c81a886f11a23eda081c1930322063c0fb885b13b225d44e38147132204cc0aa80070206275c3a781f10582045419489d50a422e5c4e141f782a608940c98191031e29f4100811503e207da100c191032629f43838a6b111208940c7852109c22f2c3ff8ecf139229a44d58103000e0cdc53d874f0e4608043218a790de908960c981530292295a100c32914d507c635f8fd0834304940b14193a0ce05640a58193024a0dc444681590322275c4ec86bf1f3d064e0c78007132106460d08193132206840c7800713ae06442568114834306840c981f102a6295a0fbc00714f507c60c88115031e001c0d084ad02a629ea0d0c15920cd064e0a48193028e25d20c9c14b20cd06460c98153028e26440c784e10a4214ec0c981a10232054c3ff81910206415c7b28b390c6207c46b38507025e271c05b89a102a6063c09491ad195e00c401180911eda453c3f3918483e3063c00389d68347101c75141a18326051c0a9818f09c214844e290db1321064e0c784e10a42064c0f88a6921b6295c0a489748327063c29081910206068c0c98f650341064e0c8819302060bec53541a3829207c44ba4193832605244ba8fdf06c2063c08288410d661c3475e8ea28327063c0c881030326068c0fb905703e229cc31e8a6683ef063c27085210a76201426d81910206295c56f81050606210457286b30db63a8c7ea8f310c122b8c22c8633237619d20d1c1930322040c0d0818f09c2148429d88030fbe20043f287ff0322040c29b905702522ce44a381f114de221c4458a7314e20eb4211838f069a0f2c20186b51a99064e0c785370322058c0c981a3025207c45378a711fb20b0c1a641f18322419a0d1c18f15b6295c0828fd901522b720c9c18f09c2148429d87ff0322040c0c981a185f6295a0c9d057167218c494a419189360dc4473418fa0d206440c79059020506460a989d2831f0bec53b4189870e1d8c6f2871082cb1b346a0414f85323a6425e4115822a223408a81550205045603582fb02a629d203bc89d0412085c70e40758dba01d46e582111b2d01d610682191c3901c63718119235614cc27d8493235a0d8c17291df0d62063c038406382aa01d41d880630abe15742ad855900ee246408a819100f617440f04115851a17540d04077829e0b240318075092613ec08c92670a2e46b40aa819303120ec4372855d0ab6153c08a82d702ca35a488685ad0ba2443467282f70526322403b8c491695064e1d886e50aba046446b82e50326168c16981a1851609bc146414f82aa053c0d180750762156c2ae85590abe1754137849309f604649338063109206840eec6270515053e2ad806300ea124c27d811924ce0ec40d1855d0ab2157c2ea85330a6a1a7c1f0814f06d623a465c8c7b058a319a0d1c1a300ea018c93c822b11e9068e24984fb023201d493381891ad2068628b8724831301d437284fb0d7e0b4203ac07502a6018c0aa828b05920ab20b2c4d116ba1a2434d85ac822b07dc84a407580c6046446b837905920ab403181530522172c37281190322235c27d82c9235e01d426885170b5a1a247be4075852215742af8b81028e0aac1b540638dca156c2ac811909f6124c031891902ca0b94171807524ce) (ReplayFast.packedGroup 6 0x12dc1b881590675030e0ac8007131201ac528810510821d8c815401182aa479c0ab81750022054c1948a08802300443b880c302fd05d6008877102fe05d4061c0c306e905d61028011045a05fc3b881351656094c256817506ee0a045f88bcb0ffe2bec5ce4281895a3d94059830484a712b4102817506ee09745dd85211eca054c504420582a6294a008c1570022081417e815314a108168e58c1c8023141c04b820505020c1c52f81191f4e1ae435e8011072a094c197832d17b9094e6658ccf0e4a094c112430793fa0ba48f3428182fe0814140830714be0dd617489fc860f05fc1028281060e0b4c5fb4307828e05fc10284ad060a0c1c58e8f6517d50c1e10281470d6605fc14084ad060a0c1c5f88b0309c20d345f290db13fa2edc17c8b50860f08140bf828105a70ca40004281895a0c1460f8bdd028e3d945854205a3ce08141978000840b05fc1ba815304020a042478d792312426c44a42019f6e1ae48c48097060e08020bcc20505a501f6102807c820705e408143ad840a180a0fec20503f9095e1028256874b08144a743a1840a35b2049c205012509ce13981028143028408141318262040a1cec20520290a56102829483f307e408143999a02040a1cad0bf02050e4e102895a872308144a6438b840a23d212cc20504b10e26102892a870f08148a44385840a3ac21c1c20520350e06517810286eb2bcc0814183840a060a1b7c20510e50db6102885886cf0814288435d840a2e221abc2051d4d0d56102906486a708148304351840a17921a7c20510550d2e1028552868f08148da4345840a450a19ec2051dcd0c9e10290fc864708145b94177840a05da18bc20520dd0c56102900286230814403430b840a20c217bc2051ea50bd61028eda85df081475b42018402040a173c61d02050b961028eec844308840814227844e040a056c0ad0205086e10d8102813b0274081428b840a0a2a171c619020509ee13d810285c318ac08142df840a3a5a04dc09b02050296052810285bb2e3408142c7858e040a16dc6bf24a50b6616a817f02b60b62064c0c911f90b6650c8157164902ae055810285ab05740bf42d3929a46247db88f50aa617ec2c281f685a30cb4703417fa39e05fa05ec4970ac21c2405e42ad840a45246f4417f982e0bec5648153149501f67db91890b0a406c03e9002825f129c5ca84a48187054c3a784ad0ec21d8c11682ad00d6141c08c8d67095a054c529834502ea2f2c3ff8b39016e415c3188129235a04bc01880c31092123c47e817e8187030c1bb82f9178e2d82059c0b302050ab63b191e6845b051c0a989a482f3045c0bc822d0e4e1c2c38482a1055a1be2167c32b16f1081e23d82cf0412081c63b42cf9946083463942cd87fa0ed422442c9826243fa02ccf0300b1087e7318db3042a389a008c011043d0b1e00882ee81430044050411d802204720e9c01103a5030600880c0858b00442e342c18022250a087c011021d0ab60088faa8557004447f40bb802202ea154c0111f61032600880c88237004408d42a380221752150c01120590a6600885da85230044828428d80223f12137c0111eb908be0088ad084570044759422580223a3a100c0111d1907de00885688047004401141df83be37141068e1683bf08641088d90836b45646814047836a36d40238e28836b06d410982191c7d06d66e282171b3d067688a86a4832704c41548102831f1c145ff8c0f08ae305a0c2c5070df1057e6548cb318c104ee47c82de827331f463f851e80cf04ec033813908b228c209cc0671459048600882a71eb9041e3138102819b48cc08140b583d20cac70340b18dc605bc0b9836702420b9a053c32916f1025e0b68173010304040834073845e1e3408140698e1a456a02dc909020500860538102803f1d44355401980221ca405884ff0b3d00460088019098605640664019802205640af4011812e007c00c84c90021007e272801080330bf4008c05b00d20e1c008896702ba142449a401180b601a41c3917d1152004417d8934802301a445989230022159c010801f003204c40819153010225bc4d58073121a0a8c6fa408180d2016c1c3917d115213b445989230e06052c4658351026e16d43ff884d0a7e1cc4226863112a5016e04b805b010202d40c2847102710616040815f812e45ec16a40b5816a22cc04b917b00d2057c46588bb118622e446684d3118d057e040917b110602d4459815f125a2444890893082bf020404b815f10ee22cc03483f705fa248a0afc44d027102d6040809722f602d4066410d80ea0dfc3c640cd826241ca040c159015222cc04b917b00d2056c0a9808109e60c1429d87ff019a248c00388b8819b3e0403480cd119622ec8d288cc819b01a4003813712dd025e8bd80cd00d221fc0a582fd10d102063638069810201a416388b30ace00843a782a1102101a602d88d5030a057c04b8069010201cc49d80b70a7a0334054818f126222ec49483590622116c861810c830b01a4040853d02b224da0afc06901020614451815f1261061604b806900b60204039853d019a11d42988387015206148b6917d02be0db4482892922d2116c73b835311750616040806902b2225a04bc0690102233c0ac892680d302045b686310a7a0334467838700d224fc45e89450326415c44c917d1279)))) (q (q (q (ReplayFast.packedGroup 6 0x4c413040bb8176261c383865d0e4a0e544758609130243cc318867510663e8c873905d09d601ac0f8898a81771c1c42a8537029a3cb43a989710e4a0e5417382e1130208bc2728ded13163d9c35c844d12ee02ec4c186eb07de1d248048133022225ec1b18978837f06fc0e9c14d130d06fe32e897724f60d0c31a81b10f6e3e04490897b06c23f7c0f3839e83631ffc1b88bcb04f61094035898112fe1b2c13040838e1a1c1c4bd898d036205344c3814b12fa12b4194833905d201ac72a816512f2148427086f5102225dc11d808283631c1c4c6870d12f61bfc3b1875f12fa030c1948b6282f30124011415f8232074c8d841599452115451f4101828e265a078c1bf0de902860a389a681371b6c08c8507179620042e282af093d015e29b837102c500ee078803b0136015c24990270b1e146c24b83950dde1b1201dc0f100ae124c813816d093213040ac803b01420c64918403b80ae00ec249902702da04020acc49300ae105c813410185ea1264260809f082e0c6401140f180ae37bc24990270a360b7204dcdef00ad01760808ce080af132c26080570c6e089c6cc83e680af426c01b815902da146c28c84970996130402e83e707c640142f08583053207340c182210c0e03c406f809b00ad03c607890b90876053406940f1813a015a02ec159099613047a783e101e205e46d3847b02da0a6c84d80370932027401183b324623c2c2b582850e7201740af82bb18d2314433681b0850b124c03541b18bde06c43da877b0c1905e66d382a482b305b424c84c1016600dc72281830b060ecc1db4101842e32d200dcc871912147a006d09b022e1c7c00691590262056438e82a50036498c01b89548037426c638400d8e3a1c7c09880f306aa00340bc909b063e0f1428f83cb1995003609880f306f21c7c30a8285008a0b241cf8001001a1b5400d8100801b0de4022839f050a0b2400681019dba04021e5c47b041a321a1e2c5310a2a14bc03388e5197e04e41068c9a84bf097412f8a18877b0ef438f8116877f3bf4159871b1e4d0ef61bf8072876f027c01143b5907a47821d2cd231a2a0844681434f8aa2060a16ac90313750b2e29b82d480af133c265849900ad03f61a780fc81d734ac07582190595038e07183a5042208646c743a59c2608346e0439999da084467a42cb859634aa1b3ce191cda08346e3431f8bf229b42c282b283bf0d7418f836681ef077c07b436786ba0d9c28f4311862225521a7c34f042208346df434f9b1a08647044193869e064a19dc3a50e490a567db8729020e187c14a4311a13601da087c5070ebe043c52285510ac20c0214ac18305290ab612e832b03d20ab203fc04900fd0c3e3ab87070c861c8a171c6310c120c3a152c20721360a92151c5fb0565094e1f78451068202fc129813d096a12ec21441d38ce6124c27b91f90b6e1b7c0e982a31dfd0ade1cd8ed7245e12a435d83f503ed09ee29182b680331d8400c4189831214a2139c27b04e5032e01480ca816302c418841f985c607e20cdc037033502e603480b882e705cc35781f6865b1c1c3a8864320661b5c379867b0e510c4e0d683d2829f02fc31e814e860f13fc391872919621c24154430185520a3439242db8eca11fc0ad815704ee14dc17d88c512fe260416d921f00d60e3c72f832f06520e644bd42e5947e2f644d342a588f60a94104821119590a96651820b1981015e02b8022841f083c6398c83042e31da107c20f04260864656420f9982085465141ef83de11ec660820f18ed0a5e14b8e3c80ff00c403f4289854a0b941448cee85cb085410b8cf0854b343c67a82131a2d0a5e10c8d9c85130864683417585ca0a240ba41f58be2022c0fa428180821e941bd41858db60612130c1e505fa262a129cecf0ffe1e543f591f509622dd2126c06b141e0e3c508422d9432285c22c8a12844704cc19b89f70f96088c74e422b80660d4a0cac4ed17bd05fe84a832506c23caa0bac5830d49032e2b883c704c1030e061817514b9030e0618acf019627f40bf8aa3026241b406a8a97150a0cc41968297062505fe11683710196030c5678707026a229417e8acd206a1d3c5a181f10dae2b142708369150a3edc8c485850d720a4456080bf257604a412640cb81862b3c4d58aa3032a2a5c1298acd045605fc542874f206a04cc38388a505f229945db8ab101962b04327864d04de1c8a129c007045b05fc115c15b131106560618acf167e1de40bf80071599030e0ca8aa301860dd2102c519086240c426e4195832a081456680c3239908163b18a9702620cb454283912201065609888a5040a08b43b181591f6e46240ca86bd05660e2c2fd8f5f04560d6c18b422d86e20a92102c14b14ba04a416a40c385b21cac008820501862972102c72b002205d60a489888187030c0ba8205045a0bec60a83030252041460e8c0b10823f6435982ff18023cc45aa422d840a030c0088aa313122b14270852100420cbc5bf8a84840b004410280070459081606182fb000e0a020bac0c3002205d400880c3040a094c17d810b183e3fac140c4ad1839094e00880c3040a2a8c17e822d895a2b32102c175040a2b3c8908ac4840b0bec60f9121182905d65ee82fb152d030e061817502b2294c0359121141105d60618011096e05644c48a5306022942061c0110186) (ReplayFast.packedGroup 6 0x1e920c4ce6d0d0239c20a2c02b1cd904e613a8783053d04261b284cf099a0db40a240bd89a214c465f8a47034900767a28625020e14cc043864b0cfe191c00e80bd0551007632587070a6600740b685ff0193081c28f40a38146186c00682e70bf6185407a88e51dfa03241d082068193132c2fa819b00762da2051d09b014614bc30d800d05ce17ec30a8efd02b6336410340a38c3617e417385f50c2a15440519043030617ec064806701e6081c0dd40c98bf217ec2fb81390772458c77e40a3a136032430d85650c2a17d42fb85f90aa20b9c2fd818904e2028c08483bf0272083423d40c98c36159430a85f50bee17e42a882e70bf6062413880a3197a147a051c0c9014603fa064c1a5019203fa0c4c52f0a6212140d2818322c904266e18e67041a385207ec037068e096475140e58b2a03942df407f81fa051c0c4807f079204220c4c9e114060cd4507417985de0d740c4915d0a3d041617b86a4811b04140354031806202340bc41bd804e06f209fc4c72089031e3b082cf06760b3c063809707561d842978391027e10642668314827f0eac3b0808f05a204fc35e85fb08320aca168c3ab0ec213fc3948723083236241c5828c859f0eac063815d07421d8418840c789fe025c3b583070d721af45228300818b01d40984005818a001406342cb8ede0b2a0fbc6bb0d8607da164c13102ee0d6c18542ab842e08446ac42a585560a9215bcd5d04123582157c2af0cde0c82157ce610cda389a156ce2b1cd2199c73642a59c0a0a9472042ab9c0a085c1048e1a854b08446f842a1877a45641bf8073011e087c0984205907a08141da429b82220a6617d8056826f054c09b42978ebe3362142c47705090a56530850d067d0a1627b82b70736172454e427d93a20442130c2fb04c1098e2f19292848f01cc10fcc85041e0b7a082c10500ad018e36186bb00c607da109c26b036107ee0b6817100e5077610f8297042e084c6e04111822a27cc0d880b1142e07c403584e103ba28640888b430e9e1c1c1b4872303ba06c40588a17206a219c35986bd0d720a44116886303cb051c02b411183622d0c19880b1142e40d43a7886706ca3edc4cc89df0d7a1ae408887750522284a0eec1b1206a18c40588a1710ce1df47c782ab1422284c13e8a0e836306c403584ad022906c60d88019142e2f2c3ff8a1d10ce051c4cc80071436043c123401983f60064256806a8033055c00c414f86b2053a08aca1b022a069a0e8c91d0bea09ba0d8c01903c9069e1818056826f286c08ac14702ae26640038a168033126c4338057022a28040d3814d016213fc3b0899903a228747ce813713e61fc408282ff036200644d8907b0d661ae45db831d054204bc126828d1699069e08a8a0100ae058c0d38a1903ba0d2417689f283bb285c290805709ce287429d84d70ffd069e50b80570ebe3dac35990530e52077414a411580ae139c0d3814d01621d841d58999143a462408282ed022a27cc3f881b10d1e091e50c896d13bd069e02b84e7142e148429d88010b8a015c08284e7034e045638684ff0ec21c8c8c486b3214a045450841a780ae04142738a1702c62d0451186b3143a3a8c17689f31fbe0d841cf89df070a0e0450c8635093614844208bcb0d661ffc400880500b63a8c7c085c509b6069c30486c1094219d44f9824d04c63cc44d842258ea624720f3c037073904b61b3812d042208646ca41d380c61b120dfc537037d042608483990432083468241bf85b62afa0d8c6db09fe1bea0c4cccb190e0864670412d825a0d9a09fd189075902c64378f2d012e1d6436b84ff1b1202c481a86b904fe0b1a058c75909fe1b5c6c48f2d012e02c481a86b9070609fc11240f18fd610ba05dc6010bea01ca058c4ff012e0cb202bc057131a02ec078875302c6020e02b898d01e21d4405d808319b225dc4be80c304d61c1c299813f065625ec0588a4306ca25e456c8350827f02ec4be8057131a03c43a8808319b225dc061826b0e0e14cc65183511bd2290c0f4897a81e302ec4be8083065e015c4c6891d10aa25dc12e80f1017204fc156897a81e3336471840bb80ae2634041875520da25dc4bd81e90176262c81a832705a102ee02b90371319015e05d897110aa015c4be80f1000e262c3b1818900d614847b2897b231204a400640f180ae25f40ae898680af02ec4b8808301e225ec02b898705b6030c13582ce80af02ec02b40f1817625c4078898b000e2312078c70d0176020c1978057130e14bc16d876107564624665840f062902ee4bb80bb12f603c41cf814b12fa074c29a808306860974142835706ba030c2658cd3194e1a2434f844319a218f44c140f1817625ec0a5897d03a6020c42a833106c225e44bb825d050a0bcc061898b0ebe1fa47bf806b060a138419786f48177074c05d814b12f902ee0418339065602ec035852109c203c205dc8550362262c3f480c3037e02ea0d8c0830656091c4bb4083826225f404180bb85d225e2041c0bb131a04c44be885503ce06c416d81070ebe1fa41c089870e4a01ac4bd85211eca020c4b841b183ce1b6c098897d017626344bb8343018649ec0df863512e2149c41681b1130e13fc3b083ab0cee1bea142c1bf12f248640d840bb826225f4066927b050a0334061870710aa1c9405d82e705c208ba142c74f03cf)) (q (ReplayFast.packedGroup 6 0x4c73181d71d120692014c01700a6002401f4025935a2fb44f540178026398c0268053044e08847158e010cd2005c87b8d3c802f014c1138e2b0442380411b80131cc619a401b804d0c62002400b8d17004a1a9401481cb1bba016477a4029a41a02cc0ab82d4804b3d3c029401780a6089c71582211c0208dc0098e630cd201343188016802700cc0188d17005e38ac0268009005226c41b98e531ae2009409380131bba061c69e8243135900ae13289ac805300cc0178e2b00a618c40048029005607346ee823d13bd00ae00481b1055a28643a886a2805300bc029863100560ab40e680291bb900ae0178e2b1ce2014c004802b0d3207346ee823d13d500a60188d17005e38ac1eb8e5b1ae200a40938012805700bc71583731ca600c468b804d00a6002473481e3030e34f40158e5b082e369c700808b1bde3bea019c1550062345c004816b00ad00c6029816d00aa00c40048033008240340a38050808300bc3188053009207641568e69009e377402a8e2b0082380411b85f1009a00241dd83d900bd01260278ddd00aa01240178e2b0082380411b85f100a600cc02686310012034423583bb07b239a4156805f9cb615c4072831307fe079a027c05302da015401880330012330466181cb012a478c282804e80ab00bc0208e0100a600cc715804d001234f404580551bba072c8f1818107760f647348e5b0ae244244098ee50712194202acd3d1c5638042f8804d00a6165c7a083a70f5a0d143fe8e690ade0964737404f82262452020c0530442014c019802f1c560d1473485930082072c6ee804f1a7a0154737856f10263c0c11c86e91ca6392418d817680ab08ac029404f80a610f43d687fd0ade0d4c73740419b76014a01fc1d5008500be029802f007e086a017c04d00a6380401781d503ae072468b8e691bba0104124804f22361eac3c280551cb60f1c7a68d7080ab37bc029404f844e014a026c053009e067c004804c809f38ac0cf804f1a2e070c0d48e6916ca3772027c1c11c5501360218226805f00bc027403f805e013200bce63001227ac4d686a50bc202cc00b89e0800b38ac69e808f02d6398c210803f048618c4004805f0efe1e24002813505620d747aa40539b6e0afc6b8404d80120132027c0091d7639c2026c36f1ce1010e145802f86fe39c200ac04304aa0132004c0f31c560024736802f0cd20832004c0091982330c00a8ddd009e06347158e6901ea398c338802e809f38ac6db807305ee013c73481b901b634f407680f51a2e398c01f81bc809f00546ee807305ee029405580091d72185c05d8db71c5607ec06d8d3d1982330c0448d17007e06dc07a8e63002e407c72d85811e123d6c117816723f204740c5401580420054025c2f700e501162bf8172802b3c6400a402f81da345c004815302d6030a00ace69027238ac06d8d3d047603d473182511ae1004e0d58041047a16aa004c04f1c56039c030802f0026013c71591151cda06642ac80090096005414e83e51a2e396c73183c31a7a25842108ba9049e0114700404f802a004c030802f16be009e12d819c802b002472d804b1a2e066c7388e690d3e1a1c7158e6d005603a469e40138012396c0258d1700c2013c69e8013033639c4734869f0d0e051471540138042012c030804f002a38ac68b80091cb6398c1e18d3d005e19746608cc30292009c0098e6907ca255c50a8ad48027004c19e803d85be01ca013c1c5036e39a419e8db6802b012c68b80091cb6398c1e18061009e34f402a802f1ce21a6c3448e6907ca39b441c8421038e2d62004c0f3002a0184017800901ea0672004c04b1a2e00547348e2b038a0184054865d007a013c02a80531a7a032c2418e711dd61a1c6db80731cda009c06f80091f29037e80b8551002605f2065cd171cd238ac0e28cc31cc6032c6db8073020a06f2065ceeb204e04fc37e401580c200bc5af819b007239c434d8e2b0d0239b4731804b1a2e01840b7802f002a013c47e8d3d048610840e08b46809703e407d80cb00c2012c0178b5f0d49032e030804b005e4452030cddd027201840d581b31c5606247344061805e037c03083bb0196396c0dd8e690792083607a8e62837702a47ad40cb8cba032c1e18e690336398a06fc029004e06ea030c041005e197403087870ffa037c73480cb085606ee72d8f011b6d037e06f81898d3639c206fce2b05020622017c0a9033e037c6db81bb1cd2177c2eb85e10336405c7318e5b0af600bc0768d170786036c69e829f0f021f541cb849b1b923b3420e41bb81da16bc06d8d3d050e037c039808f1c5602a468b81bb020a0bdc2418e6d0056396c80b855102f906ee06d8d3d007e037c6db8027050e38ac0cf865d1f2a06f43ce8e630f7a1d0473886871cd9066e34c8e7081bf008406f813981da345a06fc13901be396a09cc1bb03360a1c054865d1dd60eec24186a5041a38ac0cf82f71c0204e40128d7081bf066c73482871c5608d406f8e711a7a1a1c0a242358052066c73483c703760a1c715819f0cba1a9417b8e010272083606d8d3c827308d409c41bb833639a41438e2b033e197412e80db01ea34f473183c91bde396c85889570612054c54041a59cd2032c6f78e5a83370a1c715819f015217841a281cd1eb6345c6ee8e5b008200a473886810d3239b4731837b0786) (ReplayFast.packedGroup 6 0x36006801f004f4564004401b804e006c0148dbc8037006c90b40279c62006c721401fa136009c015837d0262007c01781df00ba332a017ccb7199e085c671401fa136009c015837d003d00ae1bc8027804e04c41cf808f069e05f2014c2150005009e09880270722009c0148009001a0312014c131004e00dc1c9402782620dfc01381930779009e1bf81312136060c12c855103fa0a941618025804a000c6ad820b1abd009615582b6803f01dc098401b842e0642004c0a9003e002400d80b300ea189466c401f804a002605980090e36007c63882071e4d007e00486250051002605980730036002407b869b19b201ca00cc2610361002600d80b300e6007c04b802b0ebe1a2408b87190dc200bc00480d301d6058417e82e4801302bc059801f03de00ac08b87190062104c29a8e85012e01cc34486e1005e04b43af865d0b5e006c14580e3003203040a38081035e009c16b800903c100662d7801b0166038c06c902107ca00647f8807e806314d428f402f87e6375c0fb8c94805701cc014c01b0569007e0148545003d00a6312869f00e5007e00d801f01661dc420c829700e5006e059801b0219009e15d82b91aa208446a2401b80361c7408b401b803601cc1bf8724803702cc20a8027077a458400d4027813e1054013837f00520c948c2835b186d00a620a8271004e0dfc3918edd0101009e20a80c90165007e00f80d506f2007c3aa802592aa02ca00fc0b3003e01cc10385330e0e3c9a00fd2ab016603cc66c401d8a9e156c0e940198e1a05fa00bc15d002e089400c4017802e006616d81b0802f02e40a6801c800b39942f680048013000c2f6819f039e03640758ab901c100166898e651bb60d7c7134003800a005c1b88003001239c43b581be802f000c32e8005001200641658e708007000c0028009002e04543b48e70802f00140018009002e29444f6822514aa05343224017801200140ab80138612015a001c0031cda330466180050bfa02c427f86530ec209fa002ce71000a0a8400281311bde004c0028155001235c4294808c8027004c002814b001227b44f480071325004e0028e7106fa394c1bf8e2b0262000c736823f046634f41918e00800b005c0098e2b000a39c40048025028e015c00f89df04d627ac3af83090439007e0048005002638ac73880031cda097412f81b10d0e1a0400f4025933209744c94017802638ac0028e71000639b4004813502c60094729873f0362084c133825d00221a1c731836b13de27a482b812900d6005c8654025801204d40b180131c560014738802506e606c43ab8136804b097c4f5826b13bd004e00980059ce20024002819f004e033c0128147000a067c73880b3000639b40148e690f5200ac0e08d16805739bc00480850d5a396c909806b093a35c2014c009037207140d68028804f000c0138e6c8053345c6ee80951b6d00960028e71000639b401280278d121a0471581c31cd100960048163000a067c01281b1002209b40674025800a067c0598e71000639b40048cc119861cfc39b873b004e398c07f80670a0a0ebc0124027800639b4738873b0e6e1cfc002819f016600246608cc3091e122c2828437004b26e406e8293032e345c71581ab1bb900160598e71000639b400480251cc61a1c00289b1137626d44de827b100a136c0158674800b00240018e6d1ce202cc0128e630d0e122c219800502c6123c2828cc1198621d428f87710e32025c0814025801200140b180b31ce2000c7368cc1089a009407f82d500ce0f741d7859d04c61cfc39b84810c9a394c1998727008a3c5a012c009000a058c0598e71000639b43408e69002e02b41d191b11cb601ac12683c11336287c51290a320ae05a45104017800639b473886811cd219740048163024a0eec00b802513760bac03d80651a2d00961dd81250012394403d8d1700ca001c4cf84511339005e0b18b7b1376263c003875f137d00160a380b31ce2000c7368009015a02746b88005004a005c73186870ee212b40464025800639b4004873f0e6e035c72980c1023e05c4091885e802f113469e8d71000639b46608cc30bfa0274056800900ae39c400b81fb1c56046c012865d0d0239a47278ddd0b4e196c0148ea30e4e14741608f8904e6009a014c1f70b710096226877101fe019c09083af0b62111200bc44d0d121dc407f82d500ce12b42f18503075e0f842968f08800b000c7368cc1198600242fe80b31ce205048cf8737002e398c0028e2b0d121dc407f82a70ca5001600480031cda39c40598cc31982467c39b81b10286001200bc687217100560ab80c28027000c736800919b21a2473840038006005c02980090026072402140138006005c0048e2b002a004c12182370482097c69e8e010592394a009c0131cc638ac3348003009a014c31880090049005600180170026014c31886a5039a0cf2001c0131cc601346ee80291c5619a40178d1702f6000c002c3731ca5000e00180131cc637740148e2b0cd201340178d1702f60dc400b80530c6200246608cc301263804637872b000a0b6429b801100dd001601b8174800700bc68b8ddd0052004c7318e2b0cd2005c0268d3d157200542f88003000a3802017cddd005238ac11e80131cc619a400b80530c6200241a286a513d500a600b80090086005c02980291a2e))) (q (q (ReplayFast.packedGroup 6 0x144c05f814f10ba21ac2878795097203c200bc2790d2604aa00ac0150052005c01b820300e9005e0068017028e00c457f8075002a00a43a880cd010e0c9c05a8aec805300a404480178052005c0378029002e005403e80c300ce007c6184017802a012403a801700b20334111800700a20052024c01700b200540188037000e2f9a00bc15b002d005600a807d00a900c6042805d00b200a403b8b15025200a402f8c31002a30cc2998031009101de014805f186200545118c3280bf00a400a8c33009201dc02f8b1480ef0174033406f82b6289a024c0850091014601b8bae809301d402e8059009200a400a805118650176014815b010a289a028cbad162a04a4612825300a2001c0198c308093052403a8029002a012402e8c32809300a40668a26805301d4174802900922bdc0a4802913e9017e52187130a6604241a840498052017c4fa80770052017c0038bcf00ea00a4037803310de40d402886090c622e4422c84270091017e03a82fd0116017c040808b012601bc03a803310de40d402886090c621164213815300922a02049c08100de00cc81a805113c218c44808dce81170bc403a408180b2055c03a82f100b2056c4bf407782b60162037c01500522f4403a82f100ab2ad40a98a2a80530054014805500ea054c17d8ab480ab00545158029801a01dc02a8029034200a403b8055011601bc0404061801a0682014c07505fa00a43bc807505f60272014c07700aa01840148b4300ee015403a8059162e2ebc5f38341012500a603b805500ea01641988061005218c481a809480c301d4030805880530cc4014874f00ee015403a8059012b2c5c5d78be70127088c0a98ab3032a117c0558c26805301dc02a807500b2024c04a802904ca2bb45d78b99003e06545404029923a182403b80590cea20cc2138fa300a23f04014809d82a62aca04ac07508be11640288029162e2ebc5f38c27044602ca049c07700aa01d402c800715da2bfc132809308be2c3c0598387016901de0ad80b102ae01d47628077061201d2037c01f1452015403740938e0e247417192468103016452c800701024a2a045c0550dc6016432e808b00aa054c4cd8059000e007c514408b94b2001c3838ab3010207c43a78051051e2ab427092ba810300cc559401f8e9e007a02ac0750292051c4bf8309069228a2017c26b005d005603e80150292079200ac01500fa020402a808b012e043c52c408b8116051c0a9899a811701d452c814924f5022658a8149144d005603a82fb00aa01d400a82650112054c4f0408980ea0154946801580ea025c040801500b202240458a93018644843f48aac8117025c395808100cb043c008405b88be0a5202ac05b00ca015403e8a8080ab01d40ab80548113022403a405b80ca01d403e805b002a022602a805d0185016e03e805b0107056c03bc15700ad016e03a807d00ca0204373805900aa01fc1978083179609ec03b805b1551020e032807500aa01f431a83430ffe149c52c81490105021602e807480cb01d4044832900ca0212044c075010a053402c8147010202244898a9309da2e641a1807f0dea2f9429087e917c1022603a8085029a01640a48703067207fc1bb87cb0f9a1f0c7c08fa30e5e12cc37a853f0a1a07cc4f08075067205340a4808103d2093c0b2875f016603fa042c081095a0214044815300d602043958097021e004403a815700b2448482b863517310226042815700b22bfc0458b11179602243ff8b151f022484576408b895a0202044c081012e043a042c08500fa2962042c085014e01d2042c07505f62a4a040c07d0101005616d8014810301d417e805f80be2aca03fc343085a1fbc13284b30a161bd203ec2fb00e901de55986bf155901d600680750292283a03ac00d141e00345838077180a01f45d0807f17ae003403a8059124a3d94290815317fa2a643f485d3180101fe0068b0700ee04ec5d0800d00fa3014006807f02a62a6203fc00d00ea01640948bf90a4624942e9810b20aa324c60087ff029e3b3c2938051027a18c423a80b7088e25841fc875f04de3eda03ec00d00ea01640038c0280ef0034583807500b2001c60180371742003403a8059000e300c36b81f10e0e1d3c014822900a2063c54d4075801a056c507405580ea051c02a84ad08c9015602e82fd00aa2c5a03ac0590e560174008814702a62f2c3ff899b12da2782037c059000e266a033c00700b101960a48a0280ab015417e8c3080ab016403280550252309c13d87ff12da2eba032c2fd1451017638680650cba0c34034805d112212b43af8381243e46247db8615058a09bc2c8832f199e332c72f8e6b06ae0d442b885bb1c0e0c44409867f1dca39cc0fa802d1a81019637382fd00b9018600381530612296202ec05d00bf054c514405d801a3b1a02cc00d17fe01640a98a2480b30bec5574055800e054c1848aae80a7003466c4051801a2fec02882fb155501460a98a20809f00340d8404d801a286a024c26520990116346868f0081010e7138d0707863892020ce5f1a360f0c733403f801a058a01bc097061d00ce3a7802880631d3c03e402f865e092a015c75f218d00a681a8707123a1c8c2c286b9012e0a4200fc0970e0e1c8c81a850704fe074200dc9e70035003600f82a1003e04c40068075003e003404781790261) (ReplayFast.packedGroup 6 0x19bc05481db00b9002e00180150086085478c801303b900160ad80a90cba005400f819f000607ec01686990d02175c2e58043051a08541058019004e001472b8e5d1b6217b40e68dd9047a002c22784551765001600183c3197e32f40ee81cd000a107c0074027842a067c67881cd01b633e468c8d1300f2339a00fc0ed01e6007c0108027005e01cc63882071dfa025c014402f85ea00b607a8008804f03cc00f802d2296009a016c1710bf600a605480f500120a0c13483a9076207dc90440278052008200fc021067a007c010833d0152009c014cc85041e026416f40278d1a15f4151401f80e631c4103868d0afa0efa00ec01d0cde1984716401d9c4e198c732401783ba0854009c3c31b61004601080a305650036022801680130f940958014800f001c00e800d002600440348009004e1d7c7db9189065e1ae430a82a9003e332c66786970cfe0d5c8c2802d01220b32013c007003a003400980110e1a014c013801f04b23214039820f06a1007e38f801e804f007400680130022002406380071d460d2c0519159056642541cf857d062e0d840c2803e8013001c00e800d00260044448805300520024751909b004d002635e871f013e060c10f80088053462400fd09b13cd004e003804f0ef201ba008c01d001a001c1c0801f053212b403580b3060a051c0088029002600540198031006e00bc4d44037978e01fa018c01d001a12b403584e1028e264c01889ef21b6276a019c74f040100c629b801d001a12b40358bcb0ffe001c38686db0ef204644f78b39177a2f2405b89e50c6214c41d78205089100be003801f003a00341c08537053212b403580b30022051c1828029002600542708507178e0ba417c823113b626b404d85e318d500a6270899d13c62f1c1184013979620043f280128023021400e800d000e0e0400f8537007e00443bc8374803f0074006800707020b6400f82fb0105007e04280b3146200740068007095a01ac00f8a4f0e9e40d44378033040218c43048a3b03da005200fc9a313d20d0400e800d007e12b403580b3146225ac4b686350fe200a451d8031057a0aec17c8015025e26ec1d785e300f60e340a8401d8dce007400f8147034d007e373803f05fa01f2009c45b069a0e3c35981a2800f001c009805700be01f2009c12500c2001e01787070e9e07c401980b1006e1c8c03586b3000e01b402a801f10c6015a003c02f0e9e0b4c0178707000e015c009800d0e9e07c4058872300d63e1c503401380b2004c003c157140e0134003800c809b007c017c077001a025c0288065095a01ac017805b140e01340278147132e415c31a89dc805f00bc03a802f00ee0034026805b095a051c035807100c500be04b8077001a013c0178065053100be03b800d005e020404380151e621acc35f806b10822124046408781020134027842508c21ffc1fb8f811242264c042c2fb03c90206026870300b6013c19487ef13d1001e0038100805f00bc006807785fa013a038cf9d16ae268a031c04d00b626544f8912113f500be017814700a100be256806b00b6013c17c802e809b013c026829880c3015c181800c809b01340a389a8809b013c026805f85fa0032026c05b141a013402b804f1a42293c44084ad021e01ac529852109c20ca45b386f480b7055c028c057009b0bec027402f937626bc4e09121131d007623e800d801a055c017400d949a003402889a700be295400e8a0b1eca148c0598a34803b01dc038800d00a2269c5268129146a0134030801d14a2041c751805710fa27b41298a3f03f2018c02d4071801a01444d38a4d025228d400e8a51009a018402f8a5500ae21f4125807713da02b41298afb147e1ffc0af824480c30144030405f801a00740668a5080a302040f2400d809a0874026800d16322934026805f00ae13b4028801d14a221f437a83770a42148c3e6806b146a3e8c1428023211605647e0400d80be007452880b90019017e028805f14160284526804d044627b202fc01d14a2293402680b9028e295412589a680a30cbc026401d803a00be0408056803b01dc0a389a7149a00bc40587cf009a00741a089ec805f10945e58084803b197400e8147134e017c0268a4d06ee01440178a0b00e2016e5e3806a80a301340948329141500be099804d066e293451a85231d3a349200eca5500a22934528887d009a020402b8147134e021c03589490fa21b0c01782c70166007451a805b13fd021e526804d14aa020402b8a51028e269c82b863513d90216035801504f649e451a408185f6013200ccdfb1bfa0f0c1e08cfd1bfe0d1434680ef00e50036006801880fb003409b4077801a09f203ac00d053501be006811080db00341164067801a35a202fc00d189501760068c0a80b300345004055801a285a028c00d0ee100ae34689e6804737bc011851b0a2e095c0044023801a106c2098417007207ac01584cb0932124c02a820f03de01440b8808f022e0a2c011904100da434a028c02b00a20156249803b1dd1014620d80f3041d00ae20d8413082e09dc310851f1bde3214079800d1bde14d4069802b065e058462b821918a500ae0068def190a0a2c0cf811709aa14d432e8c79199e327c344808f02fa17ac0158051039e2182028ccbf191e315455c8cc480933c64039403195220b0c21f4029829e)) (q (ReplayFast.packedGroup 4 0x3b40008209036900360768001041203d41f28015001a0f041e4915919fd003607680f522b228e2004c3e5002a003400780091a15003e1e083c91a1100361f280151c7634341e18e38801700440068015000603d407680990002004c6f7800b19d2002410b800e8017000c00a80131bde03f4005401383ba0a241e48046801b0034008c0031e320264123400d800603d4076809907ca37bc123400b8002002c1d2800d07860844707400f9cfe232473c400d9a460f0c73e400b87920f0468f821119fd002671b83c71c750006000800381e6001a000c001000609a41d4909b13ce1c7c59740038002001c00180050afa00b2002c0a90021000e0038001001a005424192b107da004c85880091e92006a000c007000203d4054800f1dd63c640044001815203d40028001003e056c0a980990016030c00b8003041e00f2001c03b05be000a00bc0bd00cd000e0018017024e0092005c0f50006007415782f70091001607a80050046002c020801b00260052005c0f5000a008c004801f2162002a002c0f5000a006435386a50bc2007a00cc04b000a03d46f78012802f341c1058cfc80270024858833c800b03d400a800f1dd60014020400f802a0a240ee800f07923d6c023400f8512000c00b80428017001400a80030086002c6888d130802) (ReplayFast.packedGroup 2 0xe0084003800b2136000400580030afa00ac0024001801603d4076800104d2106c1d480390b0e0a0c01a84d1075e0ec404b84f7051a3a141f490cf04e100060768001000603d4004820907ca0054005800d001e00441e191591c2100468ac8e0e801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27179 : (runProg 6 (evenMask 217) (s27179,get4 s27179 0) p27179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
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
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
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
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h28 h64 h70 h78 h80 h87 h90 h94 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s27179 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1093,(R Z4849 u8 8),Z1093,Z1093⟩,⟨Z1955,Z5757,Z1955,Z1955⟩,⟨(R u113 Z2720 113),(R Z7601 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z190,(R Z4046 u8 8),Z190,Z190⟩,⟨Z1243,(R Z4970 u87 87),Z1243,Z1243⟩,⟨Z2093,Z6332,Z2093,Z2093⟩,⟨Z2871,(R Z7841 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R Z4412 u87 87),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u28 (R u26 Z1428 26) 28),Z5263,(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u107 Z2275 107),Z6812,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z933 u90 90),(R Z4743 u8 8),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R Z1673 u92 92) u94 94),Z5483,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u113 Z2551 113),Z7400,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3813,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1127 70),(R Z4869 u8 8),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2006,Z5789,Z2006,Z2006⟩,⟨Z2772,Z7640,Z2772,Z2772⟩⟩,⟨⟨(R u70 Z283 70),Z4102,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R Z1305 u90 90),Z5016,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2177,(R Z6448 u64 64),Z2177,Z2177⟩,Z2887⟩,⟨⟨(R u107 Z557 107),Z4542,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1513 u77 77) u94 94),Z5293,(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u45 Z2330 45),Z6870,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u126 (R Z3205 u110 110) 126)⟩,⟨⟨Z990,(R Z4778 u8 8),Z990,Z990⟩,⟨Z1778,(R Z5542 u87 87),Z1778,Z1778⟩,⟨(R u113 Z2604 113),Z7430,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1157,(R Z4888 u8 8),Z1157,Z1157⟩,⟨Z2041,Z5856,Z2041,Z2041⟩,⟨Z2810,Z7683,Z2810,Z2810⟩⟩,⟨⟨(R Z321 u8 8),Z4228,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u28 (R u26 Z1322 26) 28),Z5038,(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u107 Z2226 107),(R Z6586 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2986⟩,⟨⟨(R u80 Z755 80),Z4608,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1580,Z5324,Z1580,Z1580⟩,⟨(R u80 Z2479 80),(R (R Z7144 u64 64) u94 94),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3250⟩,⟨⟨(R u28 Z1006 28),(R Z4798 u8 8),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1849,(R Z5580 u87 87),Z1849,Z1849⟩,⟨Z2652,Z7475,Z2652,Z2652⟩,Z3551⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z3996 u8 8) u87 87),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1206,Z4942,Z1206,Z1206⟩,⟨Z2066,(R Z6186 u74 74),Z2066,Z2066⟩,⟨Z2843,(R Z7782 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u80 Z384 80),Z4296,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1409 u92 92),Z5217,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2243 43),(R Z6698 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u80 Z822 80),Z4684,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1610,Z5404,Z1610,Z1610⟩,⟨(R u113 Z2515 113),(R Z7234 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z1039 u92 92),(R (R Z4817 u8 8) u87 87),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1884,Z5719,Z1884,Z1884⟩,⟨Z2673,(R (R Z7538 u64 64) u94 94),Z2673,Z2673⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1097,(R Z4855 u8 8),Z1097,Z1097⟩,⟨(R Z1967 u6 6),Z5763,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2734,Z7608,Z2734,Z2734⟩⟩,⟨⟨Z194,Z4062,Z194,Z194⟩,⟨Z1247,Z4992,Z1247,Z1247⟩,⟨Z2098,(R Z6348 u64 64),Z2098,Z2098⟩,Z2875⟩,⟨⟨Z512,Z4488,Z512,Z512⟩,⟨(R u28 Z1432 28),Z5272,(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u45 Z2299 45),Z6822,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z958,(R Z4747 u8 8),Z958,Z958⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5494,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),Z7412,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1134,(R Z4873 u8 8),Z1134,Z1134⟩,⟨Z2018,Z5797,Z2018,Z2018⟩,⟨(R u126 Z2777 126),(R Z7655 u94 94),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z4112,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u28 (R u26 Z1310 26) 28),Z5021,(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R Z2202 u110 110),Z6466,(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z2891⟩,⟨⟨(R Z587 u16 16),Z4560,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u26 Z1520 26),Z5306,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7073 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R u28 Z994 28),(R Z4783 u8 8),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1782,(R Z5552 u87 87),Z1782,Z1782⟩,⟨(R u113 Z2616 113),Z7438,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1161,(R Z4893 u8 8),Z1161,Z1161⟩,⟨Z2047,Z5976,Z2047,Z2047⟩,⟨Z2819,(R Z7701 u94 94),Z2819,Z2819⟩⟩,⟨⟨Z330,Z4240,Z330,Z330⟩,⟨(R u26 Z1326 26),Z5047,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2230 107),(R (R Z6597 u64 64) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z4628,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1584,(R Z5335 u87 87),Z1584,Z1584⟩,⟨(R u49 Z2490 49),(R Z7191 u74 74),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3260⟩,⟨⟨Z1016,(R Z4803 u8 8),Z1016,Z1016⟩,⟨Z1856,Z5668,Z1856,Z1856⟩,⟨Z2660,Z7484,Z2660,Z2660⟩,Z3613⟩⟩,⟨⟨⟨Z172,(R Z4012 u8 8),Z172,Z172⟩,⟨Z1214,Z4954,Z1214,Z1214⟩,⟨Z2079,(R Z6214 u74 74),Z2079,Z2079⟩,⟨Z2850,(R Z7787 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u80 Z388 80),Z4329,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u28 (R u26 Z1414 26) 28),(R Z5224 u87 87),(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u43 Z2247 43),(R Z6758 u74 74),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u28 Z3067 28)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4708,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1619 u87 87),Z5464,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2521 113),(R Z7246 u74 74),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u126 Z3306 126)⟩,⟨⟨Z1044,(R (R Z4821 u8 8) u87 87),Z1044,Z1044⟩,⟨Z1888,Z5727,Z1888,Z1888⟩,⟨Z2677,(R Z7569 u94 94),Z2677,Z2677⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1104,(R Z4860 u8 8),Z1104,Z1104⟩,⟨(R u70 Z1973 70),Z5770,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R Z2759 u62 62),Z7618,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4081,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1251 u87 87),Z5002,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6400 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2879⟩,⟨⟨(R u43 Z531 43),Z4516,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1471,Z5279,Z1471,Z1471⟩,⟨(R u45 Z2310 45),(R Z6849 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z971,(R Z4769 u8 8),Z971,Z971⟩,⟨Z1743,(R Z5523 u87 87),Z1743,Z1743⟩,⟨Z2575,Z7418,Z2575,Z2575⟩,Z3462⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3830,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1149,(R Z4878 u8 8),Z1149,Z1149⟩,⟨Z2023,Z5811,Z2023,Z2023⟩,⟨Z2787,(R (R Z7659 u64 64) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u70 Z292 70),(R Z4200 u87 87),(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R u26 Z1314 26),Z5025,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2212 43),Z6484,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2942⟩,⟨⟨(R u45 Z631 45),Z4572,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1572,Z5316,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7098 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u28 Z998 28),(R Z4789 u8 8),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u107 Z1818 107),(R Z5558 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2633,(R Z7454 u94 94),Z2633,Z2633⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3910,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1165,(R Z4898 u8 8),Z1165,Z1165⟩,⟨Z2051,(R Z6102 u74 74),Z2051,Z2051⟩,⟨Z2834,(R Z7711 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R Z349 u87 87),Z4256,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u28 Z1365 28),Z5193,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u107 Z2235 107),Z6618,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u80 Z811 80),Z4648,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1588,Z5369,Z1588,Z1588⟩,⟨(R u113 Z2507 113),(R Z7198 u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u126 Z3292 126)⟩,⟨⟨Z1022,(R Z4807 u8 8),Z1022,Z1022⟩,⟨Z1864,Z5679,Z1864,Z1864⟩,⟨Z2664,Z7507,Z2664,Z2664⟩,Z3620⟩⟩,⟨⟨⟨Z181,(R Z4024 u8 8),Z181,Z181⟩,⟨Z1223,Z4958,Z1223,Z1223⟩,⟨Z2083,Z6300,Z2083,Z2083⟩,⟨Z2859,(R (R Z7793 u64 64) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u70 Z392 70),(R Z4382 u87 87),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u28 Z1419 28),(R Z5234 u87 87),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u43 Z2251 43),(R Z6784 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3095⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4734 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1625,Z5468,Z1625,Z1625⟩,⟨(R u49 Z2525 49),(R (R Z7261 u74 74) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3315⟩,⟨⟨Z1065,(R Z4838 u8 8),Z1065,Z1065⟩,⟨(R u45 Z1899 45),Z5739,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2694 49),Z7576,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1113,(R Z4864 u8 8),Z1113,Z1113⟩,⟨(R u70 Z1985 70),Z5780,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2764,Z7627,Z2764,Z2764⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4088,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1292,Z5012,Z1292,Z1292⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6426,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2883⟩,⟨⟨(R u107 Z548 107),Z4528,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1490,Z5284,Z1490,Z1490⟩,⟨(R u109 Z2322 109),(R Z6853 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u126 Z3185 126)⟩,⟨⟨(R Z985 u87 87),(R Z4774 u8 8),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1756,(R Z5533 u87 87),Z1756,Z1756⟩,⟨(R u49 Z2590 49),(R Z7425 u94 94),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3860,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1153,(R Z4883 u8 8),Z1153,Z1153⟩,⟨Z2029,Z5828,Z2029,Z2029⟩,⟨Z2801,Z7668,Z2801,Z2801⟩⟩,⟨⟨Z314,Z4212,Z314,Z314⟩,⟨(R u28 (R u26 Z1318 26) 28),Z5030,(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R u43 Z2222 43),(R Z6572 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u126 Z2973 126)⟩,⟨⟨(R Z747 u16 16),Z4592,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1576,Z5320,Z1576,Z1576⟩,⟨(R Z2457 u16 16),Z7115,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3241⟩,⟨⟨Z1002,(R Z4793 u8 8),Z1002,Z1002⟩,⟨Z1833,(R Z5572 u87 87),Z1833,Z1833⟩,⟨Z2648,(R Z7458 u94 94),Z2648,Z2648⟩,Z3540⟩⟩,⟨⟨⟨Z141,(R Z3984 u8 8),Z141,Z141⟩,⟨Z1172,Z4928,Z1172,Z1172⟩,⟨Z2057,Z6160,Z2057,Z2057⟩,⟨(R Z2838 u87 87),(R Z7777 u94 94),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u70 Z380 70),Z4276,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1398,Z5212,Z1398,Z1398⟩,⟨(R u107 Z2239 107),(R Z6670 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4664,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1592,Z5383,Z1592,Z1592⟩,⟨(R u113 Z2511 113),(R Z7215 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3296⟩,⟨⟨Z1031,(R Z4812 u8 8),Z1031,Z1031⟩,⟨Z1876,Z5709,Z1876,Z1876⟩,⟨Z2669,(R Z7532 u94 94),Z2669,Z2669⟩,Z3639⟩⟩,⟨⟨⟨Z186,(R Z4034 u8 8),Z186,Z186⟩,⟨Z1239,Z4962,Z1239,Z1239⟩,⟨Z2088,(R Z6316 u94 94),Z2088,Z2088⟩,⟨(R Z2866 u64 64),Z7819,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u80 Z396 80),(R Z4396 u87 87),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u28 (R u26 Z1424 26) 28),Z5253,(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u107 Z2271 107),(R Z6797 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3102 u92 92)⟩,⟨⟨Z922,(R Z4739 u8 8),Z922,Z922⟩,⟨(R u80 Z1659 80),Z5474,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u49 Z2530 49),(R (R Z7282 u64 64) u74 74),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3325⟩,⟨⟨Z1077,(R Z4843 u8 8),Z1077,Z1077⟩,⟨(R u109 Z1930 109),Z5753,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2713 113),(R Z7597 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1094 u87 87),(R Z4850 u8 8),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1964,Z5758,Z1964,Z1964⟩,⟨(R u113 Z2725 113),(R Z7602 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z191,(R Z4048 u8 8),Z191,Z191⟩,⟨Z1244,(R Z4974 u87 87),Z1244,Z1244⟩,⟨Z2094,Z6334,Z2094,Z2094⟩,Z2872⟩,⟨⟨Z463,(R Z4420 u87 87),Z463,Z463⟩,⟨(R u28 (R u26 Z1429 26) 28),Z5264,(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R u107 Z2276 107),Z6813,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z934 u90 90),(R Z4744 u8 8),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1678,Z5484,Z1678,Z1678⟩,⟨(R u113 Z2552 113),(R Z7402 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3816,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1128,(R Z4870 u8 8),Z1128,Z1128⟩,⟨Z2012,Z5791,Z2012,Z2012⟩,⟨Z2773,(R Z7652 u94 94),Z2773,Z2773⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z4104,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1306,Z5017,Z1306,Z1306⟩,⟨Z2178,(R Z6458 u94 94),Z2178,Z2178⟩,Z2888⟩,⟨⟨(R u107 Z558 107),Z4544,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1515 u77 77) u94 94),Z5298,(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R u45 Z2331 45),Z6874,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩,⟨⟨(R u28 Z991 28),(R Z4779 u8 8),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1779,(R Z5546 u87 87),Z1779,Z1779⟩,⟨(R u113 Z2605 113),(R Z7433 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1158,(R Z4889 u8 8),Z1158,Z1158⟩,⟨Z2043,Z5863,Z2043,Z2043⟩,⟨Z2815,(R Z7684 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R Z323 u8 8),Z4232,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u28 (R u26 Z1323 26) 28),Z5042,(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u107 Z2227 107),(R Z6588 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u126 Z2989 126)⟩,⟨⟨(R u80 Z758 80),Z4612,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1581,Z5326,Z1581,Z1581⟩,⟨(R u80 Z2480 80),Z7149,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3252⟩,⟨⟨(R u28 Z1007 28),(R (R Z4799 u8 8) u87 87),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1850,(R Z5585 u87 87),Z1850,Z1850⟩,⟨Z2653,(R Z7478 u64 64),Z2653,Z2653⟩,Z3589⟩⟩,⟨⟨⟨Z165,(R Z4002 u8 8),Z165,Z165⟩,⟨Z1208,Z4947,Z1208,Z1208⟩,⟨Z2076,(R (R Z6198 u74 74) u94 94),Z2076,Z2076⟩,⟨Z2844,(R Z7783 u94 94),Z2844,Z2844⟩⟩,⟨⟨Z385,Z4312,Z385,Z385⟩,⟨(R Z1410 u92 92),Z5218,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2244 43),(R Z6700 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u80 Z828 80),Z4692,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1611,Z5411,Z1611,Z1611⟩,⟨(R u113 Z2516 113),(R Z7236 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z1040 u92 92),(R (R Z4818 u8 8) u87 87),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1885,Z5720,Z1885,Z1885⟩,⟨Z2674,Z7539,Z2674,Z2674⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1099,(R Z4856 u8 8),Z1099,Z1099⟩,⟨(R Z1969 u6 6),Z5764,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2750,Z7609,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z206 1),Z4063,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1248 u87 87),Z4997,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2099,Z6356,Z2099,Z2099⟩,Z2876⟩,⟨⟨(R u43 Z519 43),Z4496,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u28 Z1433 28),Z5273,(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u45 Z2300 45),Z6823,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z959,(R Z4748 u8 8),Z959,Z959⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5500,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),(R Z7414 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u70 Z1137 70),(R Z4875 u8 8),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2020,Z5798,Z2020,Z2020⟩,⟨(R u126 Z2778 126),(R Z7656 u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u70 Z289 70),Z4120,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u28 (R u26 Z1311 26) 28),Z5022,(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨(R (R Z2203 u74 74) u110 110),Z6476,(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,Z2892⟩,⟨⟨(R u80 Z596 80),Z4564,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1521,Z5309,Z1521,Z1521⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7078,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3211⟩,⟨⟨Z995,(R Z4784 u8 8),Z995,Z995⟩,⟨Z1784,(R Z5554 u87 87),Z1784,Z1784⟩,⟨(R u113 Z2617 113),Z7442,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1162,(R Z4894 u8 8),Z1162,Z1162⟩,⟨Z2048,Z5984,Z2048,Z2048⟩,⟨Z2821,(R Z7703 u94 94),Z2821,Z2821⟩⟩,⟨⟨Z333,Z4244,Z333,Z333⟩,⟨(R u26 Z1327 26),Z5048,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2232 107),(R (R Z6598 u64 64) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4632,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1585,(R Z5336 u87 87),Z1585,Z1585⟩,⟨(R u49 Z2495 49),(R (R Z7193 u74 74) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3261⟩,⟨⟨Z1018,(R Z4804 u8 8),Z1018,Z1018⟩,⟨Z1858,Z5669,Z1858,Z1858⟩,⟨Z2661,(R Z7485 u64 64),Z2661,Z2661⟩,Z3614⟩⟩,⟨⟨⟨Z175,(R Z4016 u8 8),Z175,Z175⟩,⟨Z1216,Z4955,Z1216,Z1216⟩,⟨Z2080,(R Z6218 u74 74),Z2080,Z2080⟩,⟨Z2852,(R (R Z7790 u64 64) u94 94),Z2852,Z2852⟩⟩,⟨⟨Z389,Z4331,Z389,Z389⟩,⟨(R u28 (R u26 Z1415 26) 28),(R Z5225 u87 87),(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u43 Z2248 43),Z6779,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4712,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1622 u87 87),Z5465,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨Z2522,(R (R Z7247 u64 64) u74 74),Z2522,Z2522⟩,Z3307⟩,⟨⟨Z1057,(R (R Z4822 u8 8) u87 87),Z1057,Z1057⟩,⟨Z1889,Z5728,Z1889,Z1889⟩,⟨Z2681,Z7570,Z2681,Z2681⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1106,(R Z4861 u8 8),Z1106,Z1106⟩,⟨(R u70 Z1976 70),Z5774,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R Z2760 u62 62),Z7619,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u65 Z232 65),Z4082,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1252 u87 87),Z5003,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6404,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2880⟩,⟨⟨(R u107 Z542 107),Z4518,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1487,Z5280,Z1487,Z1487⟩,⟨(R u45 Z2311 45),(R Z6850 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3147 109)⟩,⟨⟨Z982,(R (R Z4770 u8 8) u87 87),Z982,Z982⟩,⟨Z1744,(R Z5527 u87 87),Z1744,Z1744⟩,⟨(R u49 Z2576 49),Z7419,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3831,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1150,(R Z4879 u8 8),Z1150,Z1150⟩,⟨Z2025,Z5813,Z2025,Z2025⟩,⟨Z2795,Z7663,Z2795,Z2795⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4206,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u26 Z1315 26),Z5026,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2213 43),Z6486,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2946⟩,⟨⟨(R u45 Z634 45),Z4576,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1573,Z5317,Z1573,Z1573⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7103,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z999,(R Z4790 u8 8),Z999,Z999⟩,⟨(R u107 Z1819 107),(R Z5561 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2639,(R Z7455 u94 94),Z2639,Z2639⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3918 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1166,(R Z4900 u8 8),Z1166,Z1166⟩,⟨Z2052,Z6112,Z2052,Z2052⟩,⟨(R Z2835 u87 87),(R Z7772 u94 94),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4258 u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1374,Z5198,Z1374,Z1374⟩,⟨(R u107 Z2236 107),(R Z6626 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z4652,(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1589,Z5377,Z1589,Z1589⟩,⟨(R u113 Z2508 113),(R Z7200 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u126 Z3293 126)⟩,⟨⟨Z1025,(R Z4808 u8 8),Z1025,Z1025⟩,⟨Z1869,Z5699,Z1869,Z1869⟩,⟨Z2665,Z7509,Z2665,Z2665⟩,Z3632⟩⟩,⟨⟨⟨Z182,(R Z4026 u8 8),Z182,Z182⟩,⟨(R Z1224 u8 8),Z4959,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2084,Z6302,Z2084,Z2084⟩,⟨(R Z2861 u64 64),(R (R Z7795 u64 64) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u80 (R u70 Z393 70) 80),(R Z4384 u87 87),(R u80 (R u70 Z393 70) 80),(R u80 (R u70 Z393 70) 80)⟩,⟨(R u28 Z1420 28),Z5247,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u43 Z2252 43),Z6788,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3099⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4735 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u28 Z1630 28),Z5469,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u49 Z2526 49),(R (R Z7262 u74 74) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3318⟩,⟨⟨Z1067,(R Z4839 u8 8),Z1067,Z1067⟩,⟨(R u109 Z1918 109),Z5744,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2700 49),(R Z7577 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1122,(R Z4865 u8 8),Z1122,Z1122⟩,⟨(R u70 Z1988 70),Z5782,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u126 Z2768 126),Z7628,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u70 Z276 70),Z4092,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1293,Z5013,Z1293,Z1293⟩,⟨Z2155,Z6428,Z2155,Z2155⟩,Z2884⟩,⟨⟨(R u107 Z551 107),Z4536,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1503,Z5287,Z1503,Z1503⟩,⟨(R u109 Z2323 109),(R (R Z6855 u64 64) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u126 Z3186 126)⟩,⟨⟨Z986,(R Z4775 u8 8),Z986,Z986⟩,⟨Z1768,(R Z5537 u87 87),Z1768,Z1768⟩,⟨(R u49 Z2591 49),Z7426,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1154,(R Z4884 u8 8),Z1154,Z1154⟩,⟨Z2032,Z5831,Z2032,Z2032⟩,⟨Z2804,Z7673,Z2804,Z2804⟩⟩,⟨⟨Z315,Z4216,Z315,Z315⟩,⟨(R u28 (R u26 Z1319 26) 28),Z5031,(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u43 Z2223 43),(R Z6574 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u126 Z2978 126)⟩,⟨⟨(R Z748 u16 16),Z4596,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1577,Z5321,Z1577,Z1577⟩,⟨(R (R Z2458 u16 16) u64 64),Z7125,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3242⟩,⟨⟨(R u28 Z1003 28),(R Z4794 u8 8),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1837,(R Z5573 u87 87),Z1837,Z1837⟩,⟨Z2649,(R Z7459 u94 94),Z2649,Z2649⟩,Z3545⟩⟩,⟨⟨⟨Z156,(R Z3990 u8 8),Z156,Z156⟩,⟨Z1201,Z4932,Z1201,Z1201⟩,⟨Z2060,(R Z6168 u64 64),Z2060,Z2060⟩,⟨(R Z2839 u87 87),(R Z7778 u94 94),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u80 (R u70 Z381 70) 80),Z4280,(R u80 (R u70 Z381 70) 80),(R u80 (R u70 Z381 70) 80)⟩,⟨Z1399,Z5213,Z1399,Z1399⟩,⟨(R u107 Z2240 107),(R Z6672 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z4672,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1599,Z5393,Z1599,Z1599⟩,⟨(R u113 Z2512 113),(R (R Z7218 u74 74) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3297⟩,⟨⟨Z1034,(R (R Z4814 u8 8) u87 87),Z1034,Z1034⟩,⟨Z1879,Z5712,Z1879,Z1879⟩,⟨Z2670,(R Z7533 u94 94),Z2670,Z2670⟩,Z3641⟩⟩,⟨⟨⟨Z187,(R Z4036 u8 8),Z187,Z187⟩,⟨Z1240,Z4963,Z1240,Z1240⟩,⟨Z2089,Z6320,Z2089,Z2089⟩,⟨Z2867,(R Z7822 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u80 Z397 80),(R Z4400 u87 87),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u28 (R u26 Z1425 26) 28),Z5257,(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u107 Z2272 107),Z6801,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3103 u92 92)⟩,⟨⟨(R Z930 u90 90),(R Z4740 u8 8),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1660,Z5476,Z1660,Z1660⟩,⟨(R u49 Z2532 49),(R Z7288 u74 74),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3328⟩,⟨⟨(R Z1089 u87 87),(R Z4844 u8 8),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1931 109),Z5754,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),(R Z7598 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3761,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1095,(R Z4853 u8 8),Z1095,Z1095⟩,⟨(R Z1965 u6 6),Z5760,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2726 113),(R Z7603 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z192,Z4056,Z192,Z192⟩,⟨Z1245,(R Z4975 u87 87),Z1245,Z1245⟩,⟨Z2096,Z6336,Z2096,Z2096⟩,Z2873⟩,⟨⟨(R u26 Z475 26),Z4476,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u28 Z1430 28),Z5267,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u107 Z2277 107),Z6814,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u45 Z3124 45)⟩,⟨⟨Z941,(R Z4745 u8 8),Z941,Z941⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5489,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2553 113),Z7406,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u70 Z1131 70),(R Z4871 u8 8),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2015,Z5792,Z2015,Z2015⟩,⟨(R u126 Z2774 126),(R Z7653 u94 94),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u70 Z285 70),Z4106,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u28 (R u26 Z1308 26) 28),Z5018,(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨Z2179,(R Z6460 u94 94),Z2179,Z2179⟩,Z2889⟩,⟨⟨Z565,Z4554,Z565,Z565⟩,⟨(R (R Z1516 u77 77) u94 94),Z5303,(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u45 Z2334 45),(R (R Z7044 u74 74) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩,⟨⟨Z992,(R Z4780 u8 8),Z992,Z992⟩,⟨Z1780,(R Z5550 u87 87),Z1780,Z1780⟩,⟨(R u113 Z2613 113),(R Z7435 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1159,(R Z4890 u8 8),Z1159,Z1159⟩,⟨Z2044,Z5867,Z2044,Z2044⟩,⟨Z2816,(R Z7698 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R Z324 u8 8),Z4234,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u26 Z1324 26),Z5043,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2228 107),(R Z6592 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z2996 u90 90)⟩,⟨⟨(R Z776 u77 77),Z4620,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1582,(R Z5332 u87 87),Z1582,Z1582⟩,⟨(R u80 Z2481 80),(R Z7189 u74 74),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3255⟩,⟨⟨Z1008,(R Z4801 u8 8),Z1008,Z1008⟩,⟨Z1851,Z5653,Z1851,Z1851⟩,⟨Z2654,Z7479,Z2654,Z2654⟩,Z3591⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4008 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1210,Z4948,Z1210,Z1210⟩,⟨Z2077,(R (R Z6200 u74 74) u94 94),Z2077,Z2077⟩,⟨Z2846,(R Z7784 u94 94),Z2846,Z2846⟩⟩,⟨⟨Z386,Z4322,Z386,Z386⟩,⟨(R Z1411 u92 92),Z5219,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2245 43),(R Z6708 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4696,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1614,Z5414,Z1614,Z1614⟩,⟨(R u113 Z2517 113),(R (R Z7239 u74 74) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z1041 u92 92),(R (R Z4819 u8 8) u87 87),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1886,Z5721,Z1886,Z1886⟩,⟨Z2675,Z7541,Z2675,Z2675⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1100,(R Z4858 u8 8),Z1100,Z1100⟩,⟨Z1970,Z5767,Z1970,Z1970⟩,⟨(R Z2756 u62 62),Z7612,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4064,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1249 u87 87),Z4998,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2100,(R Z6366 u94 94),Z2100,Z2100⟩,Z2877⟩,⟨⟨(R u43 Z525 43),Z4504,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1466,Z5276,Z1466,Z1466⟩,⟨(R u45 Z2301 45),Z6824,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨Z960,(R Z4750 u8 8),Z960,Z960⟩,⟨Z1731,(R Z5521 u87 87),Z1731,Z1731⟩,⟨(R u113 Z2557 113),Z7415,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u70 Z1140 70),(R Z4876 u8 8),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2021,Z5807,Z2021,Z2021⟩,⟨(R u126 Z2780 126),(R Z7657 u94 94),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4192,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u26 Z1312 26),Z5023,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R (R Z2204 u74 74) u110 110),Z6478,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u80 Z609 80),Z4568,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u26 Z1524 26),(R Z5313 u87 87),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7086 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z996,(R (R Z4785 u8 8) u87 87),Z996,Z996⟩,⟨(R u43 Z1789 43),(R Z5555 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,(R Z7443 u64 64),Z2626,Z2626⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1163,(R Z4895 u8 8),Z1163,Z1163⟩,⟨Z2049,(R Z5994 u94 94),Z2049,Z2049⟩,⟨Z2827,(R (R Z7704 u64 64) u94 94),Z2827,Z2827⟩⟩,⟨⟨Z335,Z4252,Z335,Z335⟩,⟨Z1360,Z5051,Z1360,Z1360⟩,⟨(R u107 Z2233 107),(R (R Z6599 u64 64) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4636,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1586,(R Z5339 u87 87),Z1586,Z1586⟩,⟨(R u49 Z2505 49),(R Z7194 u74 74),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3263⟩,⟨⟨Z1019,(R Z4805 u8 8),Z1019,Z1019⟩,⟨Z1859,Z5671,Z1859,Z1859⟩,⟨Z2662,(R Z7492 u94 94),Z2662,Z2662⟩,Z3618⟩⟩,⟨⟨⟨Z177,(R Z4018 u8 8),Z177,Z177⟩,⟨Z1219,Z4956,Z1219,Z1219⟩,⟨Z2081,Z6296,Z2081,Z2081⟩,⟨Z2853,(R Z7791 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u80 (R u70 Z390 70) 80),(R Z4378 u87 87),(R u80 (R u70 Z390 70) 80),(R u80 (R u70 Z390 70) 80)⟩,⟨(R u28 (R u26 Z1416 26) 28),(R Z5226 u87 87),(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u43 Z2249 43),Z6780,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3079⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4720,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1623 u87 87),Z5466,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2523 49),(R (R Z7257 u74 74) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3308⟩,⟨⟨Z1063,(R (R Z4823 u8 8) u87 87),Z1063,Z1063⟩,⟨Z1890,Z5733,Z1890,Z1890⟩,⟨(R u49 Z2682 49),Z7574,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,(R Z4862 u8 8),Z1108,Z1108⟩,⟨(R u70 Z1979 70),Z5775,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u126 Z2762 126),(R Z7622 u64 64),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u65 Z233 65),Z4083,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,Z5007,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6414 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2881⟩,⟨⟨(R u107 Z545 107),Z4520,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1488,Z5281,Z1488,Z1488⟩,⟨(R u109 Z2319 109),(R Z6851 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z983 u87 87),(R Z4772 u8 8),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1754,(R Z5531 u87 87),Z1754,Z1754⟩,⟨(R u49 Z2579 49),Z7420,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1151,(R Z4880 u8 8),Z1151,Z1151⟩,⟨Z2026,Z5818,Z2026,Z2026⟩,⟨Z2796,Z7664,Z2796,Z2796⟩⟩,⟨⟨(R u70 Z296 70),Z4208,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u26 Z1316 26),Z5028,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2214 43),(R Z6490 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u26 Z2956 26)⟩,⟨⟨Z724,Z4580,Z724,Z724⟩,⟨Z1574,Z5318,Z1574,Z1574⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7104,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3237⟩,⟨⟨(R u28 Z1000 28),(R Z4791 u8 8),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u107 Z1827 107),(R Z5562 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2645,(R Z7456 u94 94),Z2645,Z2645⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3974 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,(R Z4902 u8 8),Z1167,Z1167⟩,⟨Z2054,(R Z6136 u94 94),Z2054,Z2054⟩,⟨(R Z2836 u87 87),(R (R Z7775 u64 64) u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z351 u87 87),Z4266,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1377,Z5199,Z1377,Z1377⟩,⟨(R u107 Z2237 107),Z6638,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4656,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1590,Z5378,Z1590,Z1590⟩,⟨(R u113 Z2509 113),(R (R Z7201 u64 64) u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u126 Z3294 126)⟩,⟨⟨Z1027,(R Z4809 u8 8),Z1027,Z1027⟩,⟨Z1873,Z5701,Z1873,Z1873⟩,⟨Z2666,(R Z7511 u64 64),Z2666,Z2666⟩,Z3633⟩⟩,⟨⟨⟨Z184,(R Z4028 u8 8),Z184,Z184⟩,⟨(R Z1226 u8 8),Z4960,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2085,Z6304,Z2085,Z2085⟩,⟨(R Z2864 u64 64),(R (R Z7796 u64 64) u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u80 (R u70 Z394 70) 80),(R Z4388 u87 87),(R u80 (R u70 Z394 70) 80),(R u80 (R u70 Z394 70) 80)⟩,⟨(R u28 Z1421 28),Z5248,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u107 Z2269 107),Z6789,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3100 u92 92)⟩,⟨⟨(R u26 Z894 26),(R Z4736 u8 8),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u28 Z1636 28),Z5470,(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u49 Z2528 49),(R (R Z7263 u74 74) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3319⟩,⟨⟨Z1068,(R Z4840 u8 8),Z1068,Z1068⟩,⟨(R u109 Z1924 109),Z5746,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2708 113),(R Z7579 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3810,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u70 Z1124 70),(R Z4867 u8 8),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R Z1990 u110 110),Z5783,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u126 Z2769 126),(R Z7629 u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4096,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R Z1302 u90 90),Z5014,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2175,Z6434,Z2175,Z2175⟩,Z2885⟩,⟨⟨(R u107 Z554 107),Z4538,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1505,Z5288,Z1505,Z1505⟩,⟨(R u109 Z2325 109),Z6856,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u126 Z3189 126)⟩,⟨⟨(R Z988 u87 87),(R Z4776 u8 8),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1771,(R Z5538 u87 87),Z1771,Z1771⟩,⟨(R u113 Z2602 113),Z7428,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3489⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨Z1155,(R Z4885 u8 8),Z1155,Z1155⟩,⟨Z2035,Z5843,Z2035,Z2035⟩,⟨Z2807,Z7674,Z2807,Z2807⟩⟩,⟨⟨Z318,Z4220,Z318,Z318⟩,⟨(R u28 (R u26 Z1320 26) 28),Z5032,(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R u43 Z2224 43),(R Z6578 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u126 Z2983 126)⟩,⟨⟨(R Z749 u16 16),Z4600,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1578,Z5322,Z1578,Z1578⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7141 u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3244⟩,⟨⟨(R u28 Z1004 28),(R Z4795 u8 8),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1840,(R Z5576 u87 87),Z1840,Z1840⟩,⟨Z2650,(R (R Z7460 u64 64) u94 94),Z2650,Z2650⟩,Z3546⟩⟩,⟨⟨⟨Z161,(R Z3992 u8 8),Z161,Z161⟩,⟨Z1203,Z4933,Z1203,Z1203⟩,⟨Z2061,(R Z6176 u74 74),Z2061,Z2061⟩,⟨Z2840,(R Z7779 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u70 Z382 70),Z4284,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1403,Z5214,Z1403,Z1403⟩,⟨(R u107 Z2241 107),(R Z6688 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4676,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1602,Z5399,Z1602,Z1602⟩,⟨(R u113 Z2513 113),(R Z7223 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3298⟩,⟨⟨(R Z1036 u92 92),(R (R Z4815 u8 8) u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1880,Z5713,Z1880,Z1880⟩,⟨Z2671,(R Z7535 u94 94),Z2671,Z2671⟩,Z3652⟩⟩,⟨⟨⟨Z188,(R Z4038 u8 8),Z188,Z188⟩,⟨Z1241,Z4965,Z1241,Z1241⟩,⟨Z2091,Z6326,Z2091,Z2091⟩,⟨Z2869,Z7823,Z2869,Z2869⟩⟩,⟨⟨Z398,(R Z4404 u87 87),Z398,Z398⟩,⟨(R u28 (R u26 Z1426 26) 28),Z5258,(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R u107 Z2273 107),(R Z6809 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3104 u92 92)⟩,⟨⟨(R Z931 u90 90),(R Z4741 u8 8),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u80 Z1661 80),Z5477,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u113 Z2549 113),(R (R Z7292 u64 64) u74 74),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3337⟩,⟨⟨(R Z1090 u87 87),(R Z4845 u8 8),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1939,Z5755,Z1939,Z1939⟩,⟨(R u113 Z2718 113),(R Z7599 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1096,(R Z4854 u8 8),Z1096,Z1096⟩,⟨(R Z1966 u6 6),Z5762,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2731,(R (R Z7604 u64 64) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z193,Z4061,Z193,Z193⟩,⟨Z1246,(R Z4978 u87 87),Z1246,Z1246⟩,⟨Z2097,(R Z6346 u64 64),Z2097,Z2097⟩,Z2874⟩,⟨⟨(R u26 Z479 26),Z4484,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u28 Z1431 28),Z5268,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u107 Z2278 107),(R Z6820 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z957,(R Z4746 u8 8),Z957,Z957⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5490,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),Z7411,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u70 Z1133 70),(R Z4872 u8 8),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2017,Z5793,Z2017,Z2017⟩,⟨(R u126 Z2775 126),(R Z7654 u94 94),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4108,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u28 (R u26 Z1309 26) 28),Z5020,(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨Z2180,Z6462,Z2180,Z2180⟩,Z2890⟩,⟨⟨(R u28 Z579 28),Z4556,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R (R Z1517 u77 77) u94 94),Z5304,(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7069,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨Z993,(R Z4781 u8 8),Z993,Z993⟩,⟨Z1781,(R Z5551 u87 87),Z1781,Z1781⟩,⟨(R u113 Z2614 113),Z7436,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1160,(R Z4891 u8 8),Z1160,Z1160⟩,⟨Z2046,Z5972,Z2046,Z2046⟩,⟨Z2818,(R Z7700 u94 94),Z2818,Z2818⟩⟩,⟨⟨(R Z325 u8 8),Z4236,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u26 Z1325 26),Z5044,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2229 107),(R Z6594 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2999⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4624,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1583,(R Z5333 u87 87),Z1583,Z1583⟩,⟨(R Z2482 u110 110),(R Z7190 u74 74),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3258⟩,⟨⟨(R u28 Z1009 28),(R Z4802 u8 8),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1853,Z5664,Z1853,Z1853⟩,⟨Z2659,Z7483,Z2659,Z2659⟩,Z3595⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4010 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1212,(R Z4952 u87 87),Z1212,Z1212⟩,⟨Z2078,(R Z6204 u74 74),Z2078,Z2078⟩,⟨Z2847,(R (R Z7786 u64 64) u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u80 Z387 80),Z4326,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1412,(R Z5223 u87 87),Z1412,Z1412⟩,⟨(R u43 Z2246 43),(R Z6739 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3052⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4700,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1617,(R Z5426 u87 87),Z1617,Z1617⟩,⟨(R u113 Z2518 113),(R Z7242 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R u126 Z3305 126)⟩,⟨⟨Z1042,(R (R Z4820 u8 8) u87 87),Z1042,Z1042⟩,⟨Z1887,Z5722,Z1887,Z1887⟩,⟨Z2676,Z7543,Z2676,Z2676⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1102,(R Z4859 u8 8),Z1102,Z1102⟩,⟨Z1972,Z5769,Z1972,Z1972⟩,⟨Z2757,Z7613,Z2757,Z2757⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4068 u87 87),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1250 u87 87),Z4999,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2101,(R Z6368 u94 94),Z2101,Z2101⟩,Z2878⟩,⟨⟨(R u43 Z530 43),Z4512,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1468,Z5277,Z1468,Z1468⟩,⟨(R u45 Z2309 45),Z6825,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z970,(R Z4768 u8 8),Z970,Z970⟩,⟨Z1742,(R Z5522 u87 87),Z1742,Z1742⟩,⟨(R u113 Z2558 113),Z7417,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1143 u94 94),(R Z4877 u8 8),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2022,Z5810,Z2022,Z2022⟩,⟨Z2783,(R Z7658 u94 94),Z2783,Z2783⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4196,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u26 Z1313 26),Z5024,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R (R Z2206 u74 74) u110 110),Z6480,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z615 u74 74) u92 92),Z4570,(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,⟨(R u26 Z1530 26),Z5315,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7092,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u28 Z997 28),(R Z4788 u8 8),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u107 Z1815 107),(R Z5556 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2628,(R Z7453 u94 94),Z2628,Z2628⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1164,(R Z4897 u8 8),Z1164,Z1164⟩,⟨Z2050,(R Z6028 u64 64),Z2050,Z2050⟩,⟨Z2830,Z7707,Z2830,Z2830⟩⟩,⟨⟨(R Z347 u87 87),Z4254,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u28 Z1362 28),Z5053,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u107 Z2234 107),(R (R Z6600 u64 64) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u43 Z3015 43)⟩,⟨⟨(R u80 Z809 80),Z4640,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1587,Z5368,Z1587,Z1587⟩,⟨(R u113 Z2506 113),(R Z7196 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u126 Z3291 126)⟩,⟨⟨Z1021,(R Z4806 u8 8),Z1021,Z1021⟩,⟨Z1862,Z5677,Z1862,Z1862⟩,⟨Z2663,(R Z7503 u94 94),Z2663,Z2663⟩,Z3619⟩⟩,⟨⟨⟨Z178,(R Z4020 u8 8),Z178,Z178⟩,⟨(R Z1222 u8 8),Z4957,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2082,Z6298,Z2082,Z2082⟩,⟨Z2856,(R Z7792 u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u70 Z391 70),(R Z4380 u87 87),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u28 (R u26 Z1417 26) 28),(R Z5230 u87 87),(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨(R u43 Z2250 43),Z6781,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3089⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4728,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1624 u87 87),Z5467,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2524 49),(R (R Z7258 u74 74) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3310⟩,⟨⟨Z1064,(R (R Z4825 u8 8) u87 87),Z1064,Z1064⟩,⟨(R u45 Z1892 45),Z5738,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2688 49),Z7575,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1110,(R Z4863 u8 8),Z1110,Z1110⟩,⟨(R u70 Z1982 70),Z5779,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2763,Z7623,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z239 65),Z4084,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1255 26),Z5008,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6416 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2882⟩,⟨⟨(R u107 Z547 107),Z4524,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1489,Z5282,Z1489,Z1489⟩,⟨(R u109 Z2320 109),(R Z6852 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z984 u87 87),(R Z4773 u8 8),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1755,(R Z5532 u87 87),Z1755,Z1755⟩,⟨(R u49 Z2588 49),(R Z7422 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3859,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1152,(R Z4882 u8 8),Z1152,Z1152⟩,⟨Z2028,Z5819,Z2028,Z2028⟩,⟨Z2797,Z7667,Z2797,Z2797⟩⟩,⟨⟨Z300,Z4210,Z300,Z300⟩,⟨(R u26 Z1317 26),Z5029,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2221 43),(R Z6492 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u26 Z2962 26)⟩,⟨⟨(R Z746 u16 16),Z4588,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1575,Z5319,Z1575,Z1575⟩,⟨Z2435,(R Z7109 u94 94),Z2435,Z2435⟩,Z3239⟩,⟨⟨Z1001,(R Z4792 u8 8),Z1001,Z1001⟩,⟨(R u107 Z1828 107),(R Z5571 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2646,(R Z7457 u94 94),Z2646,Z2646⟩,Z3536⟩⟩,⟨⟨⟨Z139,(R Z3976 u8 8),Z139,Z139⟩,⟨Z1168,Z4922,Z1168,Z1168⟩,⟨Z2055,Z6156,Z2055,Z2055⟩,⟨(R Z2837 u87 87),(R Z7776 u94 94),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z352 u87 87),Z4270,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1397,Z5203,Z1397,Z1397⟩,⟨(R u107 Z2238 107),(R Z6652 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4660,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1591,Z5381,Z1591,Z1591⟩,⟨(R u113 Z2510 113),(R (R Z7206 u74 74) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3295⟩,⟨⟨Z1028,(R Z4810 u8 8),Z1028,Z1028⟩,⟨Z1875,Z5708,Z1875,Z1875⟩,⟨Z2667,Z7517,Z2667,Z2667⟩,Z3635⟩⟩,⟨⟨⟨Z185,(R Z4032 u8 8),Z185,Z185⟩,⟨Z1238,Z4961,Z1238,Z1238⟩,⟨Z2087,(R Z6314 u94 94),Z2087,Z2087⟩,⟨(R Z2865 u64 64),Z7797,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u70 Z395 70),(R Z4392 u87 87),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u28 Z1423 28),Z5249,(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u107 Z2270 107),Z6794,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3101 u92 92)⟩,⟨⟨Z906,(R (R Z4737 u8 8) u87 87),Z906,Z906⟩,⟨(R (R Z1649 u16 16) u64 64),Z5473,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),(R (R (R Z7264 u64 64) u74 74) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3322⟩,⟨⟨Z1076,(R Z4841 u8 8),Z1076,Z1076⟩,⟨(R u109 Z1925 109),Z5749,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2712 113),Z7583,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3811,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1125,(R Z4868 u8 8),Z1125,Z1125⟩,⟨Z1996,Z5785,Z1996,Z1996⟩,⟨(R u126 Z2771 126),(R Z7631 u64 64),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4100,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R Z1304 u90 90),Z5015,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2176,Z6436,Z2176,Z2176⟩,Z2886⟩,⟨⟨(R u107 Z556 107),Z4540,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1507,Z5291,Z1507,Z1507⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6865,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,(R u126 Z3195 126)⟩,⟨⟨Z989,(R Z4777 u8 8),Z989,Z989⟩,⟨Z1774,(R Z5541 u87 87),Z1774,Z1774⟩,⟨(R u113 Z2603 113),Z7429,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1156,(R Z4886 u8 8),Z1156,Z1156⟩,⟨Z2038,Z5854,Z2038,Z2038⟩,⟨Z2809,Z7678,Z2809,Z2809⟩⟩,⟨⟨Z320,Z4224,Z320,Z320⟩,⟨(R u28 (R u26 Z1321 26) 28),Z5037,(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u43 Z2225 43),(R Z6580 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u126 Z2984 126)⟩,⟨⟨Z750,Z4604,Z750,Z750⟩,⟨Z1579,Z5323,Z1579,Z1579⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7142 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3246⟩,⟨⟨Z1005,(R Z4796 u8 8),Z1005,Z1005⟩,⟨Z1844,(R Z5578 u87 87),Z1844,Z1844⟩,⟨Z2651,Z7464,Z2651,Z2651⟩,Z3547⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z3994 u8 8) u87 87),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1205,Z4937,Z1205,Z1205⟩,⟨Z2063,(R Z6182 u74 74),Z2063,Z2063⟩,⟨Z2841,(R (R Z7781 u64 64) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u70 Z383 70),Z4294,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1404,Z5215,Z1404,Z1404⟩,⟨Z2242,Z6694,Z2242,Z2242⟩,(R u107 Z3041 107)⟩,⟨⟨(R u80 Z820 80),Z4680,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1605,Z5402,Z1605,Z1605⟩,⟨(R u113 Z2514 113),(R (R Z7229 u74 74) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z1037 u92 92),(R (R Z4816 u8 8) u87 87),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1882,Z5716,Z1882,Z1882⟩,⟨Z2672,(R Z7536 u94 94),Z2672,Z2672⟩,Z3654⟩⟩,⟨⟨⟨Z189,(R Z4040 u8 8),Z189,Z189⟩,⟨Z1242,(R Z4969 u87 87),Z1242,Z1242⟩,⟨Z2092,Z6328,Z2092,Z2092⟩,⟨Z2870,Z7833,Z2870,Z2870⟩⟩,⟨⟨(R u80 Z399 80),(R Z4408 u87 87),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u28 (R u26 Z1427 26) 28),Z5259,(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u107 Z2274 107),Z6811,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3105⟩,⟨⟨Z932,(R Z4742 u8 8),Z932,Z932⟩,⟨(R u80 Z1671 80),Z5481,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u113 Z2550 113),Z7399,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3351⟩,⟨⟨(R Z1091 u87 87),(R Z4846 u8 8),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1943,Z5756,Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R Z7600 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27179 ok27179)
