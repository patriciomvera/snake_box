import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s38273 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 738667308461096972) (lf 57349)) (node (lf 88521357598865) (lf 1116987276527599660) (lf 846774590507466800) (lf 88521357598865)) (node (lf 12953575583) (lf 12214255644) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 9371873831031705026614) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605864921497911300) (lf 3440961) (lf 7010510423617259749390) (lf 79791760605864921497911300)) (node (lf 57728186064937) (lf 1008922875703066708) (lf 8707800059272789360708) (lf 57728186064937)) (node (lf 57729259987013) (lf 7600833264370896437278) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757368004648) (lf 9150593983432754987092) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 113809185431691) (lf 3285391) (lf 1062939682751217700) (lf 113809185431691)) (node (lf 12819193999) (lf 819734302119346192) (lf 12819193999) (lf 12819193999)) (node (lf 131405532717199) (lf 8265006128515753967656) (lf 131405532717199) (lf 131405532717199)) (node (lf 17114718415) (lf 1071972721200316458) (lf 17114718415) (lf 17114718415))) (node (node (lf 2080579607) (lf 1116999920173121560) (lf 8707664933691781955620) (lf 2080579607)) (node (lf 66524279021593) (lf 123155503644696) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023575) (lf 105565330604086) (lf 2023575) (lf 2023575)) (node (lf 8255332411) (lf 765686707202113544) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1597579) (lf 3490077) (lf 7674611223571009454092) (lf 1597579)) (node (lf 319523) (lf 15033720928) (lf 1044938474622779440) (lf 319523)) (node (lf 35738356260913) (lf 1116992771199516700) (lf 35738356260913) (lf 35738356260913)) (node (lf 106994141370981130044981282) (lf 1008908577555447866) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379382255801213173892) (lf 3375437) (lf 765699907515662356) (lf 7379382255801213173892)) (node (lf 10994736881380184383522) (lf 9150269686876188377104) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128106595131529) (lf 819741998700740638) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835670185) (lf 1004396184787566604) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 26939175837705) (lf 3359103) (lf 104464342564912) (lf 26939175837705)) (node (lf 11215908654132547092496) (lf 9150485859658302554128) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750363153) (lf 9371954888128416448552) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315699) (lf 122608297689144) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573011789929414664) (lf 113254932439068) (lf 6936741474914936373286) (lf 10330573011789929414664)) (node (lf 105016045559987) (lf 9150449835259330035736) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564368537) (lf 109964048269376) (lf 14564368537) (lf 14564368537)) (node (lf 15906611389) (lf 1044909887320424456) (lf 15906611389) (lf 15906611389)))) (node (node (node (lf 10000343173) (lf 3227943) (lf 7010564465713276665868) (lf 10000343173)) (node (lf 1026913085091496068) (lf 864793393975787578) (lf 1099005860212703280) (lf 1026913085091496068)) (node (lf 1597507) (lf 927851479636181020) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 9371846814931498893376) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476885643) (lf 3408215) (lf 747678905225494548) (lf 11476885643)) (node (lf 59926403964965) (lf 9150296708473952649232) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893197963) (lf 954849988058906654) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 116009886548010) (lf 15772246187) (lf 15772246187))) (node (node (lf 114909770817677) (lf 878296495001272336) (lf 1044938478381236284) (lf 114909770817677)) (node (lf 8929061901273685835922) (lf 954846689523630104) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728659) (lf 7822239236948668891180) (lf 1728659) (lf 1728659)) (node (lf 7986896951) (lf 8781280757807751200776) (lf 7986896951) (lf 7986896951))) (node (node (lf 1946378251) (lf 900827138461597726) (lf 7231979452087373643814) (lf 1946378251)) (node (lf 9224227823600260169882) (lf 9371954879332323426328) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608356753915930) (lf 17046683724) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1148553160883421374) (lf 720654015100207116) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 10134560903) (lf 3178809) (lf 9002866868873060663308) (lf 10134560903)) (node (lf 31338833174565) (lf 1144021520621748288) (lf 1071986461069115448) (lf 31338833174565)) (node (lf 117111478853765) (lf 1144030862041055260) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 9371873840927309676616) (lf 1892455) (lf 1892455))) (node (node (lf 774698310208405636) (lf 3539297) (lf 846758097833099284) (lf 774698310208405636)) (node (lf 130303739125925) (lf 774698305845559312) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114897932) (lf 11274911784) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826438324303) (lf 116009617195046) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46730922074131) (lf 1144003925214478352) (lf 7231889378995314442276) (lf 46730922074131)) (node (lf 135802505322663) (lf 6715389545532692463640) (lf 135802505322663) (lf 135802505322663)) (node (lf 679959) (lf 9371846803936382615596) (lf 679959) (lf 679959)) (node (lf 8121131065) (lf 936836692550746120) (lf 8121131065) (lf 8121131065))) (node (node (lf 10478164998020038557708) (lf 900827139132686376) (lf 855777391849963562) (lf 10478164998020038557708)) (node (lf 35738356244511) (lf 92364077334556) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321741) (lf 9371783759039157452854) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 738678309214519308) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 7674584201973245181964) (lf 77978150488493595035746308)) (node (lf 123705863954577) (lf 13087719478) (lf 1098976173398310960) (lf 123705863954577)) (node (lf 105015911309471) (lf 622620) (lf 105015911309471) (lf 105015911309471)) (node (lf 1013431976714764496) (lf 9371954895824997842998) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 84122371432583) (lf 3178821) (lf 936826793187737614) (lf 84122371432583)) (node (lf 128104447402149) (lf 1144030866671910996) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 9371720695450234617886) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757233557544) (lf 1004392885984198664) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 13892722831) (lf 3195253) (lf 846768000148668454) (lf 13892722831)) (node (lf 16040583335) (lf 7379535378184181071888) (lf 16040583335) (lf 16040583335)) (node (lf 8781650092566125265038) (lf 7600959370658021179432) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906709713) (lf 14965735472) (lf 15906709713) (lf 15906709713))) (node (node (lf 10268893331) (lf 107213658325020) (lf 1071946878650089508) (lf 10268893331)) (node (lf 11511308769138242289688) (lf 7379517368183718068248) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 5973385289) (lf 116560447045686) (lf 5973385289) (lf 5973385289)) (node (lf 2056379) (lf 846751500763267080) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1089541) (lf 3440927) (lf 801717702841729036) (lf 1089541)) (node (lf 1368227) (lf 17046986878) (lf 882809985133166640) (lf 1368227)) (node (lf 4362592305) (lf 954865381221548060) (lf 4362592305) (lf 4362592305)) (node (lf 1876163) (lf 9150512904345811009594) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793767399556) (lf 3490125) (lf 846764700808478740) (lf 7379454317793767399556)) (node (lf 11611234443) (lf 774698303697944592) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443769540) (lf 7084387480700872769566) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 122604942196748) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389073414974177288) (lf 3178881) (lf 129753110380592) (lf 10035389073414974177288)) (node (lf 1369129474381381648) (lf 1143993478645645328) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 14027448465) (lf 105564659515436) (lf 14027448465) (lf 14027448465)) (node (lf 1675403390463279188) (lf 1062965523287736382) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 88520954929301) (lf 123158389325852) (lf 1044926379994775590) (lf 88520954929301)) (node (lf 103916399648923) (lf 9371846792941266337816) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711885001) (lf 123158187999296) (lf 16711885001) (lf 16711885001)) (node (lf 137454792966332) (lf 8560136001704948105224) (lf 137454792966332) (lf 137454792966332)))) (node (node (node (lf 11074117765) (lf 3244331) (lf 936825693676175372) (lf 11074117765)) (node (lf 10846928731713944436742) (lf 954870335869190202) (lf 1062947375842525234) (lf 10846928731713944436742)) (node (lf 1630403) (lf 1144024264971190300) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1144019866924712000) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143932939) (lf 3539287) (lf 765693304271880212) (lf 42333143932939)) (node (lf 33538393350181) (lf 7084306408210998558736) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388921869) (lf 7822347315643144585246) (lf 44535388921869) (lf 44535388921869)) (node (lf 1639370194860933164) (lf 129757338665068) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 936836693155233932) (lf 13087408144) (lf 1099005863165591656) (lf 936836693155233932)) (node (lf 65424767508531) (lf 6346391613663047041048) (lf 65424767508531) (lf 65424767508531)) (node (lf 102762089264516544363790356) (lf 7379535393577343860780) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130803) (lf 7674485120582419595272) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959676955) (lf 1008895937332641822) (lf 855777391849898026) (lf 3959676955)) (node (lf 33539064438813) (lf 10603446300) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810587) (lf 139651802185806) (lf 1810587) (lf 1810587)) (node (lf 8120967233) (lf 7674485122781442850828) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 11208417415) (lf 3326265) (lf 8781587004781436207116) (lf 11208417415)) (node (lf 26940786663433) (lf 1008916280780783688) (lf 7674728343549600366652) (lf 26940786663433)) (node (lf 8412670170696942895236) (lf 92369580261406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 9150593976835685220424) (lf 7449927719) (lf 7449927719))) (node (node (lf 94567463469188) (lf 3342691) (lf 7231970434992514236436) (lf 94567463469188)) (node (lf 103915460010125) (lf 9150359758868735950864) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523139599) (lf 136350717116456) (lf 44535523139599) (lf 44535523139599)) (node (lf 1648386740300103758) (lf 122606955397162) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 10182981044251920580612) (lf 774708756306296856) (lf 8781415881189735350308) (lf 10182981044251920580612)) (node (lf 1107986125593821334) (lf 7600833261072361553944) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777875) (lf 1116987273641558060) (lf 1777875) (lf 1777875)) (node (lf 113643491687329514818043960) (lf 738665109437841416) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10551960982613777399822) (lf 1144021519011135528) (lf 1098971775351849002) (lf 10551960982613777399822)) (node (lf 69823350956063) (lf 1116985074618007580) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241755165) (lf 7600959378354602573878) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 87970325921804) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 747674507178983436) (lf 1335429)) (node (lf 123708011454617) (lf 12886237248) (lf 114354578456624) (lf 123708011454617)) (node (lf 140200551866527) (lf 16643981340) (lf 140200551866527) (lf 140200551866527)) (node (lf 1013431976446263456) (lf 9150449853951027707962) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 84122371432581) (lf 3293509) (lf 7231970431693979353102) (lf 84122371432581)) (node (lf 127554691580068) (lf 1144050657881211000) (lf 127554691580068) (lf 127554691580068)) (node (lf 99135164195684672269221896) (lf 109961766567966) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835915945) (lf 122604673695752) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7600770206283894702214) (lf 3252619) (lf 846770199171924010) (lf 7600770206283894702214)) (node (lf 130854635782310) (lf 7379562399781945344016) (lf 130854635782310) (lf 130854635782310)) (node (lf 53331750412365) (lf 1008898681950797864) (lf 53331750412365) (lf 53331750412365)) (node (lf 15973810384) (lf 122608297689136) (lf 15973810384) (lf 15973810384))) (node (node (lf 10671546515) (lf 1597468) (lf 8560136017098110894116) (lf 10671546515)) (node (lf 67624193466427) (lf 9371765728147973521432) (lf 67624193466427) (lf 67624193466427)) (node (lf 8120967257) (lf 105565599039546) (lf 8120967257) (lf 8120967257)) (node (lf 16846315707) (lf 1062924286098276360) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 882782497342357516) (lf 4630585349)) (node (lf 10773096719422698307588) (lf 900827140072210486) (lf 1098982770468175920) (lf 10773096719422698307588)) (node (lf 4362543153) (lf 900825483422728220) (lf 4362543153) (lf 4362543153)) (node (lf 1925315) (lf 9150593969139103825978) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 3457359) (lf 1062937482922655764) (lf 2885804043)) (node (lf 8633913990596238000266) (lf 864770297587531792) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769480) (lf 9371783745845017919518) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 950363984375562252) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724190736521) (lf 107215269134371) (lf 103364830920760) (lf 79724190736521)) (node (lf 11289920813158002606098) (lf 711652306021744664) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15101206673) (lf 116559775957036) (lf 15101206673) (lf 15101206673)) (node (lf 16712114405) (lf 6272523563778688778248) (lf 16712114405) (lf 16712114405))) (node (node (lf 720660063086346376) (lf 774708756708950046) (lf 1044926379994841126) (lf 720660063086346376)) (node (lf 105015911276715) (lf 7822347312344609701912) (lf 105015911276715) (lf 105015911276715)) (node (lf 761931) (lf 116561655005256) (lf 761931) (lf 761931)) (node (lf 8523833407) (lf 8707718961494147710984) (lf 8523833407) (lf 8523833407)))) (node (node (node (lf 13221798021) (lf 3244337) (lf 7231970430594467725324) (lf 13221798021)) (node (lf 12282306727) (lf 1144016570873266234) (lf 855787287454646328) (lf 12282306727)) (node (lf 55530505183301) (lf 136347495530524) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638241477) (lf 9150539929242110165056) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957888517) (lf 3539291) (lf 81367618945044) (lf 24740957888517)) (node (lf 59927477755949) (lf 7822176171160722800656) (lf 59927477755949) (lf 59927477755949)) (node (lf 59928820162629) (lf 8265096195010743402526) (lf 59928820162629) (lf 59928820162629)) (node (lf 1639370194458083372) (lf 116009483042852) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 1543675923) (lf 878307490117713936) (lf 6936723459416915230756) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 9150296712871999160344) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8117540287063797563540) (lf 8264979109117012951084) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783987) (lf 666607514862911496) (lf 17114783987) (lf 17114783987))) (node (node (lf 12550627475) (lf 1116999920575774750) (lf 1062942977795948586) (lf 12550627475)) (node (lf 1423172670715166748) (lf 86866519113756) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 2056403) (lf 136354475212896) (lf 2056403) (lf 2056403)) (node (lf 3162371) (lf 666609713886167052) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13745036271623) (lf 3506491) (lf 765699907113009166) (lf 13745036271623)) (node (lf 57727112241161) (lf 116559171977292) (lf 8560226102284798001212) (lf 57727112241161)) (node (lf 98531217785703672605851654) (lf 9150341752166807830558) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 1117009263874179148) (lf 15638257863) (lf 15638257863))) (node (node (lf 17043571204103) (lf 3309929) (lf 8707718968091217477652) (lf 17043571204103)) (node (lf 846771849111306380) (lf 105562780467216) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028197556239) (lf 9150404808059149271080) (lf 61028197556239) (lf 61028197556239)) (node (lf 1958123) (lf 950362886877184042) (lf 1958123) (lf 1958123))) (node (node (lf 117108257235077) (lf 878301993096364056) (lf 855774093315014692) (lf 117108257235077)) (node (lf 35737953558553) (lf 9371720692151699734552) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777815) (lf 9371873825534146887724) (lf 1777815) (lf 1777815)) (node (lf 136905708437736) (lf 8560027915313891016712) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88521357582479) (lf 878301994438541356) (lf 8560136020396645777450) (lf 88521357582479)) (node (lf 69823216672799) (lf 837764092583575580) (lf 69823216672799) (lf 69823216672799)) (node (lf 794719) (lf 927841584031563830) (lf 794719) (lf 794719)) (node (lf 3326221) (lf 936836692819181580) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335431) (lf 3375389) (lf 765688906225369100) (lf 1335431)) (node (lf 1008911880453079192) (lf 1335372) (lf 134148203675696) (lf 1008911880453079192)) (node (lf 17114325151) (lf 100060658843676) (lf 17114325151) (lf 17114325151)) (node (lf 942183) (lf 8265042167208377647162) (lf 942183) (lf 942183))) (node (node (lf 110511187435657) (lf 3408201) (lf 8781496933888400261134) (lf 110511187435657)) (node (lf 127554691563656) (lf 83572547584016) (lf 127554691563656) (lf 127554691563656)) (node (lf 114912455614601) (lf 123155906297886) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899561) (lf 87970326142988) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 44531361898509) (lf 3539321) (lf 1062942981286101034) (lf 44531361898509)) (node (lf 35737416605737) (lf 9371810759746200797200) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412305) (lf 9150512894450206359592) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896691) (lf 134154579509296) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 107215269134364) (lf 8560145024297365651492) (lf 1253401)) (node (lf 34638576115755) (lf 9150422813661565763608) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901657) (lf 116560715481146) (lf 8120901657) (lf 8120901657)) (node (lf 16846266557) (lf 7674647250169005228040) (lf 16846266557) (lf 16846266557)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 1071933684510490636) (lf 2483200005)) (node (lf 95119098552453) (lf 1008913531129298998) (lf 1071964470836232240) (lf 95119098552453)) (node (lf 106115624304800) (lf 1008911876090232860) (lf 106115624304800) (lf 106115624304800)) (node (lf 7315726437) (lf 7600959383852160712768) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624254603) (lf 3424597) (lf 738671705970737172) (lf 13624254603)) (node (lf 26941055131661) (lf 1116971880478375952) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167996939) (lf 7822320294045380313118) (lf 5167996939) (lf 5167996939)) (node (lf 16846282987) (lf 122606285078542) (lf 16846282987) (lf 16846282987))) (node (node (lf 114908697059465) (lf 107212047613968) (lf 129753110380600) (lf 114908697059465)) (node (lf 837769598262853778) (lf 819738698689249304) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 679955) (lf 6863008545114027376684) (lf 679955) (lf 679955)) (node (lf 1117027414004498644) (lf 6936606350433440595976) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 972865490711117960) (lf 819744752982736926) (lf 8560136018197622521894) (lf 972865490711117960)) (node (lf 9224227824150620029098) (lf 8265096191712208519192) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 679963) (lf 13825065036) (lf 679963) (lf 679963)) (node (lf 115457101795695841518534718) (lf 8560226073697495678984) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2617368583) (lf 3195187) (lf 8781496932788888633356) (lf 2617368583)) (node (lf 15503646887) (lf 107215269232704) (lf 1062952873400696888) (lf 15503646887)) (node (lf 97926681079912863791333380) (lf 1117005965339246620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 1117002666804346952) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017446539126980612) (lf 3440993) (lf 1062930883168043028) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 94567664025616) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 9372062969021915398174) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676909) (lf 950363985986175012) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 1116971880478433296) (lf 6567806592340562624548) (lf 10403094675)) (node (lf 105015642841255) (lf 7084306412609045069848) (lf 105015642841255) (lf 105015642841255)) (node (lf 729171) (lf 7600959372857044434988) (lf 729171) (lf 729171)) (node (lf 9372063017957968363702) (lf 765699906710355976) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10478020865789331144716) (lf 11274838056) (lf 6936777505910978658346) (lf 10478020865789331144716)) (node (lf 12953559213) (lf 1144001175226662940) (lf 12953559213) (lf 12953559213)) (node (lf 2056347) (lf 7600896327959819272246) (lf 2056347) (lf 2056347)) (node (lf 3252619) (lf 7231790286609372577804) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40134926016521) (lf 3277117) (lf 6272631653468280750094) (lf 40134926016521)) (node (lf 31338833158153) (lf 139648916504652) (lf 8781713131959281877052) (lf 31338833158153)) (node (lf 13893165191) (lf 6862963501421172195358) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 9150539936938691559502) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789794823) (lf 3244397) (lf 90170691354660) (lf 43432789794823)) (node (lf 1062952877763625100) (lf 116557896908816) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100949364644900102929465358) (lf 7379562412976084877352) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718415) (lf 950367284923760682) (lf 17114718415) (lf 17114718415))) (node (node (lf 116558232961156) (lf 107212584878104) (lf 1071946878650023972) (lf 116558232961156)) (node (lf 66524279136281) (lf 109961363914776) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023647) (lf 9150593961442522431532) (lf 2023647) (lf 2023647)) (node (lf 136905574121688) (lf 7010510420318724866056) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 8191210140627843104918) (lf 954857689941966892) (lf 8707718980185845383210) (lf 8191210140627843104918)) (node (lf 140200686117051) (lf 954857684640038940) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843423) (lf 1144014369366573110) (lf 1843423) (lf 1843423)) (node (lf 3326223) (lf 1098966279404814348) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 90117) (lf 3522833) (lf 6936714439023520940044) (lf 90117)) (node (lf 106113677910169) (lf 1116999921515298860) (lf 855781789896425520) (lf 106113677910169)) (node (lf 17114341567) (lf 12482723868) (lf 17114341567) (lf 17114341567)) (node (lf 12986944728738600517712) (lf 8265096208204882935862) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 79791760605869319544422404) (lf 3473729) (lf 765690005200125966) (lf 79791760605869319544422404)) (node (lf 57727649128457) (lf 1008922877850550356) (lf 9003074071839315427408) (lf 57727649128457)) (node (lf 40136939708425) (lf 7822194193255813709854) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282128667113555558440) (lf 9371954912317672259668) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9731956871) (lf 3342703) (lf 1098968479770247204) (lf 9731956871)) (node (lf 16040583339) (lf 9150404794865009737744) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092566125297862) (lf 9150449844055423057960) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040960233) (lf 1098994318964588586) (lf 16040960233) (lf 16040960233))) (node (node (lf 3691192343) (lf 1144021517937393688) (lf 846766893926121508) (lf 3691192343)) (node (lf 11511056563710617518104) (lf 136349643374616) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 9076798002143725928598) (lf 109963377180726) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2089211) (lf 6936741458422261956616) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335443) (lf 3522845) (lf 8560054939110678544396) (lf 1335443)) (node (lf 352291) (lf 15033983072) (lf 1062952873400696880) (lf 352291)) (node (lf 4362592317) (lf 1144014369366392860) (lf 4362592317) (lf 4362592317)) (node (lf 1892581) (lf 1116994970222952506) (lf 1892581) (lf 1892581))) (node (node (lf 7379454313395251101828) (lf 3391821) (lf 87970862727188) (lf 7379454313395251101828)) (node (lf 10994736873683535806474) (lf 9371630615761105649680) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107668971721) (lf 7822239229252087496734) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150634525732254580904) (lf 122604942131212) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 44531361882121) (lf 3383707) (lf 107762877497392) (lf 44531361882121)) (node (lf 1369129474381414440) (lf 9371846788543219826704) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 123709085573321) (lf 9372062974519473537064) (lf 123709085573321) (lf 123709085573321)) (node (lf 9224480056519836713138) (lf 127558314950712) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028832560988180) (lf 113260637044764) (lf 91263223595046) (lf 10330573028832560988180)) (node (lf 105016045559979) (lf 7822320290746845429784) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101272265) (lf 12885524544) (lf 15101272265) (lf 15101272265)) (node (lf 137455329968348) (lf 7010609499510527197192) (lf 137455329968348) (lf 137455329968348)))) (node (node (node (lf 11074084997) (lf 3326247) (lf 846753699786588172) (lf 11074084997)) (node (lf 1026915284114751620) (lf 878307492936286266) (lf 1071986461069115440) (lf 1026915284114751620)) (node (lf 565315) (lf 954873077803057180) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 927847081589702720) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624500363) (lf 3424599) (lf 6936723450620822208532) (lf 13624500363)) (node (lf 33538124898317) (lf 9371657637358869921808) (lf 33538124898317) (lf 33538124898317)) (node (lf 15772246155) (lf 1008893184392658974) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 14966587440) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114909770817673) (lf 9663963152) (lf 1062952876890751036) (lf 114909770817673)) (node (lf 1499191) (lf 1008889885857382424) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 8264961094718503436332) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 720654014831771656) (lf 8523800679) (lf 8523800679))) (node (node (lf 3959660571) (lf 107212987531294) (lf 801734195516145706) (lf 3959660571)) (node (lf 1548349) (lf 9372062965723380514840) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 116562057658446) (lf 1827037) (lf 1827037)) (node (lf 8523817057) (lf 639588116121894924) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 11208302727) (lf 3211577) (lf 7674728317161321299980) (lf 11208302727)) (node (lf 22542605918217) (lf 109964249628744) (lf 7231979464182001549372) (lf 22542605918217)) (node (lf 1026937276696404162) (lf 1117015860944044060) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449944167) (lf 8265096218100487585864) (lf 7449944167) (lf 7449944167))) (node (node (lf 79174300680324) (lf 3162467) (lf 855765297222058004) (lf 79174300680324)) (node (lf 103915460059277) (lf 7600833256674315042832) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 113260972589096) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 122606686961702) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46731190509587) (lf 1144021517400522768) (lf 7674611236765148987428) (lf 46731190509587)) (node (lf 855784546461073558) (lf 6862963498122637312024) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 581655) (lf 927836086473424940) (lf 581655) (lf 581655)) (node (lf 66528306077753) (lf 6125057697579801018376) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1302559) (lf 1008898686447255592) (lf 882798990016839722) (lf 1302559)) (node (lf 69823350956091) (lf 927833887449874460) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321693) (lf 864791189114060854) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 765699906978791436) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3227925) (lf 8560027917512914272268) (lf 1106053)) (node (lf 123708011454623) (lf 12483584058) (lf 103358120001584) (lf 123708011454623)) (node (lf 140200551866551) (lf 13825064988) (lf 140200551866551) (lf 140200551866551)) (node (lf 8302034753247350751392) (lf 7379562422871689527354) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 92918464454791) (lf 3195205) (lf 846754799298215950) (lf 92918464454791)) (node (lf 128104447402121) (lf 1117015865977405536) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 100066161770526) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016103) (lf 950352988990685192) (lf 16712016103) (lf 16712016103))) (node (node (lf 10671480971) (lf 3228021) (lf 93469226172458) (lf 10671480971)) (node (lf 16040386703) (lf 837748700628860944) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092016033906830) (lf 7822320299542938452008) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15973843176) (lf 116011093688368) (lf 15973843176) (lf 15973843176))) (node (node (lf 10671562903) (lf 107213926793244) (lf 7010609514903689986084) (lf 10671562903)) (node (lf 1531963) (lf 819738700165857304) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 123157516910646) (lf 8120901717) (lf 8120901717)) (node (lf 17114816755) (lf 855758700152225800) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 872488965) (lf 3473695) (lf 76969572433932) (lf 872488965)) (node (lf 1400995) (lf 17047249022) (lf 936853181466918960) (lf 1400995)) (node (lf 35738222010417) (lf 1008908577555300380) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925351) (lf 8265096210403906191418) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3359055) (lf 855771900063236116) (lf 1138699)) (node (lf 15772000427) (lf 9663905808) (lf 15772000427) (lf 15772000427)) (node (lf 7969930299079227113608) (lf 7822257243650597011486) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960523) (lf 950362884863918092) (lf 7449960523) (lf 7449960523))) (node (node (lf 10035389090457605750796) (lf 3211649) (lf 134151156957232) (lf 10035389090457605750796)) (node (lf 11215908654132547092496) (lf 9150512881256066826256) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101206729) (lf 109962706092076) (lf 15101206729) (lf 15101206729)) (node (lf 1675405039932047444) (lf 1062972120357503038) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 88520954929289) (lf 136350381572124) (lf 1062940778772693030) (lf 88520954929289)) (node (lf 138001394393267) (lf 1008889885857775640) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564270233) (lf 136352327729216) (lf 14564270233) (lf 14564270233)) (node (lf 134156258083004) (lf 8707709954294892953608) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 13221601413) (lf 3309867) (lf 1062926485121597452) (lf 13221601413)) (node (lf 10847144912192706764834) (lf 1008913531397734458) (lf 7231970451485188653106) (lf 10847144912192706764834)) (node (lf 1663171) (lf 113254932774940) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 7822347334334842257472) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957921293) (lf 3359067) (lf 6936741465019331723284) (lf 24740957921293)) (node (lf 26941055082509) (lf 7379454313390888255504) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551710789) (lf 8265069173412979130398) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429720636300764741676) (lf 1004393987374891044) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 936836693155233928) (lf 878301992559493136) (lf 6272640672762163413028) (lf 936836693155233928)) (node (lf 34638441930791) (lf 86871619387416) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632852) (lf 837764093791649836) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114800375) (lf 720657313366704136) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671579283) (lf 1008913529518686238) (lf 882798990016774186) (lf 10671579283)) (node (lf 35738221912093) (lf 819741997224149020) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827019) (lf 123159530176596) (lf 1827019) (lf 1827019)) (node (lf 211114689232960) (lf 720657313635139596) (lf 211114689232960) (lf 211114689232960)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 9003074034455920082956) (lf 13356032135)) (node (lf 57727649128487) (lf 1117002671837872200) (lf 8560172059089269456956) (lf 57727649128487)) (node (lf 1026937276495052932) (lf 7084306415907579953182) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 9371954905720602493000) (lf 6912794663) (lf 6912794663))) (node (node (lf 94567664820356) (lf 3178857) (lf 8707709960891962720276) (lf 94567664820356)) (node (lf 130304812884133) (lf 9371720687753653223440) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523106831) (lf 139649252048936) (lf 44535523106831) (lf 44535523106831)) (node (lf 1648386740300070990) (lf 950357389318963242) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 10182981046450943836164) (lf 878296495538143256) (lf 801730896981262372) (lf 10182981046450943836164)) (node (lf 1107989974220062870) (lf 7822194189957278826520) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827033) (lf 1144008871808434220) (lf 1827033) (lf 1827033)) (node (lf 136905775554793) (lf 6936714436824497684488) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10551960982613777367054) (lf 11544059948) (lf 7010609518202224869418) (lf 10551960982613777367054)) (node (lf 34638576148511) (lf 1144006672784883740) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305045) (lf 7822320307239519846454) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 846764700271607820) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 6936723446222775697420) (lf 1597573)) (node (lf 123708011454609) (lf 12885450816) (lf 127550328602672) (lf 123708011454609)) (node (lf 12819292319) (lf 17046683676) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 9371810782835944980538) (lf 843877) (lf 843877))) (node (node (lf 92918464454789) (lf 3342661) (lf 7674692289463813898254) (lf 92918464454789)) (node (lf 1044928033423917192) (lf 684626310076760080) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527527676485877768) (lf 10603823134) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16712016101) (lf 122604673761288) (lf 16712016101) (lf 16712016101))) (node (node (lf 1187857) (lf 3408249) (lf 855777398426681386) (lf 1187857)) (node (lf 130853293572238) (lf 864770298393133072) (lf 130853293572238) (lf 130853293572238)) (node (lf 44535523155985) (lf 1144006672785178664) (lf 44535523155985) (lf 44535523155985)) (node (lf 15839592656) (lf 127558314950704) (lf 15839592656) (lf 15839592656))) (node (node (lf 12282159251) (lf 100066497314844) (lf 8707709969688055742500) (lf 12282159251)) (node (lf 33539064487979) (lf 7379535382582227583000) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288921) (lf 109963645616186) (lf 6510288921) (lf 6510288921)) (node (lf 16846250171) (lf 1071931485487235080) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 936825693676109836) (lf 1409392645)) (node (lf 10773348923201055662114) (lf 107214598144054) (lf 936856480001851440) (lf 10773348923201055662114)) (node (lf 11806208975238779568176) (lf 105558217064476) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 9371954898024021098554) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3539279) (lf 1071944682177413140) (lf 9597722763)) (node (lf 1417261) (lf 900799095143366672) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 864777994974527518) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846266603) (lf 1004407179904008204) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520417992845) (lf 136352529055779) (lf 104464342564920) (lf 88520417992845)) (node (lf 11289920815357025861650) (lf 756688302966538264) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1008921229322158224) (lf 123156845821996) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712114389) (lf 630578717843881992) (lf 16712114389) (lf 16712114389))) (node (node (lf 972865490711134356) (lf 878296495940796446) (lf 7010609516003201613862) (lf 972865490711134356)) (node (lf 105015911276699) (lf 8265069170114444247064) (lf 105015911276699) (lf 105015911276699)) (node (lf 1007709) (lf 123158724870216) (lf 1007709) (lf 1007709)) (node (lf 8523800687) (lf 9002866866674037407752) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 7231862348606289805445) (lf 3260721) (lf 7674692288364302270476) (lf 7231862348606289805445)) (node (lf 11342766215) (lf 1144021520219095098) (lf 882808885621522488) (lf 11342766215)) (node (lf 42336097181701) (lf 139646433067036) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638241445) (lf 9371900858127027437632) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217674757) (lf 3318163) (lf 846758097833033748) (lf 42334217674757)) (node (lf 59926672416781) (lf 8264898028930557345808) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 9150539910550412492830) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941739) (lf 122606552809508) (lf 1941739) (lf 1941739))) (node (node (lf 3422724115) (lf 900827137522073616) (lf 7010510435711887654948) (lf 3422724115)) (node (lf 93696104703966975552176150) (lf 9371657641756916432920) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406036) (lf 9150422824656682041388) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880247) (lf 6567707497755597504520) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627467) (lf 1144003926154002462) (lf 1071950177184907306) (lf 12550627467)) (node (lf 106115557187757) (lf 954849988058529820) (lf 106115557187757) (lf 106115557187757)) (node (lf 1728667) (lf 139653010145376) (lf 1728667) (lf 1728667)) (node (lf 3187075) (lf 666609714423037964) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13745036271621) (lf 3522875) (lf 87970460073998) (lf 13745036271621)) (node (lf 31339370061861) (lf 116561319460940) (lf 8707800054874742849596) (lf 31339370061861)) (node (lf 13893181639) (lf 9371702681051725103134) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 1117015860944044108) (lf 15638257831) (lf 15638257831))) (node (node (lf 43431850270727) (lf 3342697) (lf 8707800032884510294036) (lf 43431850270727)) (node (lf 1062952877763674276) (lf 109960827043856) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028197523471) (lf 7084387486198430908456) (lf 61028197523471) (lf 61028197523471)) (node (lf 17114718439) (lf 1004406082405629994) (lf 17114718439) (lf 17114718439))) (node (node (lf 83572884127876) (lf 878304192119652376) (lf 936838887815643172) (lf 83572884127876)) (node (lf 66524816023607) (lf 100065759117336) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023635) (lf 8265096202707324796972) (lf 2023635) (lf 2023635)) (node (lf 136905708437720) (lf 747672308155727880) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 105014166282383) (lf 107213927055404) (lf 8707709972986590625834) (lf 105014166282383)) (node (lf 106115691405495) (lf 900814488306286620) (lf 106115691405495) (lf 106115691405495)) (node (lf 778319) (lf 954863182198439990) (lf 778319) (lf 778319)) (node (lf 3162383) (lf 1044923083876270092) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597575) (lf 3391773) (lf 6936741460621285212172) (lf 1597575)) (node (lf 1008911880453079184) (lf 1597516) (lf 855787287454646320) (lf 1008911880453079184)) (node (lf 9371810785588751548574) (lf 927841584031383580) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 843843) (lf 9150485882748046737466) (lf 843843) (lf 843843))) (node (node (lf 110512261177481) (lf 3424585) (lf 7674728318260832927758) (lf 110512261177481)) (node (lf 1400875) (lf 7084234350616960499728) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 136350046027806) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016073) (lf 122606285062156) (lf 16712016073) (lf 16712016073))) (node (node (lf 26939175854089) (lf 3187075) (lf 1098971778305130538) (lf 26939175854089)) (node (lf 26941055115281) (lf 900799095412162576) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750395977) (lf 9371873823335123632168) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662515) (lf 134155384815664) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759301653) (lf 109964249595932) (lf 8707718976887310499876) (lf 31337759301653)) (node (lf 94905178124558541550665754) (lf 7379562404179991855128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272277) (lf 123157785346106) (lf 15101272277) (lf 15101272277)) (node (lf 16443613405) (lf 846751500763332616) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 4630683653) (lf 3326245) (lf 1098955282677366796) (lf 4630683653)) (node (lf 774711505958748292) (lf 1116992774085738550) (lf 1044949469739221040) (lf 774711505958748292)) (node (lf 106115624304800) (lf 1116998268757737500) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852597349) (lf 7822320312737077985344) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403045515) (lf 3473749) (lf 738671706507608084) (lf 10403045515)) (node (lf 59926672416811) (lf 1143993478645252112) (lf 59926672416811) (lf 59926672416811)) (node (lf 7181295691) (lf 8265042151815214858270) (lf 7181295691) (lf 7181295691)) (node (lf 16040943819) (lf 950352989393338382) (lf 16040943819) (lf 16040943819))) (node (node (lf 114909770817679) (lf 878288798419763216) (lf 134151156957240) (lf 114909770817679)) (node (lf 1089973376620322978) (lf 900803493189877784) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1745107) (lf 7379517379178834346028) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 7010393326728413020168) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 878301993499017246) (lf 8707709970787567370278) (lf 1269787)) (node (lf 9224227824150620029082) (lf 9150539907251877609496) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007691) (lf 14227767372) (lf 1007691) (lf 1007691)) (node (lf 1148555360443678942) (lf 8707800026287440527368) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4764852231) (lf 3309875) (lf 9002857861673805905932) (lf 4764852231)) (node (lf 8486322021408760414342) (lf 954870336271843392) (lf 1071960072789655608) (lf 8486322021408760414342)) (node (lf 97926681115941660810297348) (lf 1144027563506122780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 1144024264971223112) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000834017453136398098436) (lf 3473761) (lf 1071938082557001748) (lf 81000834017453136398098436)) (node (lf 59927477723149) (lf 6715389541134645952528) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827939109294114947140) (lf 94569274638376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941677) (lf 1004407181514620964) (lf 1941677) (lf 1941677))) (node (node (lf 12013707411) (lf 1116982327450206224) (lf 765702100364902436) (lf 12013707411)) (node (lf 105015642841239) (lf 7822176175558769311768) (lf 105015642841239) (lf 105015642841239)) (node (lf 729159) (lf 7822320301741961707564) (lf 729159) (lf 729159)) (node (lf 2039929) (lf 87970057420808) (lf 2039929) (lf 2039929))) (node (node (lf 10478164980977407000588) (lf 13087604776) (lf 7010564482205951082538) (lf 10478164980977407000588)) (node (lf 105565801365676) (lf 11274616860) (lf 105565801365676) (lf 105565801365676)) (node (lf 9224371956932425629850) (lf 7822257256844736544822) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293443) (lf 7674512144379207122956) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 738668407435853838) (lf 40134926082057)) (node (lf 57728185999397) (lf 139651063988300) (lf 9003074060844199149628) (lf 57728185999397)) (node (lf 8486430125394151096454) (lf 7084324430306089467934) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 9371900865823608832078) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961593089371192508422) (lf 3342701) (lf 846766900637040676) (lf 9961593089371192508422)) (node (lf 12819194023) (lf 123154966773776) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644900102929432590) (lf 864783492532666408) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2089199) (lf 950373881993625642) (lf 2089199) (lf 2089199))) (node (node (lf 116558434312324) (lf 954852741401444376) (lf 1098968476816900132) (lf 116558434312324)) (node (lf 35737953443865) (lf 10201169944) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826967) (lf 9371954890327439704108) (lf 1826967) (lf 1826967)) (node (lf 2056315) (lf 7674593206973476683784) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104910) (lf 954870334929666092) (lf 8707746001783609655338) (lf 8191210140627843104910)) (node (lf 12953575607) (lf 1008900880973791260) (lf 12953575607) (lf 12953575607)) (node (lf 1827023) (lf 7822347328837284118582) (lf 1827023) (lf 1827023)) (node (lf 3375377) (lf 6272631652368769122316) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 90119) (lf 3391763) (lf 7010501415318493364236) (lf 90119)) (node (lf 123705863954585) (lf 1144008874291871788) (lf 882803388063301680) (lf 123705863954585)) (node (lf 140200686117023) (lf 12885426204) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709890896033) (lf 9150539923744552026166) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 79791760605869320014209030) (lf 3506497) (lf 6936741461720796839950) (lf 79791760605869320014209030)) (node (lf 57728185999369) (lf 1117009266760155220) (lf 9003074085033454960744) (lf 57728185999369)) (node (lf 57729259986953) (lf 8264916051025648255006) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 9372062998708729348180) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10671497359) (lf 3482023) (lf 765703206855852070) (lf 10671497359)) (node (lf 16040419471) (lf 9371765723749927010320) (lf 16040419471) (lf 16040419471)) (node (lf 8191291231262545068174) (lf 9371810772940340330536) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040960209) (lf 116010422517808) (lf 16040960209) (lf 16040960209))) (node (node (lf 3691175955) (lf 89620801110044) (lf 855774093315080228) (lf 3691175955)) (node (lf 11511308769138242404392) (lf 139648178307096) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1777753) (lf 12214435894) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 7674611221371986198536) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597587) (lf 3359007) (lf 8707628891700623392780) (lf 1597587)) (node (lf 417827) (lf 16644333688) (lf 1071960072789655600) (lf 417827)) (node (lf 35738356228145) (lf 900822184887795740) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925349) (lf 1144016568389828666) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793297612932) (lf 3440973) (lf 801728704534691860) (lf 7379454317793297612932)) (node (lf 10994736881380117200906) (lf 711647907975233552) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107132035209) (lf 9150404802561591132190) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 76971384438796) (lf 1925227) (lf 1925227))) (node (node (lf 44533509398541) (lf 3506559) (lf 114359947362352) (lf 44533509398541)) (node (lf 1369121227708629008) (lf 1008885487811264528) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14027448521) (lf 100067101294636) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 130856044576824) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560988168) (lf 116559171977244) (lf 846767993437683750) (lf 10330573028832560988168)) (node (lf 105016045559963) (lf 8265042148516679974936) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711950553) (lf 113262583201856) (lf 16711950553) (lf 16711950553)) (node (lf 137455329968316) (lf 7231970428395444469768) (lf 137455329968316) (lf 137455329968316)))) (node (node (node (lf 13221568645) (lf 3162411) (lf 855760899175546892) (lf 13221568645)) (node (lf 1368103) (lf 900827140340645946) (lf 1099008059235991600) (lf 1368103)) (node (lf 581699) (lf 1008916274136809500) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 1008911876090331200) (lf 7315693605) (lf 7315693605))) (node (node (lf 7453250302387237781643) (lf 3473751) (lf 7010510426915794632724) (lf 7453250302387237781643)) (node (lf 59927477723179) (lf 92368640737296) (lf 59927477723179) (lf 59927477723179)) (node (lf 1053955576127045770) (lf 1116979577060163614) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 10738098232) (lf 1941613) (lf 1941613))) (node (node (lf 720655664502898824) (lf 10939924496) (lf 1062953976402378814) (lf 720655664502898824)) (node (lf 34638441930803) (lf 1116976278524887064) (lf 34638441930803) (lf 34638441930803)) (node (lf 64327135043605) (lf 9150404810258172526636) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800631) (lf 639585917098639368) (lf 8523800631) (lf 8523800631))) (node (node (lf 2080595987) (lf 954852741804097566) (lf 93462246850602) (lf 2080595987)) (node (lf 35738222026797) (lf 756691601501437980) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810635) (lf 123159127523406) (lf 1810635) (lf 1810635)) (node (lf 8523817025) (lf 639588116658765836) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 13355786375) (lf 3227961) (lf 8560172032700990390284) (lf 13355786375)) (node (lf 57727112241189) (lf 927851487487967304) (lf 7674701321951836094524) (lf 57727112241189)) (node (lf 954873085387358340) (lf 1144037459110920220) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274535) (lf 9150539933640156676168) (lf 7047274535) (lf 7047274535))) (node (node (lf 774698310208405636) (lf 3195235) (lf 882786895388934164) (lf 774698310208405636)) (node (lf 130304812884139) (lf 7822194185559232315408) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535523139655) (lf 116559507521576) (lf 44535523139655) (lf 44535523139655)) (node (lf 1648386740300103782) (lf 122606687027238) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 46731190542357) (lf 107212584484888) (lf 8560054952304818077732) (lf 46731190542357)) (node (lf 1107989974220161190) (lf 7379472332187444281368) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 974871) (lf 954857684640301100) (lf 974871) (lf 974871)) (node (lf 8121032761) (lf 6272631650169745866760) (lf 8121032761) (lf 8121032761))) (node (node (lf 10551960965571011592206) (lf 1008913530189774888) (lf 1062942977796014122) (lf 10551960965571011592206)) (node (lf 35738356211743) (lf 954855485616750620) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241820749) (lf 7822284278442500816950) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 87970325856268) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 8707601870102859120652) (lf 1138821)) (node (lf 106113677861009) (lf 13087752250) (lf 104457765847088) (lf 106113677861009)) (node (lf 12819325087) (lf 14227767324) (lf 12819325087) (lf 12819325087)) (node (lf 1013431976714764448) (lf 7822284280641524072506) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 92919001325703) (lf 3227973) (lf 855761998687174670) (lf 92919001325703)) (node (lf 128104447385737) (lf 1144037461594194016) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 102265185058846) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 116007603929096) (lf 15638257865) (lf 15638257865))) (node (node (lf 10671480967) (lf 3277173) (lf 801734202898137130) (lf 10671480967)) (node (lf 16040583311) (lf 9150422809263519252496) (lf 16040583311) (lf 16040583311)) (node (lf 1712209) (lf 8265042157312772997160) (lf 1712209) (lf 1712209)) (node (lf 130857723298000) (lf 122608163455024) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10268893319) (lf 1335324) (lf 7231970443788607258660) (lf 10268893319)) (node (lf 34638710399027) (lf 8264961083723387158552) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385241) (lf 136351656640566) (lf 5973385241) (lf 5973385241)) (node (lf 17114816747) (lf 936823494652854280) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1409359877) (lf 3490079) (lf 846753699786522636) (lf 1409359877)) (node (lf 1466531) (lf 878304194132918326) (lf 1044939574134423600) (lf 1466531)) (node (lf 4362575929) (lf 1116994970222805020) (lf 4362575929) (lf 4362575929)) (node (lf 1892547) (lf 9150539925943575281722) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 3408207) (lf 882793497827508244) (lf 1006739467)) (node (lf 15772115115) (lf 819734300642738192) (lf 15772115115) (lf 15772115115)) (node (lf 8560226109437932765320) (lf 8264979101420431556638) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960491) (lf 1004406080392364044) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035389090457605750792) (lf 3277185) (lf 846774597218435122) (lf 10035389090457605750792)) (node (lf 1466419) (lf 9150593946049359642640) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 11543347244) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712114419) (lf 5239505895649074839560) (lf 16712114419) (lf 16712114419))) (node (node (lf 88520954912905) (lf 136352529055772) (lf 1071947978161651750) (lf 88520954912905)) (node (lf 103916399583387) (lf 1116976278525280280) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711884953) (lf 139650862661696) (lf 16711884953) (lf 16711884953)) (node (lf 2089087) (lf 8781496930589865377800) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074183301) (lf 3178801) (lf 1098955282677432332) (lf 11074183301)) (node (lf 10847144904496058220550) (lf 1116994973108994106) (lf 8707709977384637136946) (lf 10847144904496058220550)) (node (lf 1613893) (lf 116553870311452) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 9150512907644345892928) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143965709) (lf 3391835) (lf 7010528441314304147476) (lf 42333143965709)) (node (lf 59926672416805) (lf 756683907336044560) (lf 59926672416805) (lf 59926672416805)) (node (lf 42336231399437) (lf 9150512888952648220702) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639370194860736556) (lf 1004396186398179364) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 936836693155217544) (lf 878304191582781456) (lf 747687701318516772) (lf 936836693155217544)) (node (lf 34638307680295) (lf 7822131139562495524888) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470204565) (lf 7600896322462261133356) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130791) (lf 6051198663690790535176) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671579275) (lf 1116979577059827742) (lf 936842186350526506) (lf 10671579275)) (node (lf 11658630518499585654812) (lf 864777994168942620) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 2056415) (lf 136353669906516) (lf 2056415) (lf 2056415)) (node (lf 211114689036352) (lf 6051198665889813790732) (lf 211114689036352) (lf 211114689036352)))) (node (node (node (lf 7305658333200028598407) (lf 3391803) (lf 666610813934665742) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 1144024269602144328) (lf 8707746011679214305340) (lf 31338833174537)) (node (lf 1630279) (lf 7379454321087469649950) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 9372062992111659581512) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 3211625) (lf 7231979442191768993812) (lf 1171471)) (node (lf 130303739076749) (lf 100065222246416) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806735) (lf 7084369471799921393704) (lf 61028331806735) (lf 61028331806735)) (node (lf 17114718443) (lf 116009885696042) (lf 17114718443) (lf 17114718443))) (node (node (lf 10182981046451145187332) (lf 10939990040) (lf 90163711967268) (lf 10182981046451145187332)) (node (lf 9076653868811560468630) (lf 8264916047727113371672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777863) (lf 7822347323339725979692) (lf 1777863) (lf 1777863)) (node (lf 136905641238745) (lf 7010501413119470108680) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 86441664369572064459407374) (lf 13087637548) (lf 7231970447087142141994) (lf 86441664369572064459407374)) (node (lf 69823216705591) (lf 11543085084) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843421) (lf 8265042165009354391606) (lf 1843421) (lf 1843421)) (node (lf 3195149) (lf 855771899526365196) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138823) (lf 3473689) (lf 8707610877302113878028) (lf 1138823)) (node (lf 864779649745617040) (lf 13087801408) (lf 129749620293680) (lf 864779649745617040)) (node (lf 17114325175) (lf 837769590141796380) (lf 17114325175) (lf 17114325175)) (node (lf 876645) (lf 900822185156345914) (lf 876645) (lf 876645))) (node (node (lf 110511187370117) (lf 3342663) (lf 8560136005003482988558) (lf 110511187370117)) (node (lf 1044928033423917192) (lf 6198790635077291409424) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527527676485861384) (lf 113260301500446) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241481) (lf 950363984107126792) (lf 15638241481) (lf 15638241481))) (node (node (lf 9346855575561) (lf 3424633) (lf 882798996190953514) (lf 9346855575561)) (node (lf 130854635782286) (lf 8265006115321614434320) (lf 130854635782286) (lf 130854635782286)) (node (lf 53331750412361) (lf 7822347321140702724136) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 130856044576816) (lf 1990771) (lf 1990771))) (node (node (lf 12282224791) (lf 107214597963804) (lf 8781496945983028166692) (lf 12282224791)) (node (lf 33539064487963) (lf 837753098675372056) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901705) (lf 12482871354) (lf 8120901705) (lf 8120901705)) (node (lf 16846332141) (lf 6936777487219280986120) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 1044912086343614476) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 954863187500105782) (lf 1044942872669356080) (lf 88255274378863047984037892)) (node (lf 106115691421857) (lf 927847081589604380) (lf 106115691421857) (lf 106115691421857)) (node (lf 1597603) (lf 9372062984415078187066) (lf 1597603) (lf 1597603))) (node (node (lf 10403029131) (lf 3375445) (lf 1098966279941685268) (lf 10403029131)) (node (lf 26941055131685) (lf 79169937702928) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 7822284265248361283614) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 882782498349154316) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059469) (lf 878285499884830736) (lf 114359947362360) (lf 114908697059469)) (node (lf 102816619585683) (lf 774702701744455704) (lf 102816619585683) (lf 102816619585683)) (node (lf 696403) (lf 136350985551916) (lf 696403) (lf 696403)) (node (lf 136905641205973) (lf 6567671468958578475016) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 972861642219094152) (lf 10940039198) (lf 7231970444888118886438) (lf 972861642219094152)) (node (lf 105015911211163) (lf 9150512885654113337368) (lf 105015911211163) (lf 105015911211163)) (node (lf 761883) (lf 136352864600136) (lf 761883) (lf 761883)) (node (lf 8523800639) (lf 7674728314962298044424) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 1006706695) (lf 3309873) (lf 8560136003903971360780) (lf 1006706695)) (node (lf 15503532199) (lf 900827140743299136) (lf 936852081955274808) (lf 15503532199)) (node (lf 55531042054213) (lf 954876376337989660) (lf 55531042054213) (lf 55531042054213)) (node (lf 16443613413) (lf 9372062987713613070400) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217805837) (lf 3375457) (lf 855765297221992468) (lf 42334217805837)) (node (lf 33538124849165) (lf 9150341744470226436112) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928820162573) (lf 9371900839435329765406) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726061) (lf 950362886474530852) (lf 15906726061) (lf 15906726061))) (node (node (lf 3422773267) (lf 107212048007184) (lf 8560036937906308562980) (lf 3422773267)) (node (lf 93696104730989123407757334) (lf 92369177608216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9002984002601856041108) (lf 9371783753541599313964) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783975) (lf 7010429355525432049672) (lf 17114783975) (lf 17114783975))) (node (node (lf 837756402512576650) (lf 1144021518340046878) (lf 1098971775351783466) (lf 837756402512576650)) (node (lf 12953559227) (lf 1008893184392282140) (lf 12953559227) (lf 12953559227)) (node (lf 2056395) (lf 139654620758136) (lf 2056395) (lf 2056395)) (node (lf 3219847) (lf 6936642381429482881036) (lf 3219847) (lf 3219847)))) (node (node (node (lf 22541666230281) (lf 3178813) (lf 846764700405825550) (lf 22541666230281)) (node (lf 26940786647049) (lf 123158389325900) (lf 9002947960054632546364) (lf 26940786647049)) (node (lf 15503794375) (lf 94568603549726) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 1144050653250650188) (lf 16040911047) (lf 16040911047))) (node (node (lf 43432789811215) (lf 3178861) (lf 765702107344224292) (lf 43432789811215)) (node (lf 1062944631225090188) (lf 9664299024) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929465414) (lf 8264979106917989695528) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911055) (lf 950363986388828202) (lf 16040911055) (lf 16040911055))) (node (node (lf 954846693886673028) (lf 878307490654584856) (lf 1044925280483147812) (lf 954846693886673028)) (node (lf 31339772715033) (lf 102264782405656) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728663) (lf 9150539918246993887276) (lf 1728663) (lf 1728663)) (node (lf 1121531563521933528) (lf 747672308692598792) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 105014032031887) (lf 927836092177694764) (lf 8781496949281563050026) (lf 105014032031887)) (node (lf 12953575611) (lf 94563100622876) (lf 12953575611) (lf 12953575611)) (node (lf 1040479) (lf 1008906378532192310) (lf 1040479) (lf 1040479)) (node (lf 3244303) (lf 1062937482385784844) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204363) (lf 3440925) (lf 7010528436916257636364) (lf 1204363)) (node (lf 1008911880453030032) (lf 13826023502) (lf 882808885621522480) (lf 1008911880453030032)) (node (lf 1581121) (lf 954863182198259740) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 9371846811632964010042) (lf 942187) (lf 942187))) (node (node (lf 110512261243017) (lf 3457353) (lf 738678309751390228) (lf 110512261243017)) (node (lf 58827831861259) (lf 684626313297985552) (lf 58827831861259) (lf 58827831861259)) (node (lf 128107132035269) (lf 139648580960286) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016041) (lf 1004392886252634124) (lf 16712016041) (lf 16712016041))) (node (node (lf 44531361898505) (lf 3219847) (lf 10737877040) (lf 44531361898505)) (node (lf 35737416605713) (lf 7822320286348798918672) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535388905489) (lf 8265096200508301541416) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846348531) (lf 104459175182392) (lf 16846348531) (lf 16846348531))) (node (node (lf 31337759285257) (lf 10939367452) (lf 9003074047650059616292) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 864774696439644184) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368585) (lf 136351925076026) (lf 14564368585) (lf 14564368585)) (node (lf 16443613373) (lf 855758700152291336) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 801717703244398604) (lf 4630814725)) (node (lf 1026915284316102818) (lf 1116999922186387510) (lf 1071971067906097200) (lf 1026915284316102818)) (node (lf 12953567392) (lf 1144019866924613660) (lf 12953567392) (lf 12953567392)) (node (lf 7047258181) (lf 8265042170506912530496) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3539285) (lf 6936714443421567451156) (lf 11476787339)) (node (lf 33538124898341) (lf 6346391609265000529936) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302214667) (lf 9150485867354883948574) (lf 5302214667) (lf 5302214667)) (node (lf 16040943787) (lf 950352989795991572) (lf 16040943787) (lf 16040943787))) (node (node (lf 88520417976457) (lf 878294295977984016) (lf 855787294031331388) (lf 88520417976457)) (node (lf 1089971177395601554) (lf 83567984214040) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728707) (lf 819749695282135084) (lf 1728707) (lf 1728707)) (node (lf 8523817079) (lf 7231754255613330292744) (lf 8523817079) (lf 8523817079))) (node (node (lf 2080612379) (lf 878304192522305566) (lf 8781496947082539794470) (lf 2080612379)) (node (lf 9224227824150619963546) (lf 9371900836136794882072) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 614427) (lf 15033172044) (lf 614427) (lf 614427)) (node (lf 1148555360443547838) (lf 8781587002582412951560) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 8707718963693170966540) (lf 4765048839)) (node (lf 1384489) (lf 1008913531800387648) (lf 882809985133166648) (lf 1384489)) (node (lf 97926681115943859833552900) (lf 1008922871206674460) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 7822347338732888768584) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743115) (lf 3490145) (lf 6936777493816350752788) (lf 95117487743115)) (node (lf 103915460059301) (lf 6862963493724590800912) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344237589254090412032012) (lf 102265856147496) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676909) (lf 1044957720103157796) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013756563) (lf 1116971880478695440) (lf 6936741473815424745508) (lf 12013756563)) (node (lf 135802505322675) (lf 9150341748868272947224) (lf 135802505322675) (lf 135802505322675)) (node (lf 729111) (lf 8265042159511796252716) (lf 729111) (lf 729111)) (node (lf 8121147449) (lf 846764700003172360) (lf 8121147449) (lf 8121147449))) (node (node (lf 10478164998020038606868) (lf 878301994170105896) (lf 8707664936990316838954) (lf 10478164998020038606868)) (node (lf 1564735) (lf 864783491727163420) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 8264979114614571089974) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 8707529812508821061644) (lf 3326211) (lf 3326211)))) (node (node (node (lf 79790579942186610048679940) (lf 3375425) (lf 6936714440123032567822) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 1117005965339246659) (lf 9003056047545201262654) (lf 57727112224777)) (node (lf 1646665) (lf 7379472335485979164702) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 9150593980134220103758) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365067) (lf 3162479) (lf 855774099891798052) (lf 87420906365067)) (node (lf 11476983951) (lf 136349106503696) (lf 11476983951) (lf 11476983951)) (node (lf 114912858300559) (lf 7600923341861002149928) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958095) (lf 1044951123436044330) (lf 1958095) (lf 1958095))) (node (node (lf 1237015) (lf 954870333587488792) (lf 801730897383931940) (lf 1237015)) (node (lf 66524816023593) (lf 113259898847256) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023623) (lf 9372062976718496792620) (lf 2023623) (lf 2023623)) (node (lf 8523833451) (lf 8560036922513145774088) (lf 8523833451) (lf 8523833451))) (node (node (lf 8191210140627843072142) (lf 1008900885470511148) (lf 9003056036550084984874) (lf 8191210140627843072142)) (node (lf 106115691372703) (lf 1116987273641295900) (lf 106115691372703) (lf 106115691372703)) (node (lf 2089183) (lf 8265069186607118663734) (lf 2089183) (lf 2089183)) (node (lf 3408145) (lf 738667307924226060) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 155655) (lf 3178773) (lf 7231862344203410636812) (lf 155655)) (node (lf 106113677910161) (lf 1144021519279570988) (lf 1062947375842476080) (lf 106113677910161)) (node (lf 12819325111) (lf 13422362652) (lf 12819325111) (lf 12819325111)) (node (lf 123709622460577) (lf 9371900852629469298742) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 79791760605869320014209028) (lf 3547567) (lf 846754799298150414) (lf 79791760605869320014209028)) (node (lf 92919941079177) (lf 1117009268907638868) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 9150359766565317345310) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757367775272) (lf 630578720192692232) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 113810124972175) (lf 3178869) (lf 91270202916902) (lf 113810124972175)) (node (lf 12819161231) (lf 7084387473004291375120) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092566125297806) (lf 900812289551695912) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040927441) (lf 14160429104) (lf 16040927441) (lf 16040927441))) (node (node (lf 3691241495) (lf 107212987154460) (lf 1062939679261130788) (lf 3691241495)) (node (lf 11511308765289750265880) (lf 6863008534118911098904) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510288981) (lf 113261912113206) (lf 6510288981) (lf 6510288981)) (node (lf 2056427) (lf 74770549178376) (lf 2056427) (lf 2056427)))) (node (node (node (lf 7158066364012550996100) (lf 3408159) (lf 9002776796880513089548) (lf 7158066364012550996100)) (node (lf 1351843) (lf 16644595832) (lf 1098981670956531760) (lf 1351843)) (node (lf 4362592313) (lf 102259682131996) (lf 4362592313) (lf 4362592313)) (node (lf 1990885) (lf 7822347331036307374138) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793767399558) (lf 3457357) (lf 87970862792724) (lf 7379454317793767399558)) (node (lf 12550774955) (lf 756683904920027152) (lf 12550774955) (lf 12550774955)) (node (lf 128107668906121) (lf 9371765731446508404766) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 116007872430092) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398537) (lf 3539327) (lf 127554087092272) (lf 44533509398537)) (node (lf 1369129474381414416) (lf 1116971880478769168) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 15101206735) (lf 102266124582956) (lf 15101206735) (lf 15101206735)) (node (lf 1675405039932162148) (lf 130856849883192) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10330573028832560971784) (lf 116561319460892) (lf 855775192826642470) (lf 10330573028832560971784)) (node (lf 103916399648939) (lf 9150485864056349065240) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272217) (lf 116561118134336) (lf 15101272217) (lf 15101272217)) (node (lf 137455329837244) (lf 7674692286165279014920) (lf 137455329837244) (lf 137455329837244)))) (node (node (node (lf 10000375941) (lf 3195179) (lf 882782497342423052) (lf 10000375941)) (node (lf 56628540137479) (lf 107214866579514) (lf 1099009158747635760) (lf 56628540137479)) (node (lf 1614019) (lf 1117002666804314140) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1116998268757835840) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3490135) (lf 765693303735009300) (lf 1155085)) (node (lf 59926403964941) (lf 6862945479326081286160) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388921925) (lf 1144001175227039774) (lf 44535388921925) (lf 44535388921925)) (node (lf 1639370194860933196) (lf 104464342736958) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 936828446616682632) (lf 9664225296) (lf 936856485370658884) (lf 936828446616682632)) (node (lf 31339772796967) (lf 1143997876691763224) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632900) (lf 9371765739143089799212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798647) (lf 6936615357632695353352) (lf 7986798647) (lf 7986798647))) (node (node (lf 2080595979) (lf 954870333990141982) (lf 846770192460939306) (lf 2080595979)) (node (lf 35738222026781) (lf 774706000279355420) (lf 35738222026781) (lf 35738222026781)) (node (lf 2056413) (lf 136353267253326) (lf 2056413) (lf 2056413)) (node (lf 8523620417) (lf 6936615359831718608908) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 11208351879) (lf 3277113) (lf 8707745985290935238668) (lf 11208351879)) (node (lf 31339370061863) (lf 954873085252239432) (lf 8781505966376422457404) (lf 31339370061863)) (node (lf 1026930679425286276) (lf 1144050653250650140) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927751) (lf 9371900862525073948744) (lf 7449927751) (lf 7449927751))) (node (node (lf 94567664820362) (lf 3309923) (lf 1062930883168108564) (lf 94567664820362)) (node (lf 130303739125901) (lf 8264916043329066860560) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028331806795) (lf 123156577386536) (lf 61028331806795) (lf 61028331806795)) (node (lf 1648378493627318350) (lf 116009885630506) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 46731190509573) (lf 878288798956634136) (lf 8707628904894762926116) (lf 46731190509573)) (node (lf 1107989974220161174) (lf 774702703892070424) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 103367511432038938879508502) (lf 1008900880974053420) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8120901689) (lf 738665108900970504) (lf 8120901689) (lf 8120901689))) (node (node (lf 10551960982613777399830) (lf 1116985077504344104) (lf 1071950177184972842) (lf 10551960982613777399830)) (node (lf 69823350956087) (lf 1008898681950502940) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820701) (lf 900819986133090358) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 801728703997820940) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 9002749775282748817420) (lf 1204357)) (node (lf 123705863905425) (lf 12885426211) (lf 107756703383600) (lf 123705863905425)) (node (lf 17114325179) (lf 15033171996) (lf 17114325179) (lf 17114325179)) (node (lf 1013431976714698912) (lf 8265006138411358617658) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 110511187370119) (lf 3260741) (lf 7010609502809062080526) (lf 110511187370119)) (node (lf 92919873962120) (lf 1144037463741677664) (lf 92919873962120) (lf 92919873962120)) (node (lf 99135754527527676485877828) (lf 105563719991326) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257833) (lf 74773166424072) (lf 15638257833) (lf 15638257833))) (node (node (lf 13892837519) (lf 3342709) (lf 93469226237994) (lf 13892837519)) (node (lf 104465014505614) (lf 9371783738148436525072) (lf 104465014505614) (lf 104465014505614)) (node (lf 44535523156041) (lf 9371846801737359360040) (lf 44535523156041) (lf 44535523156041)) (node (lf 15973843152) (lf 116011227922480) (lf 15973843152) (lf 15973843152))) (node (node (lf 12282175639) (lf 548892) (lf 7674692301558441803812) (lf 12282175639)) (node (lf 34638710399019) (lf 9150404799263056248856) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288969) (lf 139650191573046) (lf 6510288969) (lf 6510288969)) (node (lf 17114816699) (lf 1044909887320358920) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2483101701) (lf 3522847) (lf 855760899175481356) (lf 2483101701)) (node (lf 1351717) (lf 878307492667850806) (lf 1062953972912341040) (lf 1351717)) (node (lf 4362575921) (lf 1144016568389681180) (lf 4362575921) (lf 4362575921)) (node (lf 1990891) (lf 9371900854828492554298) (lf 1990891) (lf 1990891))) (node (node (lf 2885787659) (lf 3440975) (lf 936836693356052500) (lf 2885787659)) (node (lf 15771984011) (lf 837748699420655632) (lf 15771984011) (lf 15771984011)) (node (lf 8560262138234951729288) (lf 9150422816960100646942) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7181262891) (lf 855760900584882188) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035389090457605734408) (lf 3342721) (lf 855781796473192498) (lf 10035389090457605734408)) (node (lf 11289920815357227327522) (lf 9372062961325334003728) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14027399313) (lf 113261241024556) (lf 14027399313) (lf 14027399313)) (node (lf 16443662549) (lf 720652915320127496) (lf 16443662549) (lf 16443662549))) (node (node (lf 119307817394313) (lf 139651063988252) (lf 846767993437749286) (lf 119307817394313)) (node (lf 138001394393259) (lf 1143997876692156440) (lf 138001394393259) (lf 138001394393259)) (node (lf 9150593986187708924056) (lf 13422395464) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8523833455) (lf 7674701293364533772296) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 13221666949) (lf 3211569) (lf 7010609501709550452748) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 1116999922454822970) (lf 8707718984583891894322) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 123151745384476) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 8265096213702441074752) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217707533) (lf 3440987) (lf 801722100888240148) (lf 42334217707533)) (node (lf 33538393350157) (lf 7600815242275805528080) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928551710733) (lf 9371873817837565493278) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429720636300764741676) (lf 122606552743972) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1204243) (lf 864780748316999696) (lf 747687701855387684) (lf 1204243)) (node (lf 65424633258023) (lf 8264852997332330070040) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002018649834406084) (lf 7822257251347178405932) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130743) (lf 6272559592575707807752) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550660251) (lf 1116979577060089886) (lf 1044928579018031146) (lf 12550660251)) (node (lf 1423172670715281452) (lf 900806791724777500) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1728715) (lf 139652204838996) (lf 1728715) (lf 1728715)) (node (lf 211114286383168) (lf 6272559594774731063308) (lf 211114286383168) (lf 211114286383168)))) (node (node (node (lf 1122313) (lf 3440955) (lf 7010429358823966933006) (lf 1122313)) (node (lf 57728185999399) (lf 113262784528460) (lf 8781532987974186729532) (lf 57728185999399)) (node (lf 5302198343) (lf 7822176178857304195102) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 1117005965339246668) (lf 16577798375) (lf 16577798375))) (node (node (lf 43431850270731) (lf 3228009) (lf 8560145015501272629268) (lf 43431850270731)) (node (lf 130304812884109) (lf 102264245534736) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028197556295) (lf 7379517376979811090472) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943823) (lf 122606955462698) (lf 16040943823) (lf 16040943823))) (node (node (lf 117108257235091) (lf 13087473688) (lf 846766893926055972) (lf 117108257235091)) (node (lf 35737953558569) (lf 9150359763266782461976) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023641) (lf 9150512896649229615148) (lf 2023641) (lf 2023641)) (node (lf 1121531563521933528) (lf 7674584199774221926408) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 105014166282395) (lf 819749701120606252) (lf 7674692304856976687146) (lf 105014166282395)) (node (lf 69823216705567) (lf 819749693805658140) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810645) (lf 9371846809433940754486) (lf 1810645) (lf 1810645)) (node (lf 3244301) (lf 882793497290637324) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3522841) (lf 765688905688498188) (lf 1204359)) (node (lf 1008894837821472912) (lf 13423370312) (lf 130849266139184) (lf 1008894837821472912)) (node (lf 140200551833759) (lf 900819985864507420) (lf 140200551833759) (lf 140200551833759)) (node (lf 876647) (lf 7822320309438543102010) (lf 876647) (lf 876647))) (node (node (lf 92919001391241) (lf 3375433) (lf 8707709957593427836942) (lf 92919001391241)) (node (lf 127554691580040) (lf 6346364587667236257808) (lf 127554691580040) (lf 127554691580040)) (node (lf 128107132035271) (lf 116558836432926) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241449) (lf 950340894631034892) (lf 15638241449) (lf 15638241449))) (node (node (lf 26939175854093) (lf 3449251) (lf 1044928582776586282) (lf 26939175854093)) (node (lf 130854635749518) (lf 9150449830861283524624) (lf 130854635749518) (lf 130854635749518)) (node (lf 44535523123217) (lf 8265069178910537269288) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679219) (lf 130856849883184) (lf 7852679219) (lf 7852679219))) (node (node (lf 6715326495144419672198) (lf 107214866432028) (lf 9002857874867945439268) (lf 6715326495144419672198)) (node (lf 67624059232307) (lf 7822257240352062128152) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973286937) (lf 113262180548666) (lf 5973286937) (lf 5973286937)) (node (lf 16846332093) (lf 7010564463514253410312) (lf 16846332093) (lf 16846332093)))) (node (node (node (lf 4630618117) (lf 3260709) (lf 1062926485121531916) (lf 4630618117)) (node (lf 10773348921001831055364) (lf 954870335600754742) (lf 1062957271447273520) (lf 10773348921001831055364)) (node (lf 12953567420) (lf 954868679756480540) (lf 12953567420) (lf 12953567420)) (node (lf 8929278100447367282850) (lf 900825483691229248) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476770955) (lf 3391829) (lf 6272631656766815633428) (lf 11476770955)) (node (lf 33538393350187) (lf 1008885487810871312) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302231115) (lf 9150449838557864919070) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 1062926485121818636) (lf 15906726059) (lf 15906726059))) (node (node (lf 88520417992841) (lf 89619861569552) (lf 127554087092280) (lf 88520417992841)) (node (lf 133603213631667) (lf 10200776728) (lf 133603213631667) (lf 133603213631667)) (node (lf 942163) (lf 139649520484396) (lf 942163) (lf 942163)) (node (lf 16443547861) (lf 630578718380752904) (lf 16443547861) (lf 16443547861))) (node (node (lf 972865490711134344) (lf 13087522846) (lf 7674692302657953431590) (lf 972865490711134344)) (node (lf 7010609527555859234970) (lf 9371873814539030609944) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 680011) (lf 139651399532616) (lf 680011) (lf 680011)) (node (lf 8523735103) (lf 8560172030501967134728) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 2617319431) (lf 3162419) (lf 8707709956493916209164) (lf 2617319431)) (node (lf 12282290311) (lf 105564055633984) (lf 1044938474622779448) (lf 12282290311)) (node (lf 46734412128261) (lf 1008919572671741980) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676933) (lf 1008916274136842312) (lf 15906676933) (lf 15906676933))) (node (node (lf 80999653353768227677749252) (lf 3408225) (lf 1044916484390125588) (lf 80999653353768227677749252)) (node (lf 59927477723173) (lf 9371702673355143708688) (lf 59927477723173) (lf 59927477723173)) (node (lf 51132458639373) (lf 9371954882630858309662) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941733) (lf 1004406082002976804) (lf 1941733) (lf 1941733))) (node (node (lf 82814444134824463330082835) (lf 1008913528579162128) (lf 765702099828031524) (lf 82814444134824463330082835)) (node (lf 93696104730988573316399126) (lf 6715371531134182948888) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002017000365523092) (lf 900814488574951468) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783927) (lf 7674512142180183867400) (lf 17114783927) (lf 17114783927))) (node (node (lf 33537050976269) (lf 11275624488) (lf 801734195918815274) (lf 33537050976269)) (node (lf 12685107373) (lf 1116979577059786780) (lf 12685107373) (lf 12685107373)) (node (lf 1663131) (lf 7379535399074901999670) (lf 1663131) (lf 1663131)) (node (lf 3227907) (lf 7010429357724455305228) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40133852274697) (lf 3244349) (lf 936836692953399310) (lf 40133852274697)) (node (lf 57727649128485) (lf 136352529055820) (lf 8707908141265799938108) (lf 57727649128485)) (node (lf 15503843527) (lf 6715389548831227346974) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 8265096221399022469198) (lf 16040911015) (lf 16040911015))) (node (node (lf 43432789794827) (lf 3195245) (lf 90170691289124) (lf 43432789794827)) (node (lf 1062952877763674252) (lf 113259361976336) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100948774286038799349235726) (lf 9150422822457658785832) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1958119) (lf 1004407181917274154) (lf 1958119) (lf 1958119))) (node (node (lf 116558434312338) (lf 900827138058944536) (lf 1062939679261065252) (lf 116558434312338)) (node (lf 66524279136297) (lf 105563317338136) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827015) (lf 9371900847131911159852) (lf 1827015) (lf 1827015)) (node (lf 136905708339416) (lf 6936723444023752441864) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 8191075032088930599054) (lf 927848737165393964) (lf 9002857878166480322602) (lf 8191075032088930599054)) (node (lf 106115691405471) (lf 927836086473162780) (lf 106115691405471) (lf 106115691405471)) (node (lf 778271) (lf 1116992771199696950) (lf 778271) (lf 778271)) (node (lf 3293455) (lf 1071944681640542220) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1335435) (lf 3473693) (lf 7231889365801174908940) (lf 1335435)) (node (lf 303139) (lf 14228676692) (lf 936852081955274800) (lf 303139)) (node (lf 35738356260921) (lf 1008906378532012060) (lf 35738356260921) (lf 35738356260921)) (node (lf 942115) (lf 927843783054819386) (lf 942115) (lf 942115))) (node (node (lf 6198790635083801870468) (lf 3539273) (lf 747685509006147604) (lf 6198790635083801870468)) (node (lf 10994520700901422022666) (lf 7822104113566684741648) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114912455598217) (lf 7379517371482252951582) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638012073) (lf 950352989259120652) (lf 15638012073) (lf 15638012073))) (node (node (lf 44533509398543) (lf 3416479) (lf 103364830920752) (lf 44533509398543)) (node (lf 35737416572945) (lf 8265042144118633463824) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750395921) (lf 9150593959243499175976) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 116011227922488) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330428896601853558792) (lf 13086851100) (lf 765703199339659302) (lf 10330428896601853558792)) (node (lf 94905178124557991190806554) (lf 7822284261949826400280) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711885013) (lf 139650460008506) (lf 16711885013) (lf 16711885013)) (node (lf 16443482301) (lf 936823494652919816) (lf 16443482301) (lf 16443482301)))) (node (node (node (lf 9463472261) (lf 3211559) (lf 6936777489418304241676) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 1144021519950659638) (lf 1098992666072973360) (lf 8412490009117514285188)) (node (lf 12953551008) (lf 109956263641116) (lf 12953551008) (lf 12953551008)) (node (lf 7047258149) (lf 9150485886046581620800) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3359063) (lf 7231862348601457147924) (lf 13624270987)) (node (lf 24741897609229) (lf 86871082516496) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772278987) (lf 9371846796239801221150) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 122606553661476) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697043081) (lf 774708755769425936) (lf 936852087324147772) (lf 114908697043081)) (node (lf 1089973376418857106) (lf 927825091356753944) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1990867) (lf 7600878308063751618604) (lf 1990867) (lf 1990867)) (node (lf 8121147447) (lf 7674476113383164837896) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946378259) (lf 878307491057238046) (lf 9002857875967457067046) (lf 1946378259)) (node (lf 9224218816401005428890) (lf 9150593950447406153752) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1007643) (lf 16643981388) (lf 1007643) (lf 1007643)) (node (lf 1148555359906676926) (lf 9002947931467330224136) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 8781505939988143390732) (lf 9597689991)) (node (lf 26940786663461) (lf 1116999922857476160) (lf 1062953972912341048) (lf 26940786663461)) (node (lf 125908377215173) (lf 1117009263874179100) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 9150512912042392404040) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743109) (lf 3514795) (lf 7010564470111323176980) (lf 95117487743109)) (node (lf 95119232770189) (lf 7379472327789397770256) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 105564391079976) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 950352991003951142) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 1116999919636250640) (lf 7010528450110397169700) (lf 1220629)) (node (lf 105015642742935) (lf 94568200896536) (lf 105015642742935) (lf 105015642742935)) (node (lf 680007) (lf 9150485875051465343020) (lf 680007) (lf 680007)) (node (lf 8121131113) (lf 882793497022201864) (lf 8121131113) (lf 8121131113))) (node (node (lf 10478164998020038606860) (lf 878307491728326696) (lf 846770192461004842) (lf 10478164998020038606860)) (node (lf 35738356244535) (lf 900812289282998300) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 9150422830154240180278) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 8781316788803793485836) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760533807327459983364) (lf 3408193) (lf 6936723447322287325198) (lf 79791760533807327459983364)) (node (lf 31339370061833) (lf 1144027565989544014) (lf 9003074061943710777406) (lf 31339370061833)) (node (lf 44535120453701) (lf 774706002426953758) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500509225) (lf 9372062995410194464846) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9731956875) (lf 3211631) (lf 882795697656070180) (lf 9731956875)) (node (lf 16040419495) (lf 139647641436176) (lf 16040419495) (lf 16040419495)) (node (lf 131405666967695) (lf 7822284270745919422504) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718443) (lf 1062965521945559082) (lf 17114718443) (lf 17114718443))) (node (node (lf 1677910035) (lf 1008913529116033048) (lf 7010564478907416199204) (lf 1677910035)) (node (lf 66524816023577) (lf 116558433779736) (lf 66524816023577) (lf 66524816023577)) (node (lf 1630359) (lf 102266795671606) (lf 1630359) (lf 1630359)) (node (lf 8523833403) (lf 765686706665242632) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140077751713934) (lf 1008913530458210348) (lf 97860293378096) (lf 8191210140077751713934)) (node (lf 140200686117047) (lf 1144008871808172060) (lf 140200686117047) (lf 140200686117047)) (node (lf 1826975) (lf 9150512902146787754038) (lf 1826975) (lf 1826975)) (node (lf 3440913) (lf 6567779557548658819084) (lf 3440913) (lf 3440913)))))))
set_option maxRecDepth 524288 in
private def p38273 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e3499b80491e7e4cac057830d05463ebc4228425267b1f4c99dc84d06454ce632992f8a66f08f411382970ca6090a99acfbd26670c347a453318e1a3e14111816b25fa0a8c1c986a91f4e0bac7dd532f90922104969532d909a4c22983cf49061a4c1a990cf7b1f1a089c19c83d307423ebc7cf8425069636023e8c7d100114bd608b83208e1b1c3411393210ca6090c024932b06024bd47d7532b9e7e05ac7c68f49028e045c56c52f5847a4c841448f7b1f3e05ac12e8f8d084a4bd2990c23d052e0bfc388531d8b8a1ea2386cf8d1f3e0b747d3842b02d608f412e870d05fa0c047bd8faf25eb0c8c98193008e1b3e347cf82dd1f4e10ac16f8f3f047a0b840b5825d1e92051c08b8943064221343e9883d25ba3dec14482ff0e194b7698080591f5e4c74126432f8442092c126834d00b23ebc1808f4882d73e7c7c6816b0cb23eec1688fa705763e1431282b3044e0b4c79f80b705620e8c7d792dd1f320e2c32e8fbf0ca63ee411e825d0ec60cbc212834525e905ae1598f8d044e05ac7d382cf25ed4c7633483031f794c06110834b0496092433480591f7a0c147a4432f844a1c5c980832e82d70acc113816b0052090a980c345068e3ebc17d8f7a82d70acc7c6822702d63eec16992f682d70acc113816b25ed4a2607487a10f324a2a484c909123a23b240bd3030651117622186470a8a11720b5c2b3079a3d5c0b588078f3a3efa1e6c227251105ae1598f8d05723e1411386b704863e3415c8f850566089c006805126020ac47da8f990716110c3238545044a1c5c0a9833310ae1f4c403888902d6035422e423d844e0f34159823d079a3e3432c8fbb05a60b4479f931f1f4d1f8648d88568f5706943d2c7e1102d0f361e68f9e87a31e942e387aa879b0f347df83d10c8e4c347da43d1a642196411383d104814c56223846a87a34c7479f8f8d262a3e9c21583cd1f7e01440268fb51eae075c2a283d110ee1f6448587610e554c9e0358582a6434c347c693151f4e10ac1e68fbf1f764c8498e8f3f044e3ed49938f57009a0902994c88f121b2404486532789b200dc221864103ae15141e8845d111a21da98ec22700924c74176932104814c96364832326474c6447b53218ca61c4a98ec227047e194c32c8712a62b0f347df930d1f6a191c98e86591f764c7c79f84d91a5a0b7498a8f84a63f089c02482e904754c56354822326294c761e68fbf261a3ed43238443044e08f412082dd05d20bac014804d1f0a3cfc7dd8f57044602bc35484d90a8a0a8c22e8845123622221e6c2270cba0f3498e8fa705ba08f298ec3cd262e0b8416f931d054e3cfc7dd930d1f6a13646ca531d879a4c5c16f8f3f05c23eec32e8f8d044e0e2c98682411f6a003c26c92e71f320e347d783011e92051c08b8af4a6371fb498cc91d109d4c5e32e9311844e08f21e6c65d044e08f432e8227079a4c5c7c283cd1f761aa411182e9261a3cfc7da80af09b2190c988531785ee012412043cd9f0a197411382eb1f4e0f341c583931f324b9c0078240879b0bb479f82eb1f4e3e14111865d1f1a089c120804d1eae10bc1e65315815e136498852db844e4b6a96bc22725ad4c4e0ad92e6a6231b2c47a87d3108a0a8a47dc7df11f54c3e48d883ca61b089c028865f04811b3e26c86ce90831f6442048e98c421f7c47452dd85760b4496e8f84a6174c247d346b38d661ad42ed530988560c8a97ec2b325fa3e32983cfaf084a0c8a982c323260720f448d884ca603012479f800d1f1a089c16782d31f4e3eec978c3a725e14bfe113865d0e36090c007833ca5fb4bf41508f3f0d520bb47dd52fd815e0ae414f52fb907e21d648e8846879b075c05782c3079a0a7c9768874a5f3089c12152f79e7e012412152f5870a215c48d8860a5e7111c028865f08cd4bc635b82b0a5df089c329823ca5db246c42252eb8bde154a974c7ef111b244444652e78e360cfa972c22700a2197c11f52e391f24b864888834a5bf1b0406182b0a5bb0e9c7d352db8cba1c6c19f800f04854b6632c870ca5af0ce419d800f0c4e090a305c5eb0b36182a96ac4d91c8d4b4e111805904994b4609681e9259f1fec966c92310494b2e32b87a2a593159c414891711854b1e38d873896af0df41b9837f16ad4b1657e8b8300ee36d2961c0570cca0932960c6f50c6d181e2fc86070f761754281489d920a22727b8c26b04be3dc295fc5f90b4a183295ec5fb25490ece7588eb30b05031638f822d06ba0d041d883b301894aee2c185db0e3a18dc3c6875889671e4c3c88636895b12cc2b684aca5731aec35c85daa56f16ac0da52b58b5606da959c8d70d13247c45b46878d12184c34352b18bce15240ed92af9172245c40e52ad8bc6076c30192ab9036247c46b52a9896e137214ac22704520a52953c789054e0f5c1de52a588e61422951c78f0f7d4a867b98f8704de3e3a94fc5f70b3206041bf81eb253b069494dc8251246203a1dcc5ad036d06e641688df124906c60dc857103610eb61d680c105610ede1dc85d9076d06460c881cb03fd2fee94d8c2b078a2fea94dc3c70796354236ec5f7037a4a4a36ac6d50dba18da94cc1cf03f14a5e04e84aea52b289c5128636a5270f949475291970636ac1b88d8ca51f061c0f3528d8bc2147c26e528b816a02e42ed5289809a090a943c21f0469) (ReplayFast.packedGroup 6 0xe2c10f80ed00b20c5c12486bd107a246c418824308d5187611580b705c60ac2121c22b01ae3dbc1658243016e3cfa30dc0d71ede0984235432f85de243a175c2eb047b035c11e8f6e85d7035c7b7821f05d63dec17d8309060e3e347c28fbd1e920ad44238849122220d423542eb865e0bac7c280d71ede11ac30e88311e92246c18687d71f790cbe1758f8501ae3dbc15a8f8c85d70a7c7cc80d71ede08ac1818f8d1f7a19a4197883d123620c423582cb05920b3479f8fa71f760e8c173429f81ae3dbc10f8f9f1f1a09cc17592fd1062246c41e829f1ef6186c7d787ed1f0a0c0496e8f488fdb186c7d7829f1ef60bac97e883112363e7c06b8f6f1f1a09cc3eb861d2669186e14f8f7b05d64bf4418891b108a20f47cf80d71ede3e34139821f06964c0412582491f0a185c30d454d8b521dca14fc29f1f5e0bac97e88311236211406b8f6f043e0bec184830711223e12175cf8d01ae3dbc164854d1f4d0a7e7cf8f8d084a0a7c06b8f6f04e608b410f87ed1f0a0bf47a482eb1e7e0b9c7dd8645059a0c8c150823285d73e7c06b8f6f1f1a09cc17542e78d6e02dc17382b08fdb3e7c7c6842501ae3dbc13982b506434bf4983883285d70b2c08b92fd05d30c84150d31910650a7e7cf80d71ede3e341c592f71f5e109414f8f85074e3e9c16482e925f90a7e7cf8f8d0716035c7b78273043e0ad43f692fd1062246c42282a1053e3dec05882ea8fdb4bdc7d78f8d01ae3dbc15a8f9f084a0e2c139821f1f7a1ab43f65307923a213c19152fd9f3e035c7b78f8d04e611aa97bc38b07620e847cf80d71ede3e9c7c68f85056a10ac13992f681d703042ed40e781ce003407552f785d211aa978c5ad03694b6638f858290c3087c43088671236240441e8837049609243098001046d3efe11693128faf1ab43eb48919f7a3d24423c6ad1f6911ae06b8f6f043e11aa30ec059043e187412686130c2e08cc4488fb48c3b087c41e883f123624744188847046618547da446b8466187411886451f7e11ac7dd46078ada15bc3034879920221e2944c7830f4d3ee61c28833123a218a7dac0b105451f5e33487d69ec317ac2a9490f808e4a22477d28b01d12246976883090ef234c4484859a61e20c23efccdf19ba0f1c5ed47d38cde18da386c4430a8a116a2a6c22d01ae3dbc15982cb056a0b3479f8f851f7602dc978446b8caa035c7b78029007a00e47da8f57088e1534235461d843e192411942e9906a244443b83ce8543211441e82a1053e185c002824c8487035c7b782b3056a0ac47c2423d9f1a05ae1398f9e80d701ac12d40d79f1a08f412e816b0e1a3e141118f9f04860ba47d3842b01ae3ebc1c787d525f90bae1858f4881af3e3411e80d71f3e0ba47d3842b04860a247dc870d1f0a05ac12e82eb1e7e0bb47dd86a90c724c92175cf8d047a3e7c1748fa708561c347c2816b04ba02bc3ea80d70e1a3e14111816b05461ab41848fbc85d308f412180d71f3e1c347c2822302d609747c682eb05d23eec79f86a9015e0a8c42287d3109a0c8c1928425022e3ebc1838f488487035c3868f85044e187435486ad1f763ef432c824300920c2c99547798fbe243a3b8c7710ade1de230ec23d01ae3e7c7c6861d1f5e10943868f85044605ac12e82511a4a0d147cc92d707161fb615087d5a67a211230ec0d7047a0a24113830706124cac02492d904850a7642881d3922223ba0e8c1d303a2009a123c3f5076d035e3868f7b1f0a088c11e825d1f3e0a5c329824701ae3e641a3824b107e1f544238859053a1c347c2822302d6089c1e68f5702a60cc430e82a3015e4bda14ec70d1f0a088c97e9331072602bc7d382e91e7d035e11e825d1f3e3dec06b8faf06963e34212870d1f0a088c123824b107a1f4c0b5933a81af08f414b8653044e035c14e8243061a0124995429d9f7a3e343868f9f047a0a740b5825d1f0a3dec12386ad267a1f5e111883d108a093430dc00505450a762188f8c81af091c7cf870d1ef63e14111816b047a09747c680d71f7a1ab414e824b049a4b4c1a180051e920a8c42288470fa61f5442688ff265a10742158fa71ec20e840f9841b0f5a1b9214ec70d1f0a3ef4356822302d608f412e8f8d107a20fc3e987d5109a211c15180af1e7e0ba498540d7847a091c7cf870d1ef63e14111816b04ba3e3406b8343049620fc3ea8847061a3d2405882a30d523eec17582ed1f4e3cfc0a3842b022e0fec57840d78e1a3e14111861b25fa035c14e933e81af089c11e870d1f0a088c30d92fd07160ce40ad8f571f3e05ac12e8f8d05461aa47dd82eb05da3e9c79f80330856075c3eb83212636035a3ecc91d0fd91f5e7c681172665186e11e82470e1a3dec7c2825d108e1f5441f92d32665091e7cf870d1ef63e141118f8d0c2e186c99b930706860d1c1238f99267e211442487d30fb221343eb932d08563e9c17493211e7e053c0ad80af001200cc7ab533f8e1a3e14111816b044e4bf4151838b015e0cec79f871b05d20bb41e8532d847a05ac12e83231f194c1e11e93371ef63e7c3868f85044605ac12e8f8d260e001405782491e7e20f417487d3265a3e9a983c23d1ef619a47de86171f3e1c347c2822302d609747c682a3108a211c3e987d5109a20fc1248059260d4cde7bd86691f7a185c11e8f9f0e1a3e14111816b04ba)) (q (ReplayFast.packedGroup 6 0x227c0978803910e200a455c5f919b634a49c58f7b040a22ac746c37b16bd22ae9c585f91ef608241028d29039e1e247ce84092762065466d85ed0b4a17e43a78ad9063e03b4304850d2732149c05393df01ce04b43fd892311563a3c7468f330bb6160c06684b508da13dc6b153e1924622aa7cec5ed271617e47bd8209040a34a43c48cdb081a4f149f08cdb152e2b6c57583e72732029c56f807b1f394e2e6948cdb27160df469a538b9a521e249e8840d27c608249f2938aa7c30c7c9f053e599b60c7c2f693e0a7172ba42fc938b0f8a2baa9f0d39927c14f8e2f685f9253215c430653e199b6029c7c393df80ea01e45b241a7a5164e7a0cfc1a70aba067a9e8c5ed273b17e4102939c8a9f1e249e88c850a9e31ec9f093c527bd4f869e88c8518f6103c9efc7c719114d663a593370ede4d6479f454f8a9e31ea9eec5fd27154f463c48d2927a234cc9ee93c527b54f7620893db8f8e34da2d9c5bf0b66077290bc7b7242d4bae29d92eaa7b314642f185f1096e4f5c3fd88011246241445588db09ee156c30153d7819a144c09553d58cfe165403c846f0a2e124a9e8cd290bfe1e249e88d7927aa1f149c58d7aa7ab10449e9c7c51af54f462ff878927a21f243e3938b1af94f4620893cf8f924f363e38d7ca79715c42c08772a7931d34345876ea78f160c3b7869b08f5153e3e48c8688bf117c2a753c58bfa1d2c3de53bd87a24ef43b952eb8e664baa9e1c10504394f062c69392a77f46ec26a9012a54346a414292a0a77b1b5c369936ca7771d3c9d8819505fa0daa9dcc52525794ede20a87bca76b05940ee53b38e4a1e9a9d8c5ff032a073c0ff53af8afe15f41b353ad819a076a1b2c72f0c6d0d8e1b1858106c94eae0c785a103654bf62ff92fca75317e49ce53a781324ad29d2c5f9271d02260488089004d4e8e2fe87830eae0ffc3de486d923e21b29d0c535089e151a9cfc03f01c92176491885ca73b169c30646ff8dfe4e6a45fc923117e159a9cdc7510eaa18da9ccc5f90a56168c30448b1920a22c29cbc07703494e5606680771e6d4e4e0b281a2a72317e4422538f8a62183a9c6c4050bfe1e0c9c5c6fb0f7d4e262ff841125314c06259840707760ef419b9300a70f14a428453858e9e1dca9c1c69326fa18da9b4c3d526d14c4e41288271246247c40c88b5119a076c9898548a70301dc0d0537f889e451a9bec6d30f0e1e8a9bcc5ff26f111ae2ff83fd08d6017c0fe446b8bfe0ff4996846b0396009a9bdc58f0a42180a9bcc3f725314dde36f83149ec314ec7b0482f910e20ba9bac82906a24dce48b885ea6e323649b7c91710254db63a6936b8e9218da9b4c7890f4d4d9e066859700ee11bc74381a526cb159c4078923117d242e488890aa6c71be428153618bfa10140fc85d90f794cc69988824a6bf164c2f881c9268a079a9aec78d0f1618da9adc04702e6007407453598a7e1e2c39153578be2146c30153558a76154a9a9c18725b94d46442889103d144ce899842b22414d3e29d854ea69b056c19c534b83860f1c0ee534983ba4d1e4248810900f06f40c0880703cd4d1694d81a2a677060496e40a98bfa106499d40a7814e002c05453438f0617b43d34f3f8d263cfa99bc74b0bfa1cb43988783266d4d060b28f6f8a6a3dba99fc74b267b17f499dc7830f794cde3dd93358dda1bcc31b53338b5a06ca998c92311a94cb62ff83fd032a07e2487c5ad121d4cae2ff82051089102e2fc840a81fb073407e81f69f3f163429a8f9e91bb2374990c8df11094c6e3a793198b521a6c3bb5313899a1702490c92312414c2e34d8712a60f04540ed5301855a18da97ec409032a4a62205c59f0bd6183214fc40b053d4bde2fc8f7aa5bb17dc1f081c903cd3ef606680771e5d3eee24a88b7916e3ebe48f88989173245c45c4f9f8a96068c7ccc8b7123e20427c6c78f0e9617f41fc87bc9f0b22dc48f88269ef716944224f6f8a963d5e45c8917103a07727a4c66d0f753cfe3a585fd0d1618dc3c686ed0f75243e0c781b291f31cb439886369123237c4164857a5560772424c91f103521162f6860c907b2094491887c906b06f436e880783ba1fb6412892310311f5e0c592988c1717e430546a58b3e1dca33dc5930c0511ae0e681f8846b00f411a434d86fe16640d242eb8cf619e42c1429f8f1e08f63ab87bc80d708a433d806a82d70a7c7cc80d71ede087c7c6816b05d60acc15a82cd05960b247c28fbb1e7e3e9c05b83211eae00e40a9823d069a08dc418891b10ae0ccc38b8806869b3e3406b8f6f05d60b347dd82c91f4e19244034321808e03a2175cf8d05d63ebc06b8f6f1f3e09cc2128320848702dc070416b9f1a035c7b7816b1f1a0d3479f80d71ede0b2c2358f8d05d63ebc14f8f9907323e1412182fd1e920d3479f811701ae3dbc1658833123a213c192434d85d63ebc14f8f9907323e14115838d1f4e0e2c7c680d71ede0b9c30e8fbb0d4a1914166834d0c3720d448888f90d910d367c680d71ede05ac7c680d71ede0bac7d7829f1f320e647c2822b07161f5a121c2eb1f5e0a7c7cc83991f0a08ac1c58f8d01ae3dbc10f8f7b069a097c1218f49060a3ef4334824b107a246c418861b1e7e1f5e1738fbb059a11aa30dc0d71ede0b2c30d8f9e84873e3406b8f6f1ef6097c14f8f9905d63ebc1a683991f0a) (q (ReplayFast.packedGroup 6 0x22044418917120a204c400812f019a4f9c5b38d570306165c0d2481b952e2b7c5708adb0b2e01ec2f4818317f60694572881125d6247c0af881b269535267468d5d16da01ec5fd8d7325d6057c0cf8811123e206c9a585e91acd2d8e69487ff18f6336c14f8e8d15ce2d8c6a48d5100f64d4c9a880a715ba352c073831f019a3cca573c8250bc61f1c6b08b71251e01ec975815f15cd31ee3ff8d29053e336c9ed8c7b078e34cc2fc85ed0c1214c407383db15b234b418f80cd205920b64169321086531ee6aa8d51284e17d42fc85ed1ef618240de83e9041e149c56e8d4d280a352a412c7c71aa91ffe694829f19b61ffc2b5856f104a217e3c1938a904b20942d1885e9047221c4114825904a4f3ca16942b0b36503c94787c516de357c63d8d74a51f2dc46b08d7718f701ec5fdc5e702ca2b9e0cf9347269520962d3885e8fff34a414f8cdb0ffe503c5738ae318f64a3c6a88bfb038650bc412528f98f6503c2f887c91aa6070c1e3942f190e0f84a034c8587861e9a573ccdb1a521ffca07829f15ce4edc94793531aba35446428b6d0b2e01ec0c081a525364b729dbd3cf28564d4e2f6940295cf50bc57353518bda4e3a6bcc07b15bd2b9e66d8d290ffe4f3ca07942b0bda4e3c05380e715ce2ba46b48b6f00ea033479b4ae781ce1f145b88d6115d64fa403d831f1e651ffe694829f19b61ffc63d9351276e2b8c6a88bfb038620941be8d78904b2b8c6a88c8507c217dc4ff89fd0f0617f437d87bb0eae1d443aa8d4327a64a4c573935310494ede3c185fd0be21f246a98c8703860f1c1f0940706de4edc6a25407990e280450187830bfa4f7437d84150f7635143a8875525264f4c4128ae926a7248c18f9352a7a714bc388870f0d2a4f363698636a6a721f421953519a521ffca178c7aa54b1bf49524c7b90be2b8e2f6939890bf217c9e68d7890bf1f249e947ff9a520a7c66d9425280e17f43ff8d5d1abe35242f688450c124f441be81c3078e083c2938c7d15be35642fb83e126a11ffea0385fd1a520a7c66d94330bda211430493d1041e149c63d85f7037a1ffc6a98ae91ade35a41f094048fff06f42fb850d06fa19fc2ca94350e761d5c9b1885f0ffe4a4c412892310fa503421983c715b91ffe69f87ff15b5217e18f8add15c62b6c2379353030e20944148923122e225c42f849304d20d529b1c78326c550d63c19428a8670a7c69494251a6550c62878d66a85f1e0ca0b5407853e34a4a1294071abe1f146b0540799b60a7c694942d038650ac2fc85ed0c124f4428685310a4e31ec2fb83e1280e1f145758d71063e1ffe07a87fea85b354c3e28d54a8574f4c6bc54279aa24f4463c5425a79e4a3e3c1928f0f92357a947c7c9284a070ca1487570bc617c46a283df282e321c9478825124623549bd9427283a2ba2a0bc5fd0df6505aa14c5fd2715509e2c785e30be21f2430185151add50963e48d52a84720749b7819ea8431d3c3bb541f819a3fc29c7c5f904124e3a3ffc0790ffd4ede3ab93b6a83b17f437c87bb0afa04249c3541b8d8a1ea2a0cc67d0ed108f62ff84170479505e20c87bea82b4f8444b52d1825609fc09452a58bfe043c95245538a6a15222a7c0cd03bd0a7e2a781e30aa617b414f92d10b4a500aa09c40f0f794b4696893ef1a6d500e2fc94030c1950462988214a81f0df41bd8b6ea5a34b44694540b8bce4d660b28f9ea5a31f1469a429f8aa60a7c9689358a81301e409753598b4e4d6469b89eb13da4cda968ccdb1a52154c14f854f07d2169c2f685f90c1214347bd820f037a17dc9cc852728122b646958d2f00f203d49685409863e2b629d6c84910fd0a7e2a985a70bda17e4304860d041e5024286854f1a52154c2f685f719b64e64293829f15d2357c6b78d69063e03d423784b7275a4f5a14fc5530bda4e642a78d290bf2336ca05940f063e01e4a068923104a1b7414f80f50fff4f54096889b122e1ffaa07d3ef1ac10a7e6b8829f1a7d503603c88970ff64f5409780cd1ac5502e9f78aeaa813153c694855319b60fa42f685f90c1206f42fb85270f8a501e5748d6f1ad2501618f80f503d24b3c9eb5351863e03d49a88432a80708542988608a7ef0f0c0ee53c588de124a9d6c4f727274f843fd4e8f8bd24eb22a9c54f037a1e2466d93f71a524f147478b6d06f60604a0188251246203c40c93930b0a16346b9853b0e66359c2f48552a80706f42fb86dd03ce350c1f493e31af54e4e9c981a31ae6057ca00c59f25d53a3e9fb8d290f121f1c7478d36a78b4f146994f6f8bce3dba9ffc5ad0ee54f169fb8d290b5a4f143e393598f1227ac4f693591a6d4ff63a58772a7f7113c24753c593d627b43e393371a6d4d662fe874b278a1eec3b793590e060e841e853f993f627e499b53f79a524fdc6bc87c527de35ea42dc85b0fb7002446987daa7ef4fdc9fc8d7d27df1e249f753f98f8e34a29fbc7c91a514fd63268636a7e706040d153f1813214bc0a553ef881e4f729f6c70307a14fae03a81a4a7d32bac0668d6aa7cf2b6c0668d3c8aa717bc3d385530786057c0ee53e58bee0fc494753e38bfa0a7a9c5c6fb0f754d8e1ee93dc9f3b11cc9b14e8f881e4f12455c8490ff9153e2a788ab18e931ee6438c7b0bf2336c2d3860d0c12083c55e831f0a1a4e642938c7d190231fc03c93d5019a) (ReplayFast.packedGroup 6 0x52760c080f50342526e9b79470a93316040fc546d8a4a51b2a4bc69d0ee1525623780f5292a51c2a1bd4370a95525644d8492a927168c306536583060de439f94671d4a4d92a48c4df291f229c40f53e9a7d2067aa46c18101ea2452a44c4112911522e050801702e552263c787bca90f22c44154fb59f6a12ba642cc8503b952162f488491146076ca41c5bd09b9520602380e0a8ff3e640cf542d882650b2a3ec567113a124aa3dc535096212b4236844d0fba1a242a35479839e07faa3bc01d02e551d624a9473916e151aa38c829115e2452a37d39b0f75140695c8501098951b62398504a8d74f24a34c7ff0f4d519e0c183790349519623784f691931a0446488eca8c7011423254618caa1dd2a2fc0b301d151762d28608a8b706040de81e4a8b31e642ed545783b61fb40f25455914e22ea6a6c5e5089e35342a954538b364e42a28c67d0ee9513e32d846692471a2444d936f0a96068439285631245513639383850ef221a2a25c5ed0c1d51262d2861085d30ba4943544788de511625b84f6a88716f427b5441a5c24a1aa1fc6c507a10e5e1cb887aa87b1e0c3df492f8bd205949e0844f125d232e3ed88caa877168c30454398ca2119aa1bcf99034150ce1288316a85b09441b5542b816e03a2a03c5eb0b3618229f4c7610a954f7e35e82b0a70f014432f92f8a6f71be49a0c7830f754b0e9e787baa58312dc27a52b18f065072956c5e328493ed62be87769f3b013c2334f71820a4ec2497cf990aa524b612883629247501c249491f8ca2118a488c9110e21247623984a892370dd49ef4917808201142a849158be64fa2488c6b12581220e2d4888288d7065423548078bee201a482c5e72681240e29a92b0920317c495640c5803a031247ec5251f3923de2fd938691e717c49bd42358c9608d2473c2211f69237e1348f70910f09c496141e98bee07a2124c22104910cc6112833086670894199424d84420932125c22104950a8e11182a2854b088c15244598886116222dc44308b508ce10f823289ef17cc27b454b8a6a152a2a3c5350a8d07b62fb81ec83cb17dc0f241eb8bee07aa3dcc5f50f7113ee2f984fa89eb17cc27a44f98be613e211bc21f046d08c610f823090e7221c439480591be2012410c8df1041202e488880a8fcb24443f2486592222192464c91d1191222e48e888a901324744044833923a20ca472c91d11ed229e48288a6900324144004895922e2252462c9171229230e48f88c282af247c0ab48a3923e228a43dc923118921ae491886a88e321ec23848e390f624ba469c87b1205234643d88f2912721ec44947f791a61fda3f3c8d30fcd233e480892c90cf2404433480d92022032310c91b0c411f4648d87d0919b246c47e47f392361fca310c8e30c41232e47386209193239431045c191a21702463c8cf0b81231646585c0918723342e04567918a159a460c8c90acd22564618566900b231c2b347dd9182159a238c89508e1055e402815680131f7400454298cca093e110824ea84f061c0f3c5f703cd50962c986038be2180aa10c01d067d4a4e2fb929288bf17bc22f4f498bfa3d22a09c5ad28414a9629292a4a81f1e0c9ee540d84264e929a6c22d269921162fe884488bb00ec22e48478446211a963c65d258d4b9e11692e6a54717f49514241844e0902231c44708c511a622384688e4714fc39143ad84560eb211fc227047d08ee113823a84b708a412d460f8bf2183a306c5f90c1918262fc86088aaf14ec2ab45518a7615422aac53b0aa9131622584c488cb111c2324467888e119a282c5fb0a0918462fc861088f7112423d42b184560ac2283c5fb0a0d140e2fd85028a1317ec284450b8bf6142a3ddc5fd0f751efe2fe87be867f08b419f4341845a0d0219ec22d06790ce61168338867708b419d43b9831e0ee20fec5ff03f907de2ff81f6a53317fc94c41f98bfe07e20fdc5ff03f51ef62fe87bc8f8317f43e053b188124ec2173c22b05cd4b7e11592de832317fc0c854078cfa1dc29c1c7730ee24f243a4938283ff17fc0ff540587ba2d8a9f6c4750b054fa60f285bd09ed4f7e0c1867b8b2617c40d293710cf54d7e0c0935ea7a700fc04f445f8a761cdc22f4f498eaa3d229e7c7370e5e4cd29e6c78304794ede0ca8582a7171b4c9cd53218cde1a8a97ecf39202609c482a52eb90da209a054c74b015103f62ff80fca51f0dd40c18f9e9153237c4544faf8cfa3dee39287709d1b11bc95484911f5e228a6b3c18f036935462fe878f2825353645b848e9a934d240cf4c7b840a4bf23ebc5f9040a1f5a5b1c5f70302079a42fc5e702ca4d2a412c5152789204e0af81b28fff1e1c3c28636853f34a414f8cdb0ffe204c2b5856f0b5a167c2d285a916c6217c412489b922e226a2a4c53502ca4d2c957854897f74fb43b84b639aba35446b98b6d15cf01ec1bd8bfa904b20941bd87c716e1209641287c7251d204e3ff881315cb1e0c3a5942891071a6c29787130e221b5c36986f7110318dc47c87490edd206e36b93cc9027204c5718d2927b634ca409c7ff1a520a7c66d8c7b1d1a2b9c5b188131ac235ec5b8807b26a64d4405380e727d23cda409cd290ffe336c1f18d4926a617b469483c719b61ffc746829f0bfe18249a8850d014e204c1ed8ad927be104c7d14813878e206c18f93df0866)))) (q (q (ReplayFast.packedGroup 6 0xf0c40349238bda082c3ad85a528ba55ecab793070e4a4f243b893fd0d261c245028a0729e51f2e0b285e70b1a152c45a92cd260e545456d417b82f62d7a275c5a90a9a4f249b54295a66254ea0bdcd7317da34a427582951a6635cc3e5417782f6003c0bb47cb92461f2a495c5f502ca179c29a8c871aa635a40de877f26265282491c92b03021d3c98c81650bce248c63a49fd80ea35e2495c74f263205942f3892b1247081c56c89231a5524ae3a7931902ca179c49587250a9650143448c7d11ae180c28d8c7e925724ac1e183d518ea349c1f7880692571dc434e8cdb0e9e4c6421b83f31a5601ec0d0880f26de4b3446c935718fe52846a54295852a34ca441c51f019a240214acd29052a1f2e3e18d34852b1f2c10382950306349214ac1650bce2b6449188830e4a152ca1b868900de01d446b8cdb0c061a74286851f052a1c4438982970cee1ac44f988f891071dc434e869b19b634ec03a891b0a3e355a3e5c2170226546c3e58725280a31d23e5c1650ee219f434e869b19b61f2c1ba8d3b00f634f428d8fba8f9705942f385352782203c408936f0d1223642a986030f9634ec2278d3c8f974b342fa87452a2a22fc4d889b308fe220c63e44eb97da35cc69487cb09d61fae9d18d3689d734cc27587eb12561014ab2936f11b25542495cd370bce1e0c3df86f9086e559caa586028fd7081c56c44eb842e044ca8d8c751a4a179c4958603037a0594275940f13fa0f742a98f8503cd13ae0de85f102ca179c29a95651afa203c408957d0e7e4b3445f88490fd6079402d84eb03b61fcc05680fa93fb06f40b285e7281e0f740f38827105221249b781db294a134c6b4492b837a2354ab392cd2a891f2e6948bed1ae605942f3875b13fa55849d1874f263235844918aeb040e55ec0c094050f961c9449587710fb21a74abe957893fb27fc4fe95591af55586694957f2ac234daabfcd2917da35cc3ad8165042e044ca8d957b280a1f2c392892b0ee21f6434e869b19b655f40d093c100f60dd469d557d837a179c407881126de4b34424868911b207940ed85530c0602b401b84d301b155ee64489b113665562abcd57919b5248e03b88f30a42248aabcc07b034155de2d4869b095155c67bd8f6ea80b06f40b285e70a96241445a83c3259a501421b54578b1a05942f685e703022b64983872526d255cc6a994572942357cab88828aaeb1c94ab9c5a527094c1e0c081bd0b1a05942f394370a9622d445e92cd10464c1c0f25571a6de4e02ab5c4b72ad321ec40c543f8e4a50fa944c403267935560c081bd02ca179c1bc94a51f3e203c4088725259a21249b494bb03ba35541e19288990b05942f395692ad62bac7cf88110f063212a91c5ed2a45321639288491909515e0de85a30c1235a429180cd28ae35baab7c5ed042624fc4a08ae915d6548e2d29522aadb4a6ca8a556b95b65294574556791b24dbc46b884902ca179c1e183d503ba070cab3556995b60de457455679aa6529469c55659afa52946a355638c9a0f42ab0c405267d557e087850a91d323a40388008aabb149c37e8710aab7171430455598f064cdc3a5933f0f7610d45fd5553aaa62dc2aabd36f034155561fd84369247235c49188d8aaa71f0c5b753eb87024faaaa8d53b0a3e35ac3e18d68aa9f2ff43e18bfeaa9b147c2908d56aa97147c28c8d62aa93011498a55478896176aaa2c1e707ba10daaa1c079025955061fa8436aa7f1c6c1dd553d8df23562a9dc5df0c0554e637c8502aa6f1c949b455238f061d2c99f87bb086a4ff43bb87a90e621cb43369522aa6b113c9345533a59a52eaa98c257004d54be02492f8aa5b0944148552b88e20022a94d2cd2941549e69a87c31a6d549632a95238d6218daa5bc0f5296e13e2a90c2ad0779547e07a8128aa3b03d40f254a183925282a8dc18303022b6c1038c769ae7546c5b585931ae5546e2c6858716d9546603a891aaa2f224c41d53b3a6aa4d3c3d1817129f512563c185e9037a113c481815f2766209c44c848f092a158c03781e7036a0f742c087bca767212434481df0a8e0f0c9d955058f761ef436f83dd2a0a13eaa8ac1bd27c9544e0de81e6aa2311ec2c1545781ea515aa87c0f528c954362a3945509c1542e2f292a928aa151aa84c0cd089e3fbaa83c87b11415416459882f03d1540e40c92cd27c252fea5f81e4aa03196c23154ff91aa180a48cc82f123153f607a9076a9f71b5c23354f98bde1ccca7354f781660382a7ac4730a0553ce3ff87a2a9e306f40ee538b8dae4e2aa77c4b710f553b60258464a9d716b4a7094e98b0206caa73c5ad2705539607a81e8a9c711bc96054e18b5a537e34e8776821b07fc085810d004d53769988602a9b7025c0d854d98f06535e3a587baa9ab1b143d14337866e1c8aa69c0cd20c553462b6857f03691a6634c8636a99f113c94054cd8cbe4c52a65c51f0c0553262c081b6a98f22c446d54c5831606daa60d4c10a95530e2a994c18d12235c30154bf8ac613daa5ec5112581506ea0d84dea9770fac0e49426a9731d2419d54b78b7a0792a5ac0cd089e3a32a59c063052152c62d1852b0c2152be42481daa95b1e243d454aba6e24ab2a42c0cd290952a63c194a78eae10543de54a583060de49e054a3882e07e27ddc44f0bca3eec2a954a187de2d8aa4fc04b08cd) (ReplayFast.packedGroup 6 0x8c276ecedd1e463c2413b8ed29e2716b43bb4edd9dba3c4c13d8ece9dbb09cc1408edcac9316a42d680a4ac8b00bc94340af815e5912b23c49f25e55916356832510ea0a8ab21c0590cca59061929303049958fe30986170d9558f604088930fd1566e200959a94e329cc5388026ab37081cacd563b821e4ec2b1cc03f026257a2b1bc59f0bde1ccc9a756358dea11dc28144a1894219440228468aa3f144ca8f56338a964abc747550d8b125432a30c64d28c102ee0ac80bb004d4cc62ad85630c064cc40f35631a05a45bc16c9222ac5f011432884a108cd58b616f962b809203a2b14c2e103c146062f793149ee7195c32d83d0914b146c4524f639ee609dc13582831ec53dce8c0827d04ca3dca8c0d1811ecd589e8bd82d5207545968b291f123220ad49105165ac4e0adc1649164ac4f45d415e91cea017402c8c8905505964882805d627206a0b24805562785aa0b3c8ba46ffa67a1e0c37f562584ca09ac8b74d4b8042004c0744add95ba2fc40668d4aac4707542ed5621835a027ab0fc659047d3f6601c803d006a3f62a60c587298158763b29042a7cf4f9c5f7561b90062382b0cc20303f10a562c38294ac2f0334097561584224e42b08d61101aa032c585561382ca50fab08caaf019e309ab07caef06363372b06c5e30f971f2c413560b9b3a0fac64d56098d7a1872b03d185056a4782b02d1852c07497c9899044ac030b348ad503d856a0aec15c917d24924c4c81e5481a5165202965c5ef0e6e4b2c9a755ffa3fe48341cc91c4abfb21240ec55fba556077a8ced00f233a0b4c8bd55f9a5be1af41d685daa30309c48a65159a2b257e490382b5230157e615d82c122d5477600e8178a2b347748e182cd22b157de94595cb01c13ffeafb8fff056a40a2afbc2bf057245aaafac0cb1291078632c931083b307642da81e08cdf19bc3ac55f38bde1b5c39b87a2abe313e4af7c5b10c0557b682d875f20a957ae02595e98166038aaf3c0b701c55796299871309fe1c2aaf1c04d0aad578664d873f19154f3e02680510aa14b0e9e792c30e1d577e3d492c30f4d0d4e110822506a55016a0288d6abbb1a3c37b8710abb720ac45888290bee03d423788950b6e13daa57d4af104d57662cc81a2abaf166c2f595d1a69e57449aa55d58daa1ea2ae9c1cf042d57460278172a28b171c2e483bca1fb3fb487e93132289573e26080268aff1424283857f0bae07faae6c59d0961572e023804b0aa157263ff87a8a5871e0c9c592c2820703fc08180268117024c0458026a627012498954aba9564f02ae3c7bd0dff1bfc3df55518a425542ae2c5250df21c42ae1c7c317092296227846f0bbe2292ae0c69f0e2107ee0e781faab7f15c42bf84aeab7b0b348af55bb8f862d1aadcc62f0e71561e04d9586ab6f4bac1cd5517aa2e1162adac3f703f556ce15382f6ab63161c2f18827259a212434488d503b6154c2698602a87f161c2f3851f019a180c48088d70b7a228c34484df287e152aad7c683010256b63f388f0a8830cac322944110a156ae3e18e2aab53072c2ed55a7816e569601f80e2ab471f0c70355a1819a113c7ec559f8db61ea21dbc2a7076d56760c18181191535ee0c18d7aab3704140fd534582ca16340de9344ab33060c0c08bcaab2f1cfc39e8c22ab2b1004a4cc10503f94d86a4c860d0ade15c49b054998b92171c2029499080a1ef2ac9c6fb0e152296954950b114a226c3af848ea8fb17cc237947ca6b3179c0c19358ab2306f45b1558f8db60f42ac6c46f259154362f2844f2a19562e1f59345830e4d14a13558988de5272abdd57b20760afc8ea55878d3e14bc25655858db60be2ac1c3eb193955f6abe95852b06471c16a9016ab0b0ad416582c92035560e15e82bf205955f6abe916f1ffa0b0c8ab557daafa3fec167915cab030ad416682c923e555fe15e82c1244555f615c82b7200555ee15a82cb204d55e6913903b05864752ab7c04d2acf197497c44a38b22128aab2ce2b0f8638baab1c6db05e555865a987c3169d2e465c687c3172155660c0934516c5554603b867aa93b01dca4e554b830e060c5a844a38b1616645dc44978946125c2c155458ce219bc2c154b5a96a1412a8dc5df0a9553ce5dd85931d0152d61868502a8af4dac3ff54059146137a9b5c64f2ac54d5e36d80e4a627196417692f8a497060c0d150dd889e154a7a1c73d0e7e382256dc0f515b535ee0c08ca49af3113ca854d738a4e183a6aac3f5054e0ef2642d0dd0a8a492a43ac875109d2b6e7e08f43024241ca502c59112011fae2f181bd29e20b3c0ed417b9a6205ec5af47cb9092077a0bdcd2902f6082c1098bed0f961fac63a492b8f721b7c38547eb8bda16343f59457280a1c949b48d2712470604a5088290ec24dbc9e047cb95c6163410582131246281456d85ed03021f2c392936912561d849e0880f259a5284a8a8d38925716344954c7787860f42502cae30bda163410582130bce51742868527140a2af463e8c7f190201dca5a4a058b4a17b4a2e89230b1a059410985e7037a06043e58725140a1dc434e870919b60f4403a83c326920682502c93f12824e0a491cae30bda163410582131246281456dcc77190e31f40c18379125e31fa502c1650bce06f40c08c85260e1c949b48a051aaa3492502cd451afa354c3c183eb0f4e)) (q (ReplayFast.packedGroup 6 0x5b74a1a57178f06567ab8ac7a90f4e1cbc36a5713916222ea960c4b727c221ec2af92c0ae230124b7347598c5a18cc3ac96d2ae1f0bec1484b5b86d60d8c3a9833e953f2d6c03c8a9eae1b127c24e8299299b0144a66570b88ca118c97980450ca20a62b84c7050f755c1e2278b96ae0b3dcc231439f809a0902112c223044a0e7ab81c04d2dd15c063268298adff056c19f56fd8596412ab7dc59b1ec2513cb4956f9a5be176ab7bc6b705615bd6113822b05e150e624e943889fb13f42ed56f38cb209025decbbd089e2ea2b78c36306d6064c19f435d8cb6012c98a435b86ba0d6c2c156ef8ad6176ab76c6550cae155ab75c58b0b2a398ab74c65925f15b9e32e8240a8df1be4a3753eb90524dbc9f556e5854e0c52b71c6fd0212141aae2c0bd062d51be47e95c50baa12fc34a946ea5470fe495154b3a9660a6295ec52525795b861ff8436a96752cc05042a9862e0aa418a56df8df21e0c3dd96dda7161ea2b6dc063014556e631295b8a50719f42565281896e03d40f2948709ed43ce94190f30a8a4a021a6c3e1030259fc94d834cadb31a3c34b935cadaf45dca7991d0adab0ac431292f8ada7112429e8582a50b4a142888c40ada3037406f8026a50b143c28d8c56a3fb490494282bb23f95b3e81d85451fa147eeb6782d3057247eab67d237058e472aa74c5690aea06ca0c6c56f29d101b60c6806cad9b0784988865d0f455b2e7ee8fcd059a3f421b4c22d04520da2b60c5730a7e0cfc1b456bba43a489c2a290d2ac87151491455c781325b04b5d5473896212ac3289314937714d42f288c2934b26944d38026932726544c98026810f51cc2474085810a000404349b9937226ec01341fb881a07ea94cc40d25314af637e92bc8f7b1e0c3de95c70ade4b2ab10c195082607f286ec5e521b95846135964295bb584456e454f8bd2153a9f5c59927d502fe2e280be9f7716247dd4d4d8b12353246dc59911b555fe0209620a983177ca6054f3856a55fa6aac4a329e50f4e1e98d54a8cf1664a3354f18bc653c20abc53902ad11c62228470a26717f4899561983165862b16c0b72c5956561039594a9470654a5148fd8bfa23f211ac21f0469530e2c385df29855b1e0c596c6ad27166cb4956158b4e58529b0c20b26c1573e2f6945c88bf167422f5523aa464bda23cc5090a0e11e4ae756c98422514ab63c20326f113d628a846f09e914062ed80bf817e140246dc73f06f21da2270c51f09c2236ca9d56c58402062c0db80fd011144ce29e84490b5a1d2c2c14421a266107c210911cad87496482184d924a55b0631686291ec61a8ab5fc59b0bd64d3ab5ec939134e267c4cd80cf2a195ab62c48595150d45d62ec87a8a2ab1f0c4c14f638a5e5ab246fcf6322ea237c8aa82751ef95aee22384490b5612ba95ad5bf25695ae634e8296ad6f0f6421f56b58d3e1c2aa94d52911695aceb5991e5059a4712b59c2b50582485294bc5ab088e112434f9296ad6317f429e84492d431d5cb5056af8f12176aa72c3ef29c929be286957714cb29bc288851b14c929be537851514c550162f08511096e5014a9d48db914e236ab56c447089202642d584aaad5714a48d456a9ad521f243e38a90ad53297cb53c7c314c154e6815904b057640628d4c44b089254e28bacf631f1e45d413191a8aaef111c2249576ad4b177cafd953aad4716b429e84490e9e5a860c78582ad3f062c9994295852a079a8e1c4472c6d3ffe7ff91c2ad3b0f54b4dc3f508715a66201940ead2f29642278a5aad2b29ec536844f151113061bf95d8820304042608504923b149448e56938bd6154276bc0cb019a31fa34cc251080e0daa348c6910d3124162c689048d7319b435c86369d9f169c4224d3987e20fbc69c4ecd9d9e3b5c77982c91d993b5e15b8ed69d9f3c3476782bd1dd15a461fa82e6ad1f5554b3a568d85ce0c52b45c04b2d13195c98a56878dee1bc431b4e1394c229743e18a5e9c23394c72787c31ca1383e7098e0f0f863842b42c309052d0efe116822b077d5a0e3618636ac830164b2048878442221ab3dc063013d587e11582b10c62009a76bc2b51dad3b2600880e89d870124b0f4ebfacf608da749c653009208fa2bbcebf1d920b3476143b39db615dc2bc857b0ad63a4c1d94e9dad063a8c75682c91d395a0eb418ecf059e3b5ab41c2cb05aa3c32b40c7791075347e3e38d1eacff07245b148a58b2a2292b3ec653051a010c11f5675851659d2b3dc7e710713a4e16c8f2a815f0ae40574e918cee096a744ce931d123b3c13c8e909d1309fc1398e889d273c2476982751d2559e625280a2acef0bec21b55318f86314a61ecab915761f0c55b4c39987230ec3e18c3c9dcb0dd49a24ee38ce6096a154c2a92a613ae607a8eb89d973b2c7848ecf04c23b8a765d6771d9609cc772567784ce097c76956758ce6018c12d56738d520a8ab38c5cd0b86567ab37c055010159b60a1871097cf1f0c5f3566b83721ee21cbc8592cb50e561ca8396acd3163c71d56678c921c5c393566597ce1f1c5f5566395922b4c3e38ad6acc3015cb2b565f81620a8ab2ec057049d596e02c9656acb3016412656578cd20932b2ac0590cca0932b29c6130c2e4c92b28c8d52a77161ca9d564f9a0233f42888cfaac9b0934b25c68311a323444214acf959e14445664f23806a) (q (ReplayFast.packedGroup 6 0x6dcb628139039607dac10c211275151fea3f90dcaf5f4f8496681bd2f5d13762f48f612d7e057c22684dd03b1607e23a84ae81cb008400980e4b03b196ca4f415982b20752c0dc5df0bc2178c62658198e720f42c0bc22b044e558ac0ac4030879586eb0d812aacbb4c3c3f0965d0c320cc2c09c58b0b22372ac08c73d0e7e363a05dcceb0f86339a02fc1b70366017c02080bab01f010cc06c6530481602e200820308796026200843cb00f150429d8178a8b31e84a2c57d78e360cea07ec18b01fa07dc0a581cb011157160e4818707d607b21b2c5ef2be60d943d155118c7a221c22c888b107d440ea889102aa53571415849238b1a179c49195292f395f1e35f82b08d331d3c34c56318ade15f4695869b123a14942588771262b011432d8733262942fe3a687490c6e23e4be350078df2536206cc2dd074e5fd419f801d2da902b626c80ad01b13f667ec90bf1f9a00ec80350bf806600dc85f5511aa2258c416482cb20ad58c6a88903705aa58c2a88c2d705b20b348165103a20654447fe82db2c61544616897d6a20745dc80682cf232543fe881909d0a8a43fa175c2eb2a21601620e973f2521600e3a28354b0035a1c38557ffa7c24b34bd657fd8be61784a774bbd8bde1e0c3d14baf977a2ebabfdc15902e55fe62af84ef11855fde28c97e109f616d646a85b483fb062c10281fcafeb003c00683a705ba0ac4317833eafe717bc3999368afe314c4a2457ef8e965382bf6c1652ab15fae0b28806afd307241f081e8abe30f740f44369831e1d3c1b455438d36504a2dac1eb03d215742da54b7a7c24b34a5b45d7863e550a27dc82b2be222c42ad84fa817f175c05f53dd88064f72a8dc5872a355eee2c397ba866f1d4c19b56eb8b225baa86ec58921b912562c48494a78f4f249e353658b324d92b19c5e72c6557de29d95f6a76717bc9d955db8a2e576aa3ac58928e924be2c6892ea86f1634a1b4e8d8a1e3a32944c74b25115bc612896f0abdf163c29080f52bdd5f9e34e80a6afcb167c3999384aecf354ca508d7c89f303d4bb384f88f1f1e3ca6b55ef88de57babf1c6930ee95f8628c97c0afbf1a6c3b857dd88de5f6e3a293e50b7222fabecc51901ea163c479846f11aa57bc9f08914afaf0b4c80146918d220a62568cad100ee342abeac65307995f4e12a8296afa30cd41b350899f92048484457cf8a8214fc19e5751aea21c9abe4c0752f915f360818146af9701ec48d57c986ea0692be3c6930ee15f069f092cd01ea510e0f581e90ac6510ab91c09d2f814c06b918b7684b3101c12c9300af8b0dfc5c257bf82fa06d234ac6952f7d5f0e0249736af8316acadf81b4af7f1a3431b55478a7a551abdec31d025513060c084c0af77177c2a3406d84a601b2bdcc31d063e336abdbc06f036952fe34f84a88b774f8496685bf0b7652fa12cc259062d5ed644588eca96f03d4a5b57b38236422aa5bd4b70ac613ea249c079092557be41592cd11622354af784f6af6314642f0860311aa4b349f097aea9971784a6545b58b6a180a1ffc75707fe1f02bd7c4b72f5b03d4a5f57aba7c22354a1255f190564b3445888d52be15ea60a0871288ef11dc47b57a788e65dbabd2c7832e395e8e36f8312af430f5c69441b9837207b2a64c56f29915e7e1e48d28af3b05942a5579b818e0532706ce0d07d63792bccc011004605cabcbc3f126895e561858296af270f24ba75791912a2362bc7d3550aae1674979578d8dbe5c72bc5cd010f863412bc4c02f0c8a08dabc3c44f14e92e361b9837f17190ede20783d7076d5e1616c91289087234c42157838aa2513c9aa56e5880e5b92b83c04d047523fe47288fe972b5c1c5ca54d58e4a5352bc0c18707ca07aa230c5ab02e21182bbfc22d04520db2bbec2d109bd05360a2814d01da143427b577b8db60f6a9d2c5ed27495de6422856f26795dde3978336884b09a4b30441f883e109488f5775a59a4b72bb9c42122795dc61e5974eaedf042437e88f6aedb11bc2878490aed7019c12d57698cae19549a75767916620bc0f2445388a6232abb2c3ff08795d8e04b814caec31adc1d6575f8a223692baec6c52a720b1c16991c4a53b060494e81e4a5d74bac1ce575b80be009a9d6d3ad03bd5d660668fe8aeaf03342278902aeab00bc11b57538b62077aba8c621120d5d3e2f480d503bd4b3e96781e8a9cb0724a72574d8196077ab89c44f2e26538aba5d5cb01c5118623089172b964f3c02957498c0e1be429385c50b8e140c2be87baa9c7143ca7144dd896e523c26e53ab82be4eaaba3c37f2ab14ae62ed92b909895d162978712aa0703d425b950303bd5d0e41188b2ae8305f40f3573f86e60dfc5b954458a225112b9dc46f2e595c4eb89973aae7b113cb9dc58b0bca151ab9cc40728655cb607a84b72e595cde16f8242ae6b195c23157338dfa149c28357318a4e501a3f7c8410fdd148e2d18522ae5f1bf4283572d83d6521cb92572b8d821312b94c51325515c9e93484d920a55c9628984f6aa1f147425b950e9ec3166c7b04d718a4e35c2b91c3791b0104b63fd812cae43166cae596faae2b1ffcb8a571f84a20a3a967d2cf0255181e37c85271ae6181c304571b8bee5c6ab8ec7570f755c6e25b80f50a264a040f2855f1186209a291c5230c11216e42d8330ae3312dc4dd56dd8f06) (ReplayFast.packedGroup 6 0x674c62848b222e4ce6329952ea20b00b4159910b21ea1b14c5e98bb0092559c88d86410e1a122c99c9116a0e3442c87a86c50566010cb3e91170c7262f4c5d95672236632c12e8287220a443c33287630d0223ac987965920e2633609894f6b1970acc021823aac9b099433280592c9963261a18340a2170b34160910ab18f1994c40c05931016316041808500aa044ca7b9070aeab62f4c5d55e38cca62028a4c04529f52a76b40975491a323443424a93953a033c06a8a92953b2a740658b3ca2771d8c5c14ff79fee032c0678c50a26f1d8c8874ff99ff244ec3b291489ff31d843af91369fe70accc5f98c13186631c7f18659318a0f3402880431fe60ae485091151eb204843ce911b0a8a578c57c4ff7964e035455c4ff3b182630cc6398bf1fe61e747fc4ff3b182630c7f198c7318a010c79780511fde0accc5f8659079a3f2c2a281e104ba632457c81271fe21c143848ff71fe6198c3af863ab1931c94af1c7a12bc53f8ec648fe3056a3f82c64c2cb057243d2c63d8c7059e0ae488858c79fd60adc7f158c585665ba4c5f58c3b18262fc8858fe50586447c3d08fe5057e43dc161911f0f3a0acc32c83cd21465ba489595e300a2448c2a28af90196033c62658c18566039ac5fc2b3317a039cc5d43ab87561c8419f58bdb17a0b4c163910ab17b446415c9128b1773f947fa82bb1fc55d4e07a81bd01960c7409587fb0ffa5ffc4249752a8870824b104fb5a5ca1552691c8ad104e510a68fcd1f1a4523a62d48fb480e701cc47455e380a2578ac5cc3d92b3d528ea5185d9047958860829620a8f3087410d818b28f14d161f2837126895e6e2f3816507c20f1c403488f80ee145c094482d87c20dcc41694ba8c3f11bc25b979b255107b60c3874507e207b20abc4430c8e1164444888f121a1c9c30f871702ae1f42c5bc0b326ad62d63e387c51ba162ce3e18daa8faf10343eb58b182ca154ac57c5ef28021cccb1b87a3009e53eac56c7330b3e4ff2c55c0d528094afe10992beb153179cbce563382ca1634b1958a7819a5ebc3fd951ea6f3082c9bc85713139629601f80a13147005407141db8bce05940ed46a18d42620ac50c5a927f918462d2820b0c21627e1eb87a6b13b082c9c8589b8416514ac4cc5e9019a5ca2c4bc40d28f155a62fa85e70a6a070c42f877f2ad162562f785da82e3169c2f686090e6658dca00817128721dc2c29c20f25ed53b61079852a28f11f4227851d1fe253b48a354c98ee24ffc33e94c8a8130c6ca0458938b5a5b12c48c2051d9d540e0de80cd0a26540ac47d7af103162361078eceb1170b4c7d55889812e06d2c43c10503f56216328876eb10716a4258405f8316017a1cfc65d073d60be33486ad305d239e98792ed25a6185c4735881849a2344340529d837a03d494e587f8db60322c3ec411267d61ee28d953aa9930634a64815f00de3eeac3cc37b02ca01eca3f5877a73650d2075d2df0d6e03ac1585875822a068205ac0b501c50f061f283e11bbd08b6116822b078161ce648844f192d61c629f833eb0df1cfc0c383eb0b2a03d40e481edabb607b2c36cfe5022a3d6ac35c8930fd201fab50c5fd2d41619ec3390f6b0d30b1c8ab5867a2160afc7f240658932019423d57558c925d5227ec22904560c4a0fac1f509f961962f68608a8a311bc2f985970a6a05942f3943703421c944078815117e227439d94512789618e29a885f104623029d4c5ed27516186214913c8f17538c2c785e10f1553cec30958129e6471ac30d16f23260aec8ae585f81961f2abdac51d089e51d2a7ac6ef29e95dd62ae9775103133de2f188348c7700b431d848b0a8a116cbda868499e733d467b87c919e556d610595b4b0bb11bc2cc947d11821d943d2939683f317b40fc54c78e9e0d9a1fcc3f9281d3cfe1ea954090e7243c1dc804102f1212e293870e908f100c21b47db8ade50d212bc36b06ce4b9c7df8257001e028c0da41fd839e07f23c5d4c70c0507e60fc95ce83fb1034953405f840a169c02f81fc83f31e0c3a59709266e1e8a0d1cf3f0f16535a02fc05f03f105460c18379034503263c483d70f5100ce1f084b70bd206f42fb887b0b82230c40c882f10e622b40ef934b2fd24b741ce94e3006603240a880f9108e1f6c425585b90925d3a48bc9172f0561662f589172df55dce3268770a7870654210c1f9278607fa20fd7730842107c898585786462144420965aaf3f0fd41585683878e5e7a997d32f11cd4ca6b76855726aa1674a4f4b1d8a7a14fc2e785d12d052b463239328953f2a7c568807b00ea2c7254fca9f174511a63288468acbf1aa4b2f585589a2122422c58538b4e1842994c5450e1a4ca43955851a22644f41c683992221444e1c683932225613e035825b00d2160ac26cdd51b5a1f246e94397872e08dac25c015001a028ac24c2e12cf9611e60898458f86303a05dc0bb19d1610e88f825f221161065a987c316a160fe00a800d013d60f690e918d04be46d2874d83d007200f4874583da17a00ec8c6583b82a605a2c1cc717066160de3248039046d60d607d87f7109560ce31f8236acbb0d1cb2e583184c208dac17c24d000a0a8ac16d5eb2c7212aac15c5d903fd50ee1f48806a4970dc4925452d8a5a50eac14c20f27514e5e2cb9396b04f178428f9424b04b057ca8d58238316))))) (q (q (q (ReplayFast.packedGroup 6 0x27ac4f6935f07e616b40448d4f11f11ad60c58c88811334cc500808927b634a2044c3f3011206260c59594811302242e287870d6a1ea41f9820d07861b0435d85cb0b9e18ac9af8bed0b5a34cc21e870f0e160f740c4876b0d3a057c6ae984f062604e40db817d18ea0abe0de94f10fda079a044c78726be34cc1f993f90f8e34a410693fd0f3a1e7c1ea843d29160624ab7878726be0fcc7dd86f119b61b0c157830105f6056476583210bb605142a080888313083431585ad29b64ccc0c6890f29d206c42bd8189309e024404486f11ed1522e2ff98930a8256a29fec3f31a661f1c6a98d28a7f3280469b53158b5a3c4c2be877109524c54258535f9402549c69951238ec25cf27ddd4e10d3a42fc36986f10e153da608182af062535761fd843c8b6b03d4af797e10b69353e3a6868b0eed34963a6874916c31c4ca9287108d4b3e1c7ba825f1ed10fce69983f31a5228049ed43f3883a0fcc0bd8a0113de34ca32fc5ef0a7658dc39994010ee21a942238651009e5e642bc874d0e925fec31b87ff0cbd27be4f589ed1a72549a1f9cd3316be164c21f83d507860fcc4f78b6106ea349c4f589ed17da336c69c81c30d3a448cab88d3096c30f5421e83dd080231d469389eb13da2fb49af8d39224527be500952687e7349469983f318ea10741fe8b6113dd350e19f836696c328045b04b6d840e10f25b0d7e52a4d27c6020948a93df05ec21e43f39a6628044f78d3713e21f0c69a841d2fca05ec5b583f31a9e0724a508827109255541e18bf90bc6448c0ee49f1883a150c0bd83f3140227c45b69555083a150c0bd85df0786553c0bb8d45037a0774853890510321d84966976693e310742a1817b07e64c6caaa83c302ee2d7c6a28b612a361c944f84b61916a22f4966882329e22ffca508bf093e3429c3b8867d0d261a7466d9311213a34b469582790a363eea1f9c3d507e610e24f7ca011a8627bc4f88d391a8259645b04d398bde167c399938296c32d846a38d39083a150c2ef817b17de5fac1e1843e9aa7083421f4a01b1021bec5004d4582ca2fb2501c1870a220a52500cd330f925364501934114024e2c3c187bf07ba5c746a28d5d27de50bc6a98c870392061c14a8f598a1a1c3a6aecd5d2d3234cc69487c91a693576699874b29b21b7c9fc86a527fe4ff45b585a91ab64dec6b28d5d1eb235b29fcc73327f163161b898c3830662fe42f98bda68e4f02c5dc8b3105e5fa2c40d6991a5161ae37686c29aa31d2c6a8583582e61542bf9c01b004a065cb6957ed841a10f2be4c1e511aa15743015765841a5d9241ec433107a1b72bdac8490a9d54f62278e8c9eb317847ac4d5d9aba54f428d8d6288cb013c23257aba9624e642f5817aacdf06f42c697ecacbb448c5f65659883a5fcc0bd969cac97060cbe455dfac6e1ccc2f78f7328d5445e010802503aa551a6a1d1171a8556b6692818718e92db6aa98b6caa331c949a1545180f25042a18c51f2a3150462f297b4a5a7078498b83d0a56b082c63a513782fa5652895c5e72fd5449e2f49502a2470594698511da2464472892c07728a1448e5af8d2517da060c3c48ae31a5a34ac49798af1a61447669483db1a4a2fb469383e72b9e0f1c2988d2d01ce2b64066904ea22f35143e18d46a22b06f4aac510ba8a65044a0351078b2a576a46ec43311ba54ea87ac5ef0f06577a839c52b280d171e30386f90b8e535a838c511255935766ae8515286135766ae85111aad3d6e2f086029eb35eaca714ad18b4a4d4a207c9ed13d634dc207933707b64d0a32fc6b30f450f3602a848b010256b43434083a2160f34041865e92131f1c5c248ef809623ba468c651293d0a9605884ed306a0a9231dc66504de6202041c63b079a0aec3f49122805b067401680828c770f3415d910b0c7643da449c0550062190c2449855023a61aa31dc63b079a0aec89383cd058e1b14c5d82b326711a162d0934e8cbf0aec87b463b8c76121c24583cd058e0aec3628fe51eb6449409f98be8c7724241e682c70576442c31d90f7263e3f9231dc3cd221618ec014803104ba190c16382bb056643dc7ad9567050e2b448959107223a1d8c33288d125a518ee1e682c70576442c159863b0c32199487b8fe5220e01241439567223a3d6c449912a8c77097432183cd058e0aec88582b31eb243dc7f28ad100923d6cab3911d22561d8c31d86850cbe428a7acc25d1eb20f34969907111e21f9c12e83cd0576442c87b910731860a1c089966f1eb541c612e86430d053d66321964a95a30acc87b8fe520e6010cc664909879a0aec162911e807700ec56848938ec6190c142872712121a1a1e6d10f20e20f3488590f50566224c11d9311009a010c32990a11eb24ad488b8285220b06745aa4893a21643d483891150c860f3423e825d0d8a0accc5e98bb0092559c88d952f0ca6445c3b1868711da222c38690a111263d6404d98be8e1b00ec3865071a21643d43f4c2b3270d054e0a9965c8cbf23b44458892879b442c87a86c5056662f4c5d804904760acc88590f50d8a62f4c5d80492ace446c32090711eb209743f483cd0ca6197c88b91150916224c43b88f1226e1a1a449c0310916116c2a18179003a0c823f4d10b21ea41c47ac90a10fd24bcc88a47e9805a0974159910b21ea1b14c5e98bb0092441444987e9221e) (ReplayFast.packedGroup 6 0x25046bb89fb13f21f1439e8d2902f617b4a06860f01ce359457c850d019a01dc9b28e991fd2629c797985d1a82320c235819b00823f2a4a0c44f128201dc4d8817b01124e9457049b187e612544b4c7c51b8125061f98495128214344b4817b12d71f1469b4969a89602224a0c3f3081f05942f38595081e4f143b2875f033e3e64bce440f9132227c34487a527d10fce1f9840f1a6924fe10497f0881f02242d2935127a2627449f840f12821b0639986c10ee1250669480892b9e149c28684651282336c14f837b17ea2fcc5fc89fd1a8a51fa4a0c0890b4a1194a4b869d0e4a1ddc3a78d3b1a7e34f49f38d410b2e35e249fc0892b9e149c28685ed0b4a11945b38bf716ca25ac4b48b69166a033469c938316d61c9422785892a15103e04485a5313a34a49a8846506e2060c2078ae1128224fc5548adf125e34e457c440f81121694c4e8d2906e20d0c9a880e725ee4f4420789b10e6605dc88e81f32cba3f4c836811721a126c60448465292e336c05397b900ea3e1a45dc1950e9e50b21f9c3f315d1183669480890c1a60840bd43f387e602242d2846518fa31fc4d989b12b9e17b49c18d390a1a14c4293872519062af464085e5089e162425b846f0a8e542c45a88bb27c22274b9281152ed90fce1f98d2c9ab3162407a81ec990f01dc07a949528e219f43bb873b2bb622542dc951c87e70fcc56c8bef01112fde54b8bef8a62573a32dcbef01110fce1f981990226022497b865f0cb52fbe9cc85271ab1157e2f481bd0bea12dc28992812a3a13e42af88270f5e230a1f9c08908ca0fca4fbc1bd13eb623c747465b842a10740bd44658b4a4e64295869b263217ac3b8857d0cb50fce04483f316ca2fcc2f484650a1a149c6ac80f52f5e540c3fd93d72c2a10bc6944465ab9e02221f9c113081e022428e83f301ce2fdc0de80cd08ca34a41f48bef13ee27d410a49f78a4e517482485c508625cbc07692ce93eb27dc4fa8fbb053d1196044841d190e0844b64944908ca3fbc293844f1ad9321e0448b690a4e501c0bd944897ef02245fb8bfd8a4e573a5f7d2f701110fce28e950f116620bc4018bef07e634a25f7c0f5081e02242d283e92f02175c0f48cdb037a2fbc5b7c74f29bd2ba624a80891afa321c6b18d7528a617aca03850d273214c42938d5f15d235bc6b4950f01ea22cc4178ecf16de08445fe8d29037a0fa40f44ecf80ee629c5fe4ecb8b2e4e026b1c4951afa02246b18ae91d960fa42f68ae31abe2ff42f38d2b16de169c3048d690a1a149c066844f1ade5ca4be088a09d972ff46948d6315d202240de8ecb2c2a2dba765c089033216340b297ab1abe5d5c6b44d638a8612546be80890a6253b45fe8b6f1a5634a40bd843d087e0f741e1912a9a57179c0b283e9287610b4b374c79917e22d4b9e4c7581ea145c237818129364e5a5f8d29b272d1196232946303612b760668fc0892b1254c40482da79e559a303c089280e05ec3074495811217b43d6840f18ea1254571860717e62fdc4168aa915ba4f445e380f517ea543c459882f2f025fa45f793e317e12b762f6860717ee2b8c5f98aa9166a01dca178b351552107410a8bc72ef203d41ee929e905b02242f6841d26a2358a24ad42f01121eb42078c7518f24c547658d2b105a12543d6840f18ea31e46958ecb262a0224571841d053e2af464180e718fe3b5c227970b206120b6571841d0f0617b41e1842d0f525c14073882d042a500c307856f2e1120b63c185ed07861ea42d38ecf0c121c24909902b241e122c0eb8f87035a434224ad31518ea31e46958ecb083a4d7c07393ef286a1d5c24a902b15ba20b49f34495811217b42d386090a1a0dcc3b28d411a7a4f9c24a535f81124c9e2f687daa62b02242f6841d053e17e4a0393ef0f06445c1ed87a921ea1c247b4c229044e0a42695c08915c634aa765c089083a17b46b14c79811217b420e8c791ac760a43edc7db280531e663c80890bda24fc4a0841d27de358a63cc41d0f0602242f685f927de1bec63c911701da13f46b1c3db2db931e604494a9085e10a42f68ae30c0e50d49f7856f0e7618242868c791ac6320469f8d318bd203340de87cb252531e66988c7d18f231fc23781c3096e153cba197249a6306f4be081e91032153c6ab8d3d0b2a061caed4c75811217b45fe86071ade50bc6438c750c1214342988d6915d217a4bd780f52a061fec21793d698eb02242b7859b0b4e4cf46ba8b6f07ba2806b37842d2255103e69b808907e6103c99f465b8952620c32d954885d74c9c17540878b12113c287846f010d27be1b8935893db06f448249eb80225e64b7d490f804a004c0b996fa8d83501c7b096bf009e50e21f9c089083a4bdcb0a865f02f502265008d3726be02249e583f30d8234cc3e38d29041a4e9c50089ef1a6234ac696851b29911b0656c808917da0fcc9af85ad1a6628043608d3713de34c44f589ed121e54ec9de8d2711ae0f0c0e188490a9e34b2360d35f01121dc434d83f327fe34cc28c85212c623562044ca011a6e34cc3e38d2901124d7c399872507e634c463a818b04064ccc0af86c1298131d64878d271a661f1c6948c7507de31d45f681c31a662b643608d2d052a0334ad696a507865552487cd330f8e3cfc69446c18a1a4d7c69983f30d765534570851b15bd1aee34d93148113)) (q (ReplayFast.packedGroup 6 0x275220ac41507c207243e38a6f1ae22b946a64d71852a05f48998a2a882b105c6af896703920f842238a6f2c6e1f1c4be8983052a4cfc0c3841512e1357e3e389e1815228aa44ec18b2265105e50e8d5f113a17fc4f0817d0aba060c20b8d71147231d469a85a9150629a42f397870a9135c66af8a1d113a27840c1841702fa1f1c6b8885f1092235c537953a9ae317fc6a6874b2da6167c9e68a3693c327848e18a1e9adf2124bb849e1943a357c44e858d1ade0d0c63a85a9082e0f1c0e1890510be05942f398bf0e4a2074424854906f64dbc46b877103421a744f289e1091254ea20bc9a90f8e105c4d74d6f93220f1c0e18905317e1c941b8837b292e277244ec19902e6169463a893f1ac6205444e8d6d94ce6314518489d9ada060c1b8889c9adb28dc4a589fb146522760e183c700260094010801b317e2be4538854f268e4e5a40ac013004a008400d8993134a24e44cf899b03060dc42c6939700ee113c40a889d2ed9358e29595769abf357c1c58d631ada17e42f691170f063534bcd89ae9adb35b46a2979b135135b699d92cd11aa35b46a08a6f255935b60e483e1030231f26b4c4472c6e31f457c4d658a223d6a6b1ca1d1abe111c4ea87832c6e17f44e3838b130e445c42f85ed1092272c4e188d720e1357e0cc841d0f8e34ac56889ca9a57066420e8ad10f8e26a46958d449ab717cc2238a632c6e12dc4dd8a669aaf14bcabb4d4d888e58dc5444d45888e58dc5414d41888e004c0128021003658dc4d2441780260094010801b1326105c99f4d3f80f63e8269ec07713f934ee1b898be82e7111c009802502e65a4a697c7891a5d34d62cf874f2da534be2ff81cf2a8d32261ea8789088e004c31980250c521e9c0b996930e71320e3c191169903470c00989f498ff0a34c074c7d94de0a524d8c207136131d63a78bff8bfe0654b694bf98bde1542412c58f10491f2e0de85e3087a10fc1ee83c30f962d8a5fbc6a70c8a1b24971964497eb2fd416582bf23912fd681782b520392fce80090190582412a5e3d61b0c052dc61e4974c8dd717248ba46e98dd2185c3754b6b99b239d48938e7e96d3515c3d44b67a79e60325b2c5ef26fa4d3c223863696933ee411b4aeba4261d849204ae9801a003c0ea4ae181aa032c5944adf8282039a56cd1e50732492255ec8ab2c2d0b7616e83a72da92aa6180843682af0494195407180e2055a54bd02b20020ad480c49fd88de113c25b976d282a13da4fdc1c30b2e113c0668165120527e68e189f88fbb149435d461f8d3a1c2a2b3c50f08de14d42f2844f0fba22fc2b388a3112e22c430f49f98b3e577a4fac02502f1174e7b5826922a1073610385ff020a621cacd959513ea174c0e685710b02613c315867705620c524fac207020a621cacd830f062e07349ef49b187ee0f5421c496b8d3a1c4a35ad8a93162191cba8465b8e9e1252303c00d25f113060c58201253112562d294de8923144cc5343f39142137a0fbc18b020a07da0cdc8592c89022604483f3033626c43e28d292c2a5eac5f9819b01120fcc4d887c51a525854bd5849128a6356c5b285ed281a2b7c6ab8165019a039c0bb8fca892302241f989b10f8a34a4b0a819b2f562d942f6940d15be181c6ab865b0d6a2fcc0c0855e83370fcc24a896b011217b424881990c0e066c6978527011112460cd83f3092a02242f684c116e212443e2860689830fcc24a80890b4e60843048d290f8a35c2248c0890a4e2da2235c0770b2a0604a4a876518e9066e23783f30b2a066c23584c10a2e01dc248889711324b349f088a3291a27d469486b530122f1cc4c8c7e93eb0fcc24a896a8d6b4ad404444c1892a27d45758bff08d6066c1f98595011214c4a038d770bce0594c5888bd0f4a1ad426093511911187ebb6806f0c3d27d61f987c50d6b11ac0cc80890bda181c2988ad888d70fcc24a808908d61ad45b88a970f8a34a44a0c5ed28191ad61f9808913f212540448aeb0c1b17b4c14446b88d6066c1f98595092a0224306815f1282169c4fd8bff0bd20334c4c8e8d114201bc9f081b52a1e1ad24a0c11308d6039c25b819b08de0fcc2ca849501122dc459a87c50bd20334c4c8d291d1a228403793e12a1e5c9495a811b30d918361f98495011218344a0945313ea2dc45a487c5041634a24fac08928a60fcc24a96c9040a34a43e28c889283145c235819b08de0fcc2ca849513ea27ec5ff89411aed27ee1f9808913f31f14b0a8d288aa7154ca2a989893eb145c235819b08de0fcc2ca8b6b166a25066a680cd0ebe542a306c19b0c1a2504235c46b16cd2506a8788ad11461a24c4c90dd17f1183628b84950c1a2ffc5b881bd13ea11aa306c08928a6501c2f5851703360fcc3e2860d1a52543cc1088ad290a2cd20cdc3f3011211340cd94530bd6501cb49850d02be25044d887c51a52084cc1092b513f22cd44fb8a9693f302240cd945307e626c43e28d29256a084c226969302be501c28685952b122b624d8c4951a6d2506044844d03365a4c0af940728a612546b5860d88d6143423783f30b2a02243e28d290416084c5b38c7f293a2b820cdc60d03362fe42278bf48c1b0fcc24a80890b4e11ac2278d770f8a17b4306446b81120fcc24a846b042225a4694446ba75202220cdc19b16d6113c5b3419b88de17cc1f984950112) (q (ReplayFast.packedGroup 6 0x2874009801b06161c1c98d80a5028e031c0ef89a91312266c03d88248767081cc04434f92de04b61a7812d04063204b4f4327ac6e05e2096c12d09ce115403883270766356c00d8021022228744db81870b6a35a44ab45b5936e061c22a8d5b0b6a26a428c82951a8116d66b88455136e03d40c38d5b0b6a288c28c97d92fee0a5436f8d790d361d0636d870a8b6b004c01080e10112032c1e48fc689cf5a641a743b3804200941c581d5064e0d3c27385b507ba0eca2dad40f0b69170621a940e8b6b139c0108025071607541a7812d064e11541d9455997ea45c48af82b920090ece2238013089614f401280210c5258dc3ce879f07b21e5c97c817901c2176c2bd9333086a0ecc04444e780360c9c0108111069e0e2c012812d068616b422380130c621dc49e5963707b20ac40bc9333036a10d4b3a830e88ab0fac1f689d4869f07b450a412d864e16b403881ed143a008400d812d12a228bcb518c75137e044410d8eb8825b0c9c038812d069e0fec51c894b143a14641ee8013004a008400d9297146216d42ac434f825a0c9c038838b143a004c01280210036115451c894b0a325fbc94b980b147e28c44dc83ef0b6904b6193838b0c660094273980b069e18b400d89dd04b6252c0388a39143a004c0128021003604444dc812d07de4a2451f412d81ea146484690812fc209b4133812c89cf0c9c0388a1d00260094010801b07ba0fec51c894b0a32139c2c0818b263226e42da8a3089cf0c9c1fd894b00e228e41ee8a1d00260094010801b226628fc3bf8a3309ce156620089b889cf178425b85190be6072407a8d232f62156446144558c6600941a7432780e207b450e85c11ae2201419397ed07ba083400980250042006c7b18d5d1462264c2c7851508aa05f40c589b909775374a894455841a111c00993332c6e27d21a7c18f0e9e350a193ca1d03da01c42e0820d087a28740f680710b820c9c2018a2a864f0c9c1a78f631af10d3e50e81ed00e217046b8880513220c9c50e858f0a2a10041a494dd2a290d262238d5e864f0c9c0e18990864f20141ee8071143a07b42e08d71064e1dfc1a4806f0a86004c01281790b0e14d41068a1d266606340be8f1318fa19f42738d748693150c1068013004a0d22193c54300e228740f685c1041a004c0128327069305e40d84327943a07b403885c1100a35c404c8327251229b2193c5430692083433e83dd00260094193817d02f24cca1a4c20d00260094789817903190c9e28a83430c5a006c04b825b00de161c29a820d02260e2c2208013104a51f444b88990e761a249ff8725087e546ca3a83c32dce057c22a93332d3e15ec193877b0f3e445a193c86b0e8e1d042f9887b044a0e741cd84bb0c420d241a7884d2346453c15a8326900b01c451144e78e8a11bc2f9947d100a225449288c709ce1ee276bd17d23fe0ad48eb4d719ae226a42f38d449af3111cb1b8a669aeb08340d8969f013227026b8c5e30bbe35026adc1c90386261a2e0c5c114ba111cb1b8a5b0a6a26640e18add27c22964bfe8d7129c52b7652e85152ca2296a2e0cf6314a901c60f68a1d00e22b742e0985312a117062e08d75137d17062fc96a3145e0e2c2f9844703c6072407a95c5105e58dc2f68999222e296c3bd85350bce170425b8a5895bb585403844f981ea2b72038c5a503da01c450a817309f262744e344f9943a01c40f68a1509f2356c25b801302e600940ba85f9071617cc01085350bca4bdc1058213130e038c49d81c302ca144c0668e8f1fb62064302887b0ef6445a6adc5a5313a259a27cc07103da28542d2989d138501c60f68a1d00e2573c2868d5b12ea13e4298895089f3111cb1b8a5b0bca060425b81c9082e13e46b8c77b0efe1b7ca6b8a609ab74bdc2f684472c6e07240f185f90716084c88b877b0f0612f45388d4115f217a420b4a71896e07242f985e51376105c41394a112c512f625b81c90be625f449a89831376209ca72441783025c6a038c1ed25ee01c420aca5904262552038d5cf0a1a17b422396370392078c2fc875b071628742f98013004a008400d897914e2060429a858d2a3a445c4cf882710521dec2f3930702ca1a249b788c3316256240d084bd006201c20f6c41712de07b420a85f91af235c450e844700260094010801b2d4658dcc298993146e252c1e385e72a0628ca0f6ca1d082e35e46b884151dae17e40e4838b088e004c01280210036356cb1b85ed222e1e0c73f80f51ac629c453d8a630b1207b26adc5f903920e2c9498d5b0ef63b3e2f691169ab7614c6b184b7039217cc413882b1376356c4588d412a1e0f1c2f48ecf15f13b5e1a185a50bf207242f984472fe658dc3a5897d130652ec3bf88272e3225e2767c4472d2617ac0af9829106a24e220acd791ae2105420b8a1d12fe3b3c76b8ae5151d3b5e6a2877f096e07242f985e51376209c94994e51472255c3a794131ec64ffc33e8a690e4a021a767c41514e935e620a8417143a35e46ba8a229cff614c4aa4d7d822617cc25b85e90a9e033407188191d3221ea6bcc97f127e358c0b98965126a25e44bb897d078e070c2a7844f1aef207c45398989aeb081497b4d71882a105c50e89cb12ce111c6b198531386270449d89870bd203341e381c303be207c4539899089e357eb1b89c6882b357c20a87c715ca) (ReplayFast.packedGroup 6 0x1d1c10984ab02e63b3c3bd8783097a21fc53889a715f2299c03b849090ff267c53d892314e51d1e3a38013004a514c0ba94b103c62874223802100364e9408880a115b624e449a895512a62be4227816521591d1e0098021274a038a25ec4bd12f116d648c88da8b4747d48e982c922d1067e8f791cd0592458a039c89900e6067c3e489250e8e168c57181c3078e28e44bf837307be4a5c7b189e512ae0c7c219887f1092153c53a45a38b46066448785b515c62a0a487c37f317e060c5718a388b4716ac2d1859d0f92249451c8b8d12fe630c5414747921e1f244928ae312661d5c2fe897f0e8e1674541979b279a272a3a3c59906fe070c22396d317fe05f44e598bf07c25d1c541815f17f112ae22380130892006c2d187470a5612aa499cae312631f14547492595c626a2487c53d089216acb5087c50f922b8c54744418402062c220489980e218c4319862d0c524a5242bc59d0b6b111c00980250bde60d2277d7871505110620c9498869f062c3ac4073833e01c450e834f10ae01cc2da89ad088217e41c585ed0f0613bc88b823d12ca243c40a45b5871616d42fc88988b6b26b4220c7c5135d01ce03989250a6253b4a0396ad12d216d422087c5130511063e28441151124962fc838b11334d4444c44418bd211022dac5e92d5a26045438441889e1522039c0730bf20e2c2da4073926201cc4c489250bd2070c1e384470a9e540c40f88a70f8a62644ea96952d26166c0af80ef2656260a077c37f00ee3522039c0130042038c0e183c708de17cc2238441003624cc53b895f152212dc28785e9019a153ca81877f103227446be93e110f64b0410284f70a6e14e475b8eb50dc61b84050898101de190c0398e8693271b6c04449898f8a29ea498c6c503860f1c36d8089126225a64b48a76926312dc28785e92e9e0354a4849258f8a258a42bc34f033e01c450e8a6b10ae1f1453648579336215c4a983c714c617a4a8189c127a225dc4cd93cd121e35b242bc53129da501c4bb8a672f364d444e044558a7a11242d096a0869f067c038834f033e01c450e8455033e1f2451144559516274453596a90b1e072453b8d6511aa4b34a54929314790d3e1a78a8b08a750bcb54434f8f921f14a178a8e833f01c450e8447002618b4314801b14be114c4ef845512a2215c4928a5501461a8c33f807927aa3edc44f889b0f4a23640cf8a5d069e23ca0cfc4472d2e514cb49820502be25d41c0819e924b215ca1789248957027c255492580e25aa45718a5c90af26fc0e4845512a201c452f8a1d10ae29742c897b114b1215e22989df08aa254450e899914b2124403c8ae314a9115622989df00e2297c009862d0c52006c22a8a5d0c1a25d41c08ae314aa1a8c052867f1a7d115603896a900e2114c50e8a5f285e26fc22a8a5508de16443c18a591aca235496693e1297652f4bc68a2e88ab50bc4ef8a5f2b8e14bc4ba885707022964288913488a701c452f8a1d088e114c4a8892512ea183452e85912b0e295428a96a914b21784a7f8a590f06111cac38a5508de4b349f094bd0dbe5c7422a492588a6254403889311249182e29882090c1524c6a1793511c252496229895100e228744df84472b0e295452f8925145e24c452e94a92d5124c629894071332296c49194a914c124964df8181039211bc2cc81990be6111c39f837907d652ecaac89251052057c42b889514ba14d4b498a5a924b0de439f818108de16642f994bb10523b1444a48998bda320a44bd6932ade5afa42bc601043113be2fe85ed0f064f4488b445380e228742778a611c2626640e1877f0e8e29542378999022624c42f984470882004c0108a5901c612dc28980cd0bd2215cb49815f1d1e20649f092c110f613dc37186e10a6e14e475a845181de03cc228845290af29642f484b70be6296cb4b8535104b541cc4c4805888e501cb4b90628e8f111c224880489df0e2c277874714b920162d1852b297d1d1e2fe85b58f0617b4a17911689df01c452f8a1d0a3216441a7860311aa4b34a548455945e52eca1789be869f178c4cc41ed8386178c95680cb079257ea096d13d222644ba038c071144604b44b78a1d03da01c46b88519088e58dc50f942511ae21244c881c302ca3a3c50d41ed869e28acb4c81ed12a204b40f6897500e2297450e899908aa355c52a4455888e1454b1b8454869f04b403881ed088e0d3c52e897512a226645378d572c6e115452a44e791aa359222aca5b02ca5a5ca61434f89de139c22a834f00e228746b88013004a008400d85b50e8e10041fd89b88e8f2db44db45b5929624ec49c83fb032a4c6c2ff81c3086e34d44a983c315f214540b288572a7513be1a784e708aa252427783b3130d13be0388a1d0efe164c3a283ed1ae2060c2f981c314de509446a88d712421ee4bfc88bf0a6a0d2410384011d8d139e22a807112ae0ecc4e54455869e01c450e84550b6a139c6b8874503020fbc0e4877f0be6351429a858d2942209c414882f1186225449384ef0f71139e1f781c900e2139a2dac3ef039201c451c84e78b262d8c9668d7111aa139a22ac4551ab9139e537860288ab0d3c1fd81e300e204b410b94a11052226c413886d10921d3c1f781c90efe10dc1e1839d07360a6c196836706c615c49e5877708aa0c5409d879d0e1d115633e82511ae2)))) (q (q (ReplayFast.packedGroup 6 0x355c52244e78a221e2c36f94d8877b287451381fb06920dec03883bd0be6111c3e38a431aae081cb1b8a451492163c19e87b3226e159a1deca2703f60d241bd83bd0f8e073c2238013004a1304206959b12ea2664b1b92a714b605d46948d4b02ca03543db8fd6877b1f1c50e89b10c02111cb1b8d5714aa538c9f08adc86f701c4523837b30fa29ea1bdc071148e073c3e3959b14b10d264db8a1d00e2289c0fd8d5714ca0d242f983bd09ce1e3c1bd869914aa29645308a2f08de163c0c383f10e8a359446a92cd117e16e4a134699944e07ec6ab8a650f8e29ec5368a3f0bc2163c30188d5259a1b744d7437b8f1e355c34c8593030220941bd87c714f629b46b2846f11aa4b349f08915124b03b4b9c437b83021f1c53d8a6d13d2178403d837b0cf520960c085930332004c314801b14aa296423785e11aca235446c92cd27c2226c48a80ed2e725b944ef80a5047e01ec9e2867b050209ec7b346999aae004c314882514aa29644ba858f2d46063c6b2869911b2277c44d82411d123b74037867d278920963c787c71455139e5218ae510490ef679f8a0c8693286c36f8d5714ca28743c58a16867b163ca7193e109cd07ee51381fb0036008408889490c0201c450e844708920cf429985a90d3612bc03783bd01ea26f41a489c30a32004c01080e3130e0334a9d940511c21b1440196170e8226cc18e8f3f137d1d061eb95b2877b14641de89c3069217842c389870c0603341fbc8e1100604a21dec4472c6e14641fb953b077a2354470899f296e200c36f812901961d044f943f79a82124453943bd89221464a9d88d511c252dc40186df2a3e033c3a0898a867b111cb1b85192aee0cf407a909b20ee0ef45238a49089e29121dec6011e7e086a19ec447002600844e183491382113c07194d3130d07ee513887f03f61e240e783f707aa0ef41dd8633004a4eec19e41fb944e21fc50e89490a3218042238449124a29642f0963714b626642c380cd0c06235c47088a310066264b4b8a550b521a6c257806f025203b4206947903f52496513887f088e58dc4a48925143a146422487c71a9a29ec4d7953b11ae2384451880331325a542d4869b095e01bcb0b831d03fa281a464c63d11912496c3e887e923316a4257490f82be5eda44cc69d1ef521fe0388a0c904b1f1c52947478b0253822dbc3dd2a2513ee0b2924a89f314c4a0344f58c0a34ba26bc0e30e8d103e0e795b4880b16dc45f40738bc606f428c80f509f652dcbe4407180e201cc51343958bc64ed21adc761214d0626009802101c6255c4d48a1d0036085c08884f9139501ce207818900e60e2c50e859106b6101426b85fd271a503c9d1878307ba445c2f783952cfe20a4966936f11aa359451994a514e50e569c6859113860e549b88d6489af1f0c5154405ad3245521cac013004a008400d938d2746271ca5289b886b701cc3e19699135d0626039835b081e0624255820d30290626207835b00e6287420281890bc616447b183950f8627545368a3f29761454a6e418986b6062403944bd8f8629b2202d765097a1014bf644bd9ec628244db85e30b2252ec9668a1711aa1454301440f881e288a1cac3fb2fd90d6e207839506b629d21cac35b143a0e5425e84d707ba503c22a44d78a3216444cf85e30c062354be089c289571f0c4d744558f8629ea1cac35b12a90e463e1896286b7103c50e8021003611542d5929706b6078c0e48111072216443e197b11aca258c46a96b1121d0e460e480130042038c25b89a912ae2794066851301ea5ffc3fd92d11f890d6e1ad84bd12750d6e207835b097a272a1adc4d708aa16ac009802101c6287425b807300e217cc319853d004a112400d85910bc2359446a88d710920d6c4c385ff07220d3c0dd89bb095626921a7c34f080a58621c8c77f271a26ba1adc38b038603342a78e9b1d320e5443d8fe707220d041ad8fec89af287425b840f00e617cc1018d5b130e272c2c88d6511ae12ac42489c70a9e26ec1e1877f108e275222ac40f00e62874010801b0a6611541018d5b0222135c4c3893b1382272c06688a50956271a26bc0130042038c25b844709ea144c07a97ff1f92426c46a84d7019a266c47989a889eb12dc4ab89530b221f0c6b2896311aa4b349f094bb09ea252c36f83fe88ab103c2998a1d088e008400d8455104a078c088889912ae254c288937e904b11542a1840f0a6601cc412887f130e2704066914690ff602403948259276255c3e1938d12c511562078533143a209443f8a1d0042006c0f18111113224e44ab85e30b2214443e1860312c6235422a890fa59a52ec4a548998a2653f243fca1d081e14cc2558825802600840718a83134e2be4288941e8957103c50e84470b4217bc2a8815f097a24ec28984aa897b602c03944ab9ab6261c4e580cd1409103e0399615081d0d3e996834e881f01cc4a084bd00e628742f984ab081e25944b3897912ee24d40e185e926c2082c25b898328a61dfc4be8535089e2092207c4ab0026008407184bd00e6287420787470416261c49d89c113f605cc4e347478026006c0508447004a0084a2981750e8e266c4d28939089e01dc7af47478e8e2be47de8a668e8f111c0b290ad1f96113c0668952881f267c4e18a6312aa082c03b851728a6103c53944bd80e617e41c58a1d03c6) (q (ReplayFast.packedGroup 6 0x37cc36f86f90a9a37ec288878b1bd503262c585350be611bc63c407180e207ec1a7887f0f1203240c483d508160e444ff440b90fe03241a781fb00e206241fc83a50f86281a1d2c3d50f120e4636d86eb07a5062652e93ef2d4d01c60fd834f10fe01c40f180c9143a105422a81bd2bea12ac1fc839114ea255c0c480f50a265ebc1d287fb252e04ac18d89e4872306f42c885e30816180c46a839100e65ec4bf087b714f512ae52e8a5912a21644bd84415882a11564cc83f9095626a220ac41514ea29641fc8454882b0acc6a581bd088e004c31480d5082a3d8cac3852f10ae128c11f84d70a22359480488d710925d3c164903289af004c01281750566352c52e8a8312fe0f5425ec1651faa3f441648fcc882b1054288850f14d1105606a82b31a9606f42238a1507f210542f796eb097a135c54184ef12063fbc0b2820d12fd135e06a88a50f862a2225ec4bd14d110561ea80d50bd212dc3c487a90d8a137c45188d7082a29a42c88d64882b16546b28a2283f70d3c43f8a1d0bda2b8c27a80891a9607eca0685311332296452a80d50a1e20120fdc07103c621fc27a808915c61e242f6834f01922874010801b022207ec4cc899f07aa58549b4854b0f5205cc39286c52d7907ee27a8d4b01122b8cafa81fb01ea0e947e08a5914c61054b0a846b12f10e9607a84b70bd2152cbd795030ff62284bbe93d683f717b43ad81fb12a10d3e43f807103c6032450e841d069e135c1d284530a1a13d404483bd1291114e2f6860f30ca169c10a43a5819201c443f834f09ae17b457185313052501c1d287c51b8229b44c18a8903020dfc49743a5869e14c4c32856f0bda60a4064887f09ae1e2430893e3267a114c1d283b52b3e02246a583cb2416410c15c91de89af1f149f789ae869f03241a787c912610d3e9f7887e83f75854644407180e226dc0fd834f09ce292c3ac8a43041617b4a49801312e600849d284d7148d1d661a7807109ce07ec52580c9136e1d644cb897326c2290c1bf85ff089614f42f681730f0608f452485db145a179c0b281bb294a4d64408872510924fdc9a147598f8a294a273c1fb1446139c4db46998026006c050802101c625d452c899912a23ef452a455f8b025222229c37f06e625c21a7c9b70bfe03243ad818b069e114c2af85a718f61d622afc453136e0d3cb6381fb019224c452e4453a85e26da1a7c9b703f601c452585a7040a21140388a5301920d3c3e28a42869f17fc2d382050eb60d3c2e4982083f707ec4db440b8a3214444aa437b8bde34ba0fdc0c90eb6114c06487c300e207ec9c68a5283f703243e196c7271a26bc4c189b11a5e0f5453d89630bde584c54440c983f626dc20587b301920dec34c8a6086f703243d9837b144e3e344d792f72c2a17b49b48d4d0426260c392930712c503261bd85ed019110562a584150a2e298a2a5c5130a1e254a064c40b142a289c1bd8a1d257e60840b980c915f225f40c089a70abe29ca064ca2706f61694304850d30424afc50e80c912ca24e42c680f5133e358c69e899a81930dec51392bf0f6628740648955257e608449a81650b1a06042f381bd0a6a17cc25b854b104e5454a89894b2ae61c94bce88b50f6221ea2a5c6892a6e152a064c5e706f6289cc1085a50c1214343d98a1d01ea205425b97af019a540c3fd88a10256137c36282d10192022240ac9792a6e4c1a3d9c40b144e0dec2fc81fb00e228745218997037a58544b981731492179c2f692bf222e25343bd8417148d102e513837b081607ec2fc96a30f1f2fbc20e821525ed18462fc844b0a7a17b4b57440b944e0dec0fd8071143a102c3088a2c8d33354451346118c224fbc51f46119466358c51886990c22252a34cd8531a5625c2308c3e901ea543c459882f132a103e0de81e888170dec5138071143a061c1f2840b2b9e358c2988a47148a5cec4a6440b86f607ec5138a1d13221b744138849037a1074205840f2ee2159e04484f58bda61fa207c5a51cfe4d4a205d5cf0bda61fc2868089077b0f2cba9434987e21d14b35951483f707ec51183bd0692289c0388a1d081e27842d28c75040a159c0b9844700260084205897312ca25f46b180e312f225dc28980cd089e13d4831440b82e6169463a840b0b4a31d42b38013004a05cc0ba84470042184451b8d6302ca038c51995a1146118462d28c750ace060c1b8874502e617cc00980210036358c07180a10c2229cc9b38a668c23060c1b887450be614d42c693c1101e22fc23784e71489159e0b9894b15f224d449c895506e2060c6b1892f12a5139e2f68d2e881f4bdc513440b9ac620521dec349144e0dec22380130042006c6b180e3077a254452c8a5513320334205820512ea05cc05080772d2e3cf2205c95114b2033422394532d2e3fba1decd6300e2287400980250042006c1058611081614341de8939132e267c4cd89a5081e5b1c2c480ed1a7a25921dec20b0816004c01080e31ac601c42239379148e2534522950914910dee0fd8a22869307ec5138071069224fc52589b114b90d26513834925ee0d2403881fb310e292a1a4ca2703f60d24104820112fe26a41bd8a3906e2060c6a2892f1aae29a21bdc20903f601c47b88a4a86930d241048a7486934bdc53a41fb944e07ec1a4837b077a139cc3e8a2a89cf01c450e8a5309ce) (ReplayFast.packedGroup 6 0x5da438586510c9e4d3a2bac5e311e51506740820519a51286296821488d31ddc78985a504311176178845baafa0222215c2f329e602221e7d103011109c67c4827124410e862a09870871316b49c2405f8826017a1c3c40d02190d060f9813b04350cc62b9857506cd0bbe3478232849f10c45ee424b8d4e1b3a119c22b0a7e14f435b93f480db09acb2a402780da009a118c267068e19a4125422f868a35fa10fc1d7033a2cda022c0452d1105d631f82650cca1a0a0b0c45d0a3a1c32079c48b0b310216776800180023bc477382c904e60214419884f1dce4c2477840859dce09cc0008ef1059208c411980850c8a3bfa042c53b007a00d477c968b1d3d016602a811b010101061778ade8003000476f853b0ae615a40208ebd010a3a2c0ba8ee704e60cc477e80591e061dd43b18dcd02ca304202cc0411d7a00e40ba8ec11dce09cc11780011dbe021474583311dfa60cc41c8877106218fc127819900c608a410f85cf0a7a14ec2a0879d1dfe0b3402c803f13e604f401394b31d7602ac23e80f306ba116c77c40f382ca0584555946d181603cc4c787d080b31e7402c43318a760a2c672816517b505d60428e8b00823af401c80011dbe14fc29d8ee704e60cc414584a12cea339477c83430c96151411b8f03106e193c43381750e710cc60208ee704e63af401c8efd306620dc4338ee71dfa1d942188388849f010475e80391dce09cc77e98331062000476f80851d16018c114822f043e173c29e853b0a82276467283310f3a3bfc1668cdb05ea5b4401f89f3158a009c0518ebb17b602aca368163049e338a198cefd0ae615a478187750ec633a2127c0f30fa102160208ebd0a7615d42b4806f04f206740da8b5516fe093c78198370a8a20e477c87e706623b9c1a08e9f0242021423e970a868314ec0258469287211f477d812701090cc678185730ad23bf43ba913a849f15a4020857500de06d475e819d04f22d5401c80011dbe08bc3ce8eff2f1220e43f3824f1d76015403e811b1dcd093e03782290ba2173c18586c30a7e14f429d82990d2226c202cc2f50111010629d8541000e05e402780590f3a010478140599df23a7c1178eff05b2136417a8d2c808314ec0bb81990a8205e40208e8b04f2013c77c864b000e3a7c01a8237106e219c4868761070e599c1a18330800f011cc034001800e000402c83471dd614fc1a1854106820e84778838b106e21e4773842b05920f3a02cc00710624c3c00082610496092433480591e020c3475d41758eb60e1a003c00704c214ec127400184c214ec000883f106605d4127c64b0c8a192477c8eff1e065a2c74f8f2305aa1e747784175800220fc4198007b06200a401780391d163af40ba8ec080033bd41a582610a76001c3f08831000250a41278efd0c2660c401e802f1df21284745400184c214ec0008057306260cc745864b1dfa128477c49f584c2092c1248613000260c2198d7cf1dd5001e77a834b04c2092c77a834b04c218644fa8eeb0662001c12449f58ae615d4122836b2f9d27ce01f853d0a8202ccbad41758a7615040d6817493d315a4b7749e590861b9a4f0c48909a62b3434f8b1a93bb0adc82b49d593aa277480b82c52059277616d82c7238d275681b91d10586488a4e8d75d2a720ae48f249cbaeba48524e1c9c305960b4c15c91669387270c80682b52049270e15d82cd1ff52706979839f269d26f6293821a937316249d049b38a3a146c59649b18c9e1ce21d4c235075249b2151c6ad2cc24bec15147d38ea61f4a4d2d6cf2061265e54b899722da0ae48ad499785960afc8e249959fc6619a231c4632a0262124c4cbfd00e1166601895108a9700f42a541518b320542043c5e5010d1e363c6986a811b1784a18406d811a01b24c1c58d316126062cd985892ff190cc2a4979885e61824a0c541128125de15d965e85bb5fd416e4973826a57aa4b8c58d315125a625f94f48e1b191c386493b8bda35ca3c8c791127502fe2e780be85cb0b94bb0496785da3b0a061c0c32e55258e8d4807092bf5aac03844fd80e24f1a12cc4fd04b10aa627e82a892af17cc96049558a264a02270c5e109c1254e2d093b2929b5c34b85494b8c024a124a0c5752d8124ee3a99776927317b4acf49358bd65c82499c7ed0a9d24c63a686731e2512ee2f184ba90ff0f2cba6484598260f541ec83c307ba21fc4228dd2922b061c157487fac2a514c5c2912b1b9d21162f183dd1b3e070c42281df10324b34a1383fb1b1d21164228d3690af00fca7b484581aa3702412c77f03860f0c21a820d04062bec64c80cb07de077c40c92cd10d624840f4839d0f7203b414d9376902b2e140b28c12900b373c3e18dca866f1e4419b46418c821d84a26478ba2061e2a3d9d0c7057e3f423c5c2f901111d6621483228c234c5c7da42e385c6039a2a5c64b2a2e08d2277c04b2d165734a7d43a98c8a4a1a0aec3a902ba4b9a273c2cd05a63f8226bd20322fe0b2c82044ab882a0b2c1669014882b46ac20a901088ab0b4c800441585b20222137c26f082a4a84140827f1ef910561378f7523460a0c8d8426f84de1054134826b1f4110561378f8704e2484a137c26704de09b47c7440ba62208ec312800d05610e463229644869f06545ad41fb86464c0c1254189946a28dc3e387c91c0e381499b94d90e96))) (q (ReplayFast.packedGroup 6 0xf645c68bff07de31d44cb827304f631f415f90350f6e1c0c81c4c7da39e1edc38191d298eb4b7c17289e918ea31e41308c7b01d617fc2bc8f1b0ee62fc263dcee105fe1edc78a4c799e123c1c0754c7584e60b2c7548ea701d52ffe2ac8bf904e60b2c8224bf99e1e3c440754b8d8efe10d41e18bdb03862b7463483ef0ab20a6c1ce887110425d3c6704b5d87aa0f645ae83ef14be2e345fc8b1b17b52fe6139826109562efc51987b705fe490a5dfc2d90582405c3db82ff20712e361ea8b5d14be0fbc1ec8bbf171a09e45fa813d1f220b043db8f7f2c123e4a5fac3d901cd2fc63b08c9a977f09cc5c6cc6916db081c0734b5d886a0f645368b5d0d9e039c106813d26b62db416682731f6244148784b6d9f16435413c910496bb2a2416c922e834f04f40d346cf8d9e40ba5acd5b914392d5e3e18c9a965b0e044828c9b2fca325a58dcc6915bb080c103820b16aa2b1467381ed0a3e338256dc7b71e2d2a4691782c12391297e5488a5f153b0b34b7e4a97801a4772502c3d507b21e64075957b124f1e641ec8a0488ab45b48c3892708a929de3cc8a769523297c90a82d9205529ee53d83d50f4629dc75482e71ddd29ee0038ea694ef0f541ec80eb140a265a538c7a10f3203aa534c18f298d299e34588f894bf5accb048a76924f45b48c49187057658248ad476d98be1f0c62e476b8c4a189ca1082b089af0cc4529843507aa0f64beb934d25ae0ce419d801d001e1dac52f8a6328021694600841d02f6300c59b8c0d181e0fb40c184e50ab2135c5e4476b87aa0cc41ec833b25ae294c21a8c0117da300c60883ed153a581c90644d7840e0382198ca53066229a426b83ed1801135e493879d0f2e1e7c5298a690efe0cc421a83d507b20f0c533808909ae48bc7878f1118022a744d88c11234e1dac8b882c105b2472456c902f25be2f2405b85db0406081c54b8b3701c243540ce803f1f151dae98b938714d60a1c914922d11d23e2c2458c0689af0f6421a89270f3a299c3cb879f0662294c1ea8a7b09ae2a243678a91059a29c476c8edb0c3a57e43158c01153a0d1c608870b22a61db43b5869d309d2a461ea843507b2294c19889270f3a299c53d87970f3e466c7958f29056a2a446008a9d23f23044afc861e95130b2c169919a94f7089cab793172ace29bc009804314f643c482e8fb1033a048459b820d155529ee1698fd71e7606746008a9d166e3eec6084a67a41a497c04482d314da29bc822492794a629a43bf8331086a0f641e18a7b15120fb45f6892714ce2b645e4820704162aac607831b0f862f6ca4b8c1095b3072497594ba924f29a421a8a5306622a241f687450efe0f0c54e8c110ee22b645e481c92976209c417886d124e0e743dc829b0dbe0c54a4b868b2ed60c4256cc203166e0dd4a4b8bda89cb161c2ef853507da1d143bf85f5039252ec14a8827105214344618895096a11b427281b918152a761bc8b372c2a611226bd17f09ae0b3415a924f05ce476a544c331180129ee60083ed241a48c490189b10ec2469c60887712cea3e2c53d8bdb25de09e48b84a7b84ba0a248b88a9d2ccd29a61ea8c028c9f1cb4398869d30010cc61ea8c03086a0cc4534879d0f2e1e7c1b18a5307aa0f641e1877f125a4c5c5398a7b14da193c5448a911e2248bc16082d91822472481794c725be02dc0c981952c452a2698b833122e23b6c8cd82bb14e24b7c2ed81bb073a21c44488c11298e5d045444a97a902081c0ac464f8eb61f0c3b28a970c9e466254bca91245a193e32786730d464e646074a9184e62f6a53dd31707de2a2453d8c109513531c0ca8bc894f70fbc53d8bc917b6080c1c08b3694f70d8c53b82ff1dae2b64aff83992c0129de90b8a758f6e4624166926094e70f640444a71857656f2537c65d2a5d29b6906925f059a4612534c43514d2304421a836314a60f546018a6d0f861d843b28c0f2c2a084c1058ae3166e2aac5e48c0707020fbc03b8bdb1f660a2c93e4a6d8f86303cb0a821304162b8c59b8aab1792301ca50818117e129ae14492ee94d34f2ca634a67856a0aec81e82b907325812532c44f0a36530a531d38529721dca52fc38914710cee19d83390c5e00741584a538b82304a0aed2df07425f5c0ae871b0bb615e4b784a49a1a2439c15d90c8948f4ddc3dc4a4585621562521d0b50f3a42c251fc12702364222367d05d059a40121c7c1810b2612ea096c12d30a21b3c1c7910c947b083404881b0926724cca8a41b98a06141436f80ed03721ee251cc33b2fae1c7c9ff491b8bc6246a51bd33731410fde1fb953a946b057cbdf4a33938645dc8e882bf206d272e4cb81e1139522a606688211152520c2a74a31a75a10ca516cc11078e36721e0c3c1194a0f7c657422fa2e2455c8b6916b073208ba513cc111ba2326c67b8d8c943b0eb4b7c42c7943a289c8af82c72009289e16c82c12039287682e919b057e47e2503cbf3058e0b648ad4a05a5160c82086c195082604324ffd6bf1f3a3d824f9d2af21b92766321803708b126c61a583472405263e4c78b5916ae2d724c7c98f19da0de4681498f86e22d5c67848799c6e395c3e38e5a90eb1cb439147758576046c4bb88750649128e6aa84a30b0e16345df476386f20d9c6c546cfb0a244b2348cb4b29762dca328cd4f0c6d173e00694768b33) (q (ReplayFast.packedGroup 6 0xb645298a1d20560944b04828f28661c3609e885682c311548b68f091e0e0f64044800704ba0f543d0879d0f3229dc90c80eb21a2265cc1b8041265220e4908968b10ee483c386854502c2122457c813d1f0d115622a857b87b2022421a8f2114da3c7c3d089d688ab001c21a83d508aa294c26b8c0307de2f241018aea88ab0f6404480070b820f542bd8a1d0f6e1154390960914ea1ca476b833901c204f4381829894eb5acc5ae472987aa0f6404487b70e4258243d0879d0e523b4c768915b14ee0e6499490bb1b3201cc0b28b748e531e643ce87a1018e0f64044800704ba0ad453d91e92652432432487172d1660dc8f188370a8a2434394472194ea462417382b523cd11561ec808907aa265c96f84550f421e6435b82e50e420bfc7928f270bb528766cf8d8f010a560a390c00705220f541ec8089132e10d4a9486df0e0611522bdc3d90112001c21a83d5171a24b412883a1067e0a3c5ad862f0e4215ec5448997143a54a43d086df08ab2a7422a4b8d800e0f645c680e1027a5c7a5c6c00f003a0f6404480070b8210d41ea89972dee5f1c158892d0c4a1af40ad815d14ea37043d180d50bde4604b65904d1b9e15148234b5da2b60aec8c34b2d8f0a5084be3479f8f461adc381952882bb0f541ec879f0f2e057258dc5e32e992bae103952d04a21a7c147834f002e003c05049d7886a0f541ec918514da483415a879901d647823f5c77f03920fbcadb94a08f6738bcad58e2c834f1a7414c41a58f3a525a003c1a5000e0f5466e41a5800e0f541ec83c3034a349c60181a72c2a080c1068d9b191a2bbc2f181bd0196077c40c8849259a235ca8a87c30aea35fc6ce931b1b25069e1ea8435000e06943f581a718060f646938b750f663c249068f0714be1e843ce879918f229dc4e590d1265205946cc47b396ea300c6938375070209e41308d7f1b3a5f940bb8d9902ca43547a890c10f6e018c86d82ff0f6604f49e947eb800e0f5460183d91a4e06941e1960f041a084c1038b751b3632340de8aeb1b32197c291c7c31b39069e601917122da1edc8bc807316ea0dd41c08d7f1b3a5f940bb89d71b3101ce3db9615040608346cd8c8d15de01cc37e8d96834b001c2e083d51b3d001e2e083d507b20f0c0038a530386069c69b8ceb010a0c6c64e8aff041a084c5c28dd315d6373c32f8dd507021fac0af81a52e9e37020d2c5ef0b26060440c881d10924b349b788d728b6069495680ed00de09d428681470a461e7499447eb83021fac9a395d895d7164c0c08165072a20749b781a104fe4fca56ec51f1a25148e8c3845505a61b7c800827b82821c3a070c01d001e03820d3c00714a6070c2e083d9078634dc67581a72c2a08346e98aff0bc6032c0ef881f1002039c6e08ffd2056147c13c9616834f001c2e08a5307b234dc0428c9d034e17b41098b8519d62bfc03a8d370196039c6e08f330922029c2918dc8834f001c2e08b8514a60f6469b80851ba6085c2c980070b82294c1ec8d3703860f0c0d38dc91b825d3c9558d64834f170452983d91a6e070c1e18dc12e9e212446b92ad2f4e146c6db40858406081c1058b8515fe374c0f6851f1b81001e21a8007034e45c43db83ed07de45e404289db04f62f6c6348b5504162b7467387c319d1276eb0a8203193226dc4da8c8b0f86326c37886f70e9e23e49ff427b800e069c21a917107de02141ec808904f62a6459b80cb01ce3ff213dc007034e10d48b883ef010a1edc8bc83ed07b202248b683c30702276c26b8c11155601d413d49dba2da0e040e189db04162b7457e8dd103da146437e8dc695bb45b432f8177217205940ce8d8904f709ec7b349db8702322c10b8c9b2aea2cb2042c113041a081c5a58bc9010a325c0bb89d782ca42e20d3c3c3034e2f6c4ed89d715ba0834109820716aa339c63487c307de33a48958d3919c92b760d38bdb07b2022458d83d9000e02241f780e714c5069e1ec8435000e02240d383ef230a09fc7b68a63151304f40734a63886a3b6c76c83d507b240142ac8a711511069e1ec800701120c6c1e18085034e080c103820b02ee2a6457c8afb1556164c0b281c31ede42ec3b0827f06ea2bf47a68aed04f71d3c98c80a6834f1dfc2fa8bc9157e325c0e1820d042614d42f38b4b19320e5440c881d109221ec45c88d7130654ec2638c92810b02144db8abf136a34e41098c9b0f863262042c203040e082c32f8afd0f862bea003c3d901121dfc21a8b5d0f421e745c6800717b62b7463483ef010a0ad478792311e22249c99490d519ca5a2cb21408597b6070c1ea82e7018e1e743d0843507860e740428ef710e2249c410932903be179c672400796ba0f545c682e70f321e841ec800704e60ad413a8eef010a069c7c0400796ba2e34020879d0f42170421a827b24323c249069211000e0fbc86893292d16483c2a28c97040e082c57c8dcb100a148401d427b8f3a10d4130827904f6298c2b585ff0af23c4478d877307de2fc2531c7990f3a1e8421a83d507b2001c5318f0f034e3e2a531c2e707da31f41cc8a62800f1e84003892694c74ca4b4587b714c631d43818aeb21ae49045ff923498eb491c86d92390ec22ffe2a28dcc94c75a2c3b88bff270a298c6c49209219e15149024bff8e063e4c8d68063007e59225c6cb5d0f321e743d0843507aa) (ReplayFast.packedGroup 6 0x64c16e836b06220c3c2b7811109fe182201ac1c307b20f540038435125a4b6c1968251270e17041e180351ba6374439e803917021fac64c8207032a0d3c57d836b003a003c070815b019615bc16e96e92a7215546e58761120900e621a818f104a2d6c2ee85e702b6155c6e5403587aa001c21a892d04a200d4101820d031e0dac5ad8753002e007406c8311061e1bf408840358bc60f640038435125a0cb49c385c1078600d410b80390b22034446b87c30c06561c6db851b00e503460e185c107862124ba780738f86370201ccdd519361fac5c140358bc6070c1ec83d5000e10d449692db04a24e1c2e083c3040e02140ca834f06d6003c0ad856f2dd24be42aa865309461c4c286860311ae21240ef87c31fed001e1ec8089000e10d41ea83d9078600d4068827b018e00e403984d71afe039c0e1820d0426081c5b98d8b19165834b3f407384a201ca01cc03501a209ec06385c107aa0f0c1a184d70072367c04281c3193a52ec413884903be178c6e9821302ba2bfa01cc34309ae00d4068827b02c210d41e18191007205740b4820d0426081c09e8f6d030a374464d8b832a960674157418586f21f0c5c0416995fa0de43e18a992c2a2bea0aec03501a209ec1ec815c807300d4068827b07b200e40aec11301cd00e601a80d104f6031c1e1834309ae05743bf81c3056a0e74438882103b200e40ef85e70bc61d144379373086a058400383d9083a09740398329048a2144429880b119e1f3c1bc983b02d206141ab427b94c60b2c13d4191800e10d41ec80730452064213dc0d1086a0f541ec85591d621b3c7598a7083230344003843507aa0f640a780210c62352c522415d82c2001c1ea8a0b141a05741bc8b752c2a1f0c6cd40d18b820f5406884d7143a08bc1f68a0b032108be6bf83ef1916080c103820b16e62bb46c581ed0a3214846c392a51b0506461ea85c101a2135c50e8161000e0fb41f88a0d191a080c5ba837902bb36740a7d4970f3a193a068c03502c2001c12e843507aa0f6420e834304a224b4a96828f00e603440ae8b2d04f617b43d0814f056200741a78b5b031e085c089832910a24b844208865070a1d848ce89f50955053ea96962f00de09441a1825d083a18bc35e96f1067e5bfc18b874f002e003c0a78fd901da04dc387869f0a1a02840cc838310c6219c40488530652064406580cf18110646b65812902d21ff41fb86891ba236f48918db281a30f6421a800700e600d406889c280e70a3c386813d008300fc121403587aa10d40b080350f3a0b64039800700820a44068c703062101ce2b4857307423c647828ee71e1e1dcc3b083991b390106003825504a208a401a879d02c210d41ea8041061601cc2b585ff0af23c6c78887730ec2582c6c6407389ae0b6401a87990f3a1e840b0800704ba170421a83d5083a0cec2ac8073269a08bc50286490ec20344b338ffe81a324343bc883710d208dc1c280d1068a40a2039c6b100e64d542ab96ed0ade167422386370e460ce400794fa80e728740c88073218e35fc6c483ef02ca276c5b9433b89ae0b6401a879d0f420584003825d0b8210d41ea892726525a2c1b1833b22e10d8e50e819100e6475486391cb0a8a362219dd23121aa48a43248761306e1514b40872a832328740398d7f1b120fbc1cc8c8b13b606445b9833902ca433a039c7b10dbe0fb41a4834500e62dd46cc8c8d02ca064419c90ce80830b6421a831509ae0b6401a879d0f4205842e0843507aa0f6419d84551e2215649188041124e4ca4099876124564354b458857245200ec7c5433b85b200d43ce87a102c20f6478b91d322f2491c15f8761207201044939329026648f486d968b10ae48e47c9803b891200ea16cc0350f321e743d080070b8210d41ea83d917f209ec26b8a1d05b2091417f8c7b15b603aa16cc79f052109ee128879f2a5900d60b0800704ba10d420e827b05820b648bb9037006a0cec1a1836302ba4914324876116910d8e19d8435125a001a19dc27b05b240dc21a922f058205842e083d507b2135c19d8a1d019615ec90342d984f60b040b0800704ba170421a83d507b2107439082d9205e1ca41b1833b143a40a45df8345082a35fc43083ef070a322c3e1820b1b150d8e13d82c10e4210d416c902f02c2001c2e0836320721edc385869d1baa1d84496815d20750d8e1a1822b02c2001c12e843507aa0f6420e82ff0d7a0d8c14882b10ed6057433680210c6e190481d4729886a0b6481783d514a6135c60187b7177e0fbc81c8bc9060a06441a7472184f60b0421a91710e42294c26b87b70e5245e2390c27b1ffa10d48b883d507b20b040b085c101aa032c390872922f21edc6e04729868608ac0b0800704ba10d41ea83d9083a0bfc35e836305220ac43b5815d0cda008431b917b0c831c543204721867628748b5857b868a35fc57683ef040e322a160ca3305820b64c3442c19ffa0b0480b427b886a09ec2bd8a9122e115ee00383d9086a09ec38682510e4215ea386c28f0e1a0c3a390c6df02c217041ea83d909ae28743d8872107da0d241a28c8d22b2081c07083388e4335fc1f78b6d191515ee00385c1086a0f54188825109ae28743db917924860b048e9427b97ea0f54b04827a88ab1edc50e4161800e170421a83d507b202242bd845522da058490a96b314be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb6421e83dd25be064c187945306760cc464d912b1b990cee00393910ad2514c2fc83d507b21e5c5ac43318f463fe4be386530c0d0c3e1e183d9000e02140ae82d9087a0fecb4c827b05ba0c3c7fc97d52f1d0c3e1ec80390ad614ec1ea87972ace2ba42ed42dd833205dc16e816510090b76853837901b10b66b4c8199038617b42f7827b02ee20140b2835b12090b06041910f22321d843ce911a84f7374464d87cb01aa36fa0c9c19309ce44041658ff4841b17b44f49390832743dcbc28fe483234e947f94161800e10f20aec007301105464e182c081b3362c6c787c31b1902161ea8007010a6024646408587aa300c0de83c301b2021441388492e9e365206cc3d5000e35746bf40d18a46367a042c1bd2a2a509c9b18d9e800f0f541ec83c30b8200d41a184d701b2001c101820d011202146cf8d99191a2bbc2f39515037a617a042c3d9006a001c1018089041a585406c834309ae0f0c0e18085192e2afc64c80cb2d4a147c6494085806a0d0c26b81c307b217040038089041a58541e194bb104e21240428dd316362bfa042c0352976209c424834309ae070c1ec800701120834b0a80d907861d1404288250bce372a042d74f0bc6077c0658af480b30d0c02c8a1d1a6d01661f683f11919001e06c80350686135c1ea83d9083a0f0c0bd80850bea1d140ae8183000e0fb41f88d99191a14d40b2858d040e082c5778d9b0196076440c881d109222fc9b788d708da05440d08ecb2c9654ec6ce806f1b26337428686a0800f057404280d902ee0f6420e817b006a0d0c26b8007086a0f541e1805921c605840b28d990efe070c56c839d192e21c4103820b10422be458d8dca80b3057406c8177006a0d0c26b83d907aa001c96b843506f20164068819d02ca37340b48f79068e3e5a0b4c0432cfa559c3b840d1a1be0d1c8624059806a05741bc837507b210d400383d506864b5c06c8177032210740bd84d7270e29ac0b4819d21da43bc018863d09161a1c47688f111161f9c22c805901aa41bc06882fd219905a61ec800702d200d40ae837906ea10d41a180d902ee135c1138f5502ca287c672814f1b99064690690d5136206748d381691f15057604283d9083a03640bd80350686135c0039387086a0f541e18b7516fe1dfc1f685e7032608bc0b0834702ba469c9148a6b02d248b47c5876509162e0c4748b7882bb00d40c98435000e0f6420e80d902f602141ea8b7507da0f0c1a184d70efe2dfc2f3822f02c20d1c0bb938703220ae40ae80d10ec215145c191c114d61dc2117c1c315b20e745a58871040e2084ba68a98832300d41a184d701b202141ea8b7507da070c3bf83d9083a05ec003843507861e745378191103221ac1ce82b9057641720c8cb75038606420c9c0350686135c06c808507aa2dd41f681c30efe0f6420e817b07860e6c438882103235d3c5bd408581b20f6420e817b006a0d0c26b83d50b820f0c5c28d9f1b9e2874042912b1939036601a834309ae0f6400393870b8210d41ea9637112e00e42c285a10b3a03646ea8dd3170a36dc6cf8d370e7e0de42f88183010a287464e8f1d24ba52ec1c7882908fe225206cc3d9000e00d41a184d707aa10d41e180390b3a16842b8856f270e225cb1b80d906864b5c044877f03860fb40c88b811b6637440c1876302c22b641ce8c9910de081c9b7939715f506463e18191170500e62f79387007106463e183ed0efe064464d8349071e2b6436f850d05360c4453587108323081c57e81ed0a3214846e392a51b6906162f7855682d3010c143823a82c3483415d82b92c05057691882b92462418415d931324fd056e3b597f525f1034686a8fd705764c4c8784039905a4d3a01ac3d9000e4e1c2e083d50786022401a84d71afe363c01c8d8d2c6e362411780d101962bb4106820716e644ac64540d187aa001c1e183d9086a1704044803509ae363c6bf80391b1a4e1cb1b822f1b12179c3bf81c303be2064966886b12420e7414d80d1191607a4a8980ed0aca291a068c43507b20f542e08007011200d426b8d8f1afe00e46c693872c6e08bc6c48a09044e080c5b9817702ca053c98f8fd68073363cc0880d100722bb2068c2130f86362a01cc7c31b162b8cb0a820b1b062dcc64585972b3a248ca508d892bb65cc46c34035806a0f6400393870b8210d41ea83c3262e4bbcb83931103c208ec98f840b0ee2189c0078043067e0cc401c81c302b605742b8818f032a56fc30880d11baa2e0c6e68c9b07de44aa0aec1e1263e056c0e193af0476010c98b92ef0ee25c1c9c383c306ce15bc30881b5095e03446748b831b9a36d40b2807b1eaa3d3c1cc8f5281a30344672838116fd056e4e889ca81a3056c5aa8b790cfe47f4068854523f641920adc165120a03463b08a4880734c44313823b001e0cfc021840b03c25c1c66e8d9d00720d9c2b78611036a36645ba81650702292201cccdd0476010cb8392ef270e0f0c2b8818f032a56fc3088b75191a364c6cc8381037a01ec2f381651a9100d61ec80070b8210d41ea8251125a4b6c01c80d1006a367c06cc5231b3500d621a825107b20f54003892d25b6034401c8035308e294a068c74f27960daa01cc3d907aa001c21a892d25b609444a085f90bda084c105803907562d6c3d1857101d618243828310807324b41288017003a) (ReplayFast.packedGroup 6 0x128c3d985771cc6128c2bb8e831772334462e8d1d0efe0dd488a807b15b2075c79b4577b036180c46a92cd297612aa20ac5770af2105470195a31c0915e660c8ca11bea0e3c5c54415810e10522bbcc171bda2e241c78c9e882b37f470087c31bfd0d5e03883d926d619f4b4c86db07a21c94327868f0ffe62e42ee8357082a3634ace8b90882b061c0c195612a950d5e06c8577082a1cfc1ab8b7f16f62df40648b7886af0de41ab44158946105430188d5259a52ec64d45778aee38c45cc8c2d071e32ba2bbc4e52ac915ce2b9918323be0ad490545738ae64714164915a8ae70af415b916c8ab31c3c33687128a470504bd4866d0e1d13fe2f787850e5e1e9a278d14b229a0adc8a844e989d2468415a91a489d30b2415e919e82f311240bc807089cf173c00e800d0bde57440c2859d29f513966ca8d97010e364a26bc8051b9912beadd8b44895733543e18cd288ff1bf4038968688b306f40c098bd03b5115600f8ec8886b25c445a92cd2b22332c66180871975105673e83f71d02021c73443ab98560eac62e43f7975a39c462883f71989102e7168c2d12e22e621fbc9711f0a56421d5cc5717aa31940e494a10efe209c62783998be65c621c2c51b09750dae294891086c755e41b1905b057247da1b1c2cf056e409a1a1c68f0ffd00d66ae8343006a55521adcdc71b7e374419e8db486af20147cf940b308a20521a7c147060a1c3a10fd1c7238a3dfc863821f202d0d1680c9021204e3cc47e7803b203d0cfe15c82b720863f5482d90531e72414401dc76100750cee2ea96350ffd0cc619d8331238e47147bf821f218d0cee81590331e663f44818819d09122de2198c2c324163e24869921d243e06742698b7a861f0b947868ea305863ba2172c2e51de60b3c75042e585720adc75642d993aa0b6417282b913b90b9616c91f3059e409216cc2d105a60aec80d42c1803a0c3a13dcc730f8631c211dcb57193908361e480d083cf083460941a582ee5e640b4417d8a7662520bcc5290a09008e008802302f105a63ff836482b716b46a788f9217e4ffa042c00702fa4e9404281910386056c0d2877f02ba0f641e181e7136a26dc5a58c990476206443587c3193616b4bf683dd073a0a6c0a7816905821e843ce938284775d3c64941e7800e05f49d280850322070c0ae83c3047602140c881c302b6069400383c30bc6079cba781df04f62dea0f3c5e307de070c3bf85f510322124966892111ae52ec0f3840f0aba15842b280ed0c0621ec3dc850d096a13a4172427b834a02140c887c307de05f40e1877f000e0f6406a8a19143636fc13d8d391b7509ee06a80c72fda0b640a49763060209ea16cc5870a6a178c2fa850d0a52180c14a8db911aa1594966892110f61ee4278840e82fb02140c8815b034a1dfc2fa815d000e0f0c16c817d06622afc4a4894515f60fbc3e18afd1a722be419d80d515e90cee29a85e30386077cb5288190a1a4b3443d840f096a13a4076972f15ed0cc60e180cb066226d44db8c990bc6077c40e88491172235c2ba87c31922326c34d8f130ee234e40c68725304a325a198c0cb03860fbc198833b0bc61f0c0ef881910924b34bf088d7081e371c2ba80ed0dfa4ee46da433b838608ee11d882710925d3c6de433183860cc45108a231a72372c2f381df10324b3411d433187de070c3bf85f50bc6077c40c8849259a2484bf088d72976079c207855d0ac21594076860310f61ee428684b505cb1b7c2838d5d1b0d05f60e1877f16962a645c083ef0196178c3e181df17062064966886b03ce1a441cd817d07f60cb4a6342d98bda58546b98b4b15322df48938b7a84f705a44ca423b993252ec6ae8d8a83230f0c04281a50efe05745e483ef0392064414d839d10e222440038bc9297635746004191800e06440d2808502ba2f24607820d000e35744c689911802061c2728d39181908363e18c10834b5a640ae800704f632720c9c5a1007105a611d97071479056e0d2829b03261d6c0cc80850386057400383d507b20f0c16c8177041a179c0b2890503ba428c40e88b91306191c172909d02b6102c852825d0e2e10f40b4872705f60c0c7a58907213e42cc987966085cb0b2c1668fcb05ce42c216cd2df0a7617bcb1b9401270e173c0ac96f72f8e15dc2ed420d992e5a646e7877f041a0fbc56c83fb1b110696003819307b20b644ca9755034a078216cc0070106064c97b819902ba031c32f817705ca42c40b282d885cb06640c9865f02ee031c00392f702ba1e74989968b05b2059487f90a3056a428216ccc970f96372a160c08305b20b0489442dd807e03a216cc08322310b0615a9100841b1dfca5083ef104e4484436839d05720aec15a90fc8327001c0c9829b01060574b4c820d193a326c16091390f861e843ce8c991ff21c2430742c186f23574645420dad32021400383c3041a09ee422843c841b070ca5083ef104e44ac424974f041a1f0c6de94531b7508360e1974f1b7d064e04281c302ba001c1e181930582326cb4c8dd50efe52841f792ea83270f541ec92df03320574003843d03261e843ce87992dee0b94b4c801d041a27a41fd95d105ba09ea0c9c00707aa0f6496f815d010a0f0c16c81930c3a02dc31286bf2a5e1e8c2bb95b90a76176c0ea830f801e03a20c9c3c307b20f54003808502ba)) (q (ReplayFast.packedGroup 6 0x14d42f085f10c060a5446a88d70b7a16fc0e281c7259a248445f88a309be07ac3dc846d088a136c06980ed00b61b7c33384f3089e23dc4d0952a8903178439296990456261c5ec87c317ae4db42a68bcf0a365f2c21ad4971789101603d85dd02021c942f7936909ce5bda1dad6990b2608ac60c8c23179610143e183b5184227e460e4405ad32308c46a92cd2942550460a410182ba00d40808c00876b61ec6b28c172f4e306a080c5dd2d321b1401a82ef02ba081cacc85930202565c1bc95310bc21f0c1da852f2f4e316c2888d65096e19ec46b88d900de228c46284db11b6113494143b58f860ed428d8c48876b0de42c985f10bc21f0c301867b1892235446b88d91146231446d848b090a101426d41018bba5a64362803505de0574103959904f6164c2f881010cfa10d41da8bd7188e314463385e10a361d1430188d511ae4b3445193e50b7216f445f848109b50ed613d85dd020219f436986d7045612a4294807101864db421b85470eee1dc41da8789097912a62ee81010cfa1dc438886d7045611d6396847e886b1b4c36b822b0a5e30444fc95770b524db42a688f908ea620c02284a882031774b4c815d0b6e04040f386d30dae08ac34d95770b524db43bb41018b6e01ec2ee86d32d321b14177820704f6057411580350c22302403d85dd006a0bbc0ae82072b3209ec080851b180d04062f086d32d321b5c2c9822b0c0e180c46a88d7259a1a2421a89f9020226e44d3861c8203164c2f88c43189214d43a288bf08da10dc080979e8c3b164c2f0860311ae1a2436b97cb13722f942e094970e5a0daa21ad69904562f5c6238c67135a52ec4dc83f1185a317c0f584ff01da0fd421a4611ab32164c2f884e300e214542f0894b1aca12dc04488d511ae4b3445184df0c2218745338bd7188e5f74633461da4760b3c9384611a47e0b3c93a45158be2314461f8c5313f2145430845b7ad3200d4177815d040e566413d85930be208ac286852f0a52181c2db8c51187e314c4fc861188de1d14c0d8c4d0c0614d4bc845b78456164c0ae827b05de143429785290c0e5a6401a82072b3217c46b288d5259a16dc307846f0c2227e4aa08bd7297630b2308d2cd17a65f6c630460f988e27e4621460798b2312c62089f90bc2315430192b313711776177827b02ba164c03d803507a21c942b5850d0a5e14a40a0808900e2440c153870b0cfa15ec2bc87870f5217742f7860311ae236434488c50b0a236c2e097bb1812113c2db8c408b83310c62f97cb0d3a2f922dbc087180d161660c8c171836021c60e457987a2197411586370d1e15e411f457b8c5e559c2bcc437001a5e7a2b5c07b0456107438787130ab21af4182936b0ad6051cb3e910302f6262c2bbc4ff0c6d15ae35e80b70957550415842ef887e09ee03d815d032306445f6415d80f60574369827b07aa001c30e96f7002a003405e96e9028a05242978709014a5c3c21e427b82ba01ecaa096f70182566cb4c8437087e0f7417d854705de14343848143071e09bc14b827a85df0574aa0854700f610dc181843f2dee007400a80350182566c0cb80bd0042003417392df0da65a642c98601083a051cb97871100de0bbc33784ff0956567426b882902ca555a177d67d0da608ac2b580a505de1a3c40d847b09fe05ec2d78e9d0b0515aeb3e8695094e126c29f84ff0b0615a674e817a8a8f01ecb7b80bd0042003400a82e70da61b5c115936d2632151c384869d014a051a2a3c7770ee215a42b587950f3603aa25ec79b13d112ae20e8177086e10fc1ee979f2d2205ecac8800d2dd2151c25580d50979151e66287c3198d10d631b847f062e19cc38843b3a09e40bc164900482bb3cfc1d9815d037a178c2c9807b086a0f0c00385470a1a180c46b884903ba0214b2e45478e1e0c14b048148886b01ec1d9815d006a0f44392840b086a078c1c783dd281e10ec02c8d8882bb05741d9c07b076610560428088879f003406085cf13d25e0a1d9c5ef075a0f443d487372f8e003405b92f9079d0eb61ea94ac82bb0eb41e8800702ba1c2c181843c82bb0eb41e88177000e01ec0ae8c9702ca42c4851808905a60b347e5933921390eb62f185930e4a0eb435e870f0a1a180c46b868912e20ecc64b43ad80f6151c1d686eb2d3208ac20a43adad3208ac1d68415ab3610522a3c72502ca5304286870f060a151c1ea80070c3a05222a3c72502ca530421ac50d0e1e0a9e181843680f70a9c03d441599aa33044e387c319a6299c389870b2e8a14a436f8cb9067a3322205c18112e222d421b92cd0b6d0eae34d8b7886eb17944dc4357845611fa03dc3d90db60f44392822b006a10dc21f83dd0426081cb4c830305561c3c385850d0282050c29785290cfa4dacac2807114ce0d5c2f784ff0c6e1a3c5b3858500f636342bc8d8b0bc2180c46a92cd1722322cb3f838f182901ee03d8b811b363264a5d8829118a236c6e8407b86ea0eac3e180bb03ce01ec6db43ab8176079c6da807b80f6246a1bad5c317050d5e11583d90db60f44155843706061c2c0388a670cfa1c3c286969907ba1c9414d8357094610541ba83ab3036180ca6088d511ae23649668689118a151c21a840b11b62e545c94435a976610446d816517ad0eae2bb83ab1766021c5d543ab886a0eaa2bbcd0d174a31147728cba86eb) (q (ReplayFast.packedGroup 6 0x71c02c80350002014405f808903aa03040179165032e18fc08086d702261c44123821f09d20a5633b825b04cb002c00a80e8848f11f4246848b293e48ca10fc0570cca56ba0eac13d087d065e132827d09d2030409e813f08760c2438840c19f120af47bf40bf800210fc05f843680a30164028845a817f0a4414c83092cd9014602c807b087e0004028865d25f2003402186d3017e1e6c3ca800f006a4bfc02c82070182091c0ea417b9fa23ccc0ce902a817f172c26285290e2202fc0a340c18cba4be40098227083a27a4416817b018214fc18785da8183194439c4051a5a600041e880c100a253ec297809b2b825e540a340c187a25c0c060418580620f32060d2d3030a10dc15282c5050e016420e843f02f60d8c10980010ee20f4412e822702265a6412a881b0e2a030414a821f09ae1514b6782c321a503060cb83290182184c428890b0e4d0b16224844b00e214a4a5a42a587a24b4c000829701265ba20bcc44b02f10a5690e90310586472a0cbc29505720b3c8f88f83032e47b214ac295056e408c7988197203d0a5679c905120aa065e245863d05061a0c07dc29d065103063af80c105720b3c8f840c1abda0adc81140b19e724164212901280770a2405840018182000421f82130112081cb3e822726d6016401a811326224be4535952f270e0974347869d0d3e002c0078013009a0b640cb881b09fe16bc07d8363052a087c01d82c31fa240ac4d28f33033a1d845dd403ba4163e24869921f0076487214ad387083a0cfcaa0834506524b5c167884d23be3e0c86591a102a6476207dc53f028e1c6419882e50b06042423d400180b2000422d40b18ce65daa001c47f062100060608059006a1074089843f042604cc09e80891a964dac2b981010da61c0c22a82950002000c15e82c90b46067c8418f7f09da015416b800d003a11e46e2400384f6000c8ab917920f63d9c35680b109da015415280fb07921fe460f8b4311c60de43e74295852a45bc8ca915d231e3dac83e827f00aa02c4276832901f61fdc42a429584de0a5415a92251f12421c02a802f04f202c427682c501f50a568e38f83210a09cc02a802f065221443f2808108fa1224a4f91ec800304047668295057a000416485a3033e420c7bf84ed00aa00bc13c82d701560b74324864b23aa472c3ca879b11dd0b7611b88310fe603ea16bc279005e0c8407490c7009606748e5807d0c963afa162c7f50ff24b8446982370c261854373429588aa09ec001915722f241ec7b386ad016213b402a82a501f60e4c3fa87f922d6242c46986e90dce1f0c33086130c3218dc393871b22f5000e15b91691eca41e413f805509da0ca4428884d0fca1fcc07d80ab00060c8403e819d216d09ee0cf82b722e509be8f782b5243d08be87d9111056a447a0f5c4490896140c03840c18182071e0a0843e838b0224080d4f30202071415b82d122cd07168bb82c522ad0406a79958105ae5b5a060c70900b201ee16c808880b7016c03d902b05a2412a03dc2db059e485202dd20b20860b4c92c405980b201ec06093a500b610fa060c07b2d32016401a80070426081c21b83dd0182001caa040d38892112c03885290389030614d8d331b1632646e98c0f1b361dfc1e48ad880b70214699405980b201ec20a4059818217bc02d85e3020201ec01a843f2d32081caa0841d02f60a6c5b98b8500b22dd43bf83c9045d030606987a90182550417340c1aa82034c3d4843f00f61b1402d8101083a4b7cb7b80c10a5e14a41e7817b16fe2decc558b7c818301ec96f87a92dee03044f4843f040e005401a801d032e02f4010800d0f4e08ac20e97cd2e5e071c04d95dd0da61b5c40d88f908f614fc27f92f90ad24aea0e3c7a90dae08fc052814f103614fc27f85690bb5053e37b868d0e21034e03d822b0f121e143c397c7002a003400e8021016e034c40d814f0e121a5434780a52f99053e069843f0f0a1b5c1ab81010e22050c21b82fb052e09bc5aa40d380f61e24be380b700421e1c3c287830202034c0a5c2a70e15034e1e8822b0af2299c881955280b7040459e805b0f0e1b4c35e814b0e1614bc294867d16762cfc06983d10f521c942f780871681034e03d819080b701ec02d8191087d016e0a786d70d8a00d40808b3900f65a645a38745167a259459a822b000e081c598818707e21f0c5a289f91682161c069805b0e5a299c288836b167d053e080807b167a259459a814b0a5e14a459d8b3f038e053c003833d07a2440c36f870b0af615e20a7c07b0296071c080852f2d322594115815d002a003405e8145014a10fc0a784ae838f2b7c05b815dad3a0ac20a5c07b0e1e0c140ae8149029602dc16e415d800e15aa080c22b006a164c0ae827b05de081cacc85dd0dae1b4cb4c81010e4a0ed40f5899f2a6231449b6854d0a2a312c29481c683d700d403d815d04f60bbc10385dd02020ed439286d32d321b5cacc8593083a1784202817b090207ac14a860311aa4b34a5d9541185d0a5628d851118925e9c62d41eb8d8a164c1f887450f8607ac62f805b0a36144462397a718b107ae3e185e10da61b5c2c9822b01a6269c9b6854d0c1e146c2e0877081a71d141f886d30dae1b14115805b0a1a146c06997a713364db40e3c33b0f4e17140e2856d0ee5071637e850281a701c4275894a80b7) (ReplayFast.packedGroup 6 0x532242c001173e393c65a8dbb27de52a49588e0d1c9614441c7446b8316625a222c1c3078e077a20bc3cb01110ff6250949287e700046d341898312380a104c209310d0fb612f918e83db1eac44f4001981a3cfc0f6980b000107b66cc8c971b76065c57c80012d3207b428f80352c2a0ff42f484d71b12061c1f584bb2662163c9408db10fba370a0f6d6151b9506e6a87948729c904a625a84b71cee14a4b71400183da06e409480011e7e30a2000c12917a6000457c8dbb03da2b8c621851d168201dcb4c83ed18c2317ca50882926de00d4a338c1c87db2be45a08c4300ee16942578c550a4e5574bf3816a82533cfc09443578016628a19dc0cd0bd212dcbd783f2825304a40f681b984166022094c1ed0bda36ec1fe8ae300022be4066812912f625f45cb8b4d174614742428bb10a4e06e46b9412980022be40f68ae3082e04a46558e271c2e149c2cb80772b9e38b425480351bb504a620b8dbb00022be406681ed15c617b409489c5138e332465c85271ae614740dcc007037224e436d833b26d61c4a0dcc08901ce0fb2094c41700022be40f68ae30252573c2868527097a3972094c1ed0002105cb4c818115f22b8c2f68dbb0bd204a472e8e671cca149ca50873d30ca209c2b68849037211ac2ea8444825307b400084172d322be46dd80cd15c60ff42f4851d00ee128ca50882710562124400854f08d604a41e1808901da24e42ea95552e6639e41ab8dfa894707b4300841d1cf61f342938929119a1bf40b586e9314a41a220bc00103da2b8c1fe8dbb082e32ac2428e16882f36ec0008af903da0ff420b8c96890b2be407a91272a1e0f0c4598437105e57c220bc5ed0bd2105c893877b07921116c5c8088887b144c4ab43fd837a070c65543d587aa116a0f6cf3f181a36640f68b7e87db0f2482941ed9b9611146dd8485271a0dac0008af90a3e609c0f68d8911aa02240468dcf12421b6c672877f07da1d1434e892a86d70dac1fe843c890b372c2c98dbb006a325c27483dd090a0faca078e06890317142ea87a6888b11143b68480888b128c6dd8dcb088a4e34a0783dd16fe13a664b81810976147c0cb8af889cf070cbc944db950e146c2888e6528de39e20dcc1c90efe0fbc0dc44bd8b4a370c257c1810b2e17dc2378c86895b03d423785172a0912a61bc8357253a38bcba48e26825f0764455812e890b0fb41f78ca289035a646304477807e0282235c1c316e1116e200843688ab2eec3e48b9e831306246f244458c02135a21ec007086d10162858070879b10143e383cc880b39443e18e5287270e4c6e743cfa6da160a1e6ce530f923a121dac0cb03b10e4e3e38da686d70ff421e43638abe4e221adc51708d50d5eab69466868b032c7e5433fafa221ca198c0c30bb50c3e9e789c12dce5e3a178c90917010bbe12f91ae85cb55f41788cda85b31bd423b42d780865bca164c04930190b166028b771b4636a46d08da702ca299215fc8f907a1091e1238d1e857b6134152d8b5316636a214aca0723ca2fcc15f918684f70a543e18e471c7e09ec72842959c82394c724827b8a365432137d78b1a05091e3e487c51a410306274825f04c60302109c1cd01b1081e103821305920b2c82d4213ac4e489a103d19722f60b3c80741cd9936061c6088db51ba2326c2c784ba833f067c0e682bd04dd073613d918e832f00046a9805987b21052000c05900021b6c1ec82f72ac60f4406f96e7000201641ec86db05ee558c1e8865d044e065c291813302f21ffcc5c85ef2f52050438786df040e084c39280c7006a25ac34f86fd06b607341238dcb1b6236ec19e8dc2848f0a54ace940b1816303c60488a5180d07363ae81cd048e0a565c08b7b16f222945be424786f256746c28d830192361a0e6cd8906f22dfa0cbd6b700030224042800080a31b5cb1b936d009e1534a7d400180a200040bac049017f5ba4ab383d0800305d40cb80350002014405f8247054a1c440e6829511bd0a960a090f6848f01440e3819702ea000402880bf011207347b3805902021b5c3629165018e1c4412390f70426352c22a86fd2d0e13fcb4584ad1a0e343468494051a15073609e90f6832f05d4000805900a202248b2841d02260b640cb813d027e04c421d871120f20c24278826b0549065e16c8059000202248b28175083a044c7b282d70002016401a8051017e02248b282d902ea3d9414181010dae065c278806b038e1c442778309095a503c0e682c522bd0b6602c800100a200d405f808922ca040436b8175032e107408982b703aa3dac14182d709e20b6416ec14121f50b660358711061213bca0781cd231612b4162cd0f058a33ba16bc283102e221a152c8172ca9065e23e949f032e0adc8c684870916463c09f8f6a832f4584243848b033e04fc7b2417580b20004028808902021b5c8b2819705920ad40ba847d293e47b4243848b033e04fc7c14175806a000402880bf0112065c15a82c900b2459408082a50a5e1c440ba84e900d60c2421d813d09de12b20bac2770c7e044c0ba88eb261e595484281311f0600bc10f42a58002016401a8051017e02248b2819704ee0ad4164863f02021b5c089949f23da00f4152871105ae13a410f81751f0623ac098930f2caa421216bccef0612503c0e691eb1a1e0b161f88c6c854b0504888419780a2)))) (q (q (ReplayFast.packedGroup 6 0x17b4571893f0bfe16bc20e81650012014c3a781950cb600643928971117a208c42f8d95038203340ec87df30f2364a0e0cb0930f22b1a00cc07127921dbc34987090f4617443ff801909f9014e2d780532b9e149c57181c102aa0fcc45e882310be35fa1f9c16507e64374ab484b71bd10556c6281548383573c293850d0b4a2b8c0e08d850306631470a91251c3d070658098c51615014e57180530cb60d44265405382ca2b8c02984cd019a070440e86a103b107060b285b280a73894c628df880130594ae7850d0bda2b8c49f85ff0a861e2427a81cf082e039c044817700a6002420493b10cb6070406a8e971fae14043db8fde83832bd4bdc80cb025e01dc03a8d068013022407384170f1205942f685e70382002430881d91d2e207440f85db1172229c25a836d92e2535426f41c182ca2bd435580cb063a04bc03b8de680a7150c0bb893f09ea02240738417039e1e240b295cf0a4e01c42f68ae30b4a17fc0e08ae10e9e0654204865b1d2e118cbbf80a72d9a0bac029836d066a043227dc51d00f2585a265c4cb1c490d4e4f981d886a336dcc3c8cea82ab17d42c6853513de060c27d83710e8a0f9c2bd880f10224dbc45f84430c8e2174490868930060d4c0aa83508c2303549f345b3a6de22e427d90dd1bdd13365828611164507060b285e703822b840ec881d26de22e427d86cf130507066a38d610c2235aa02ec5af00ba13343e381c1170113365c281c183821f1c0e0845708e31a84238874f02ca525c2a684c7099629946db44cb9a262b9c72d44c79c4a299470e44718e4a24140e18d9e88af16342f386a108ae070cc628549120a37e422787252fbe37ba22bc1651bc21c0471241c1883a070422b84550c82115c2a1817708e21b6c3a7858d02ca179c20e854d292e16cc33595690a92132c26384cd089a42c48798fdd02820872335ce1930f233d2238c4550e9e05942f3808908e2207445c89710e4a1534a4b85b321ba36ca320c725120a06ec32445b39c42395c5738d1088e34d2c0ec80d51c41115e22a8d8b318a002471041c19c66070c1e398c5120a3824392874f0c8101762d7867500ba06fe3e38b8080bb16bc33a87c7039e107432485af0cea01741e581fd1a6501766de8d8b001316340b285f50bce14d44f7818309f60dc43a283e70c2215ec40788110f4a2304221864708ae2174490884906a2600c1a981dd0b661c5c02e866b038206fc3dc800911961b842384675970a073c20e86490db112c634d85a90a9a12c4388872d0cea2d82380c18309f60dc42bd94ab1022134cafe46d99b1e10744f787252796181a320c54d292e1902355c7890bda27bc3558725313d055633581548d9f37e42278dee8d87363c35fcd311b811aae0b284fb268e0ed2350c3c71b3d19ee33d8bc08847280421181bd0bce077440e936f0b1a201c21393f28d232d4c6638611197d1a0e044867f9ade209a19fc407067d19ee66b979b1c6519bec398c928cc31624aed43338342048c0ed41558e2e16342fa85e70a6a1ad4393877d120e1ee43f086ab0666055446343b5882e0ed40444651821e11aa07ecb050dba2b0a011c18b0b5a4ccc0119823020a03f2324c413278519067198bc11cd62b9c69046279eae437219fc18f0e9e0cfa30ec7450bea54540c392c889f7163427d461183060dc44974607839e103421045af95ca16bca548d8c8b5f181c57293ef0c222bf42d79891193628b430ccd311b7d18462d7988d0c0f181c572942f1ba2326c57e81bd27de28b42dc8dbe8c1f0f5cac74607a85e2b9464d81bd0c0e1e0c9f78d9d07c252a4a0e8d8d1b8e280c6df460795ca37422eec69f2e89172e71491271c45171e37c93b88b8306f436e87ed10fd16fe2c49756895f0c6425745b98a3e0334b5244db89b650f22dbc8e50d9116bea548ae5170616dca1793ef15ca35ec1e085b9225616ba2dccae507860f1c6ef83712a324d622dbc783294e2b945c1841d15ca150c0bb980502ca429ca1782188b5f329469d8cae8b47235c6b2457b8bce4f047cc89828af305945c145738b8a1b0a2b5c7c10f7e1604c15456998d22b146708ce30677144c19d455f807e612c07145478c7a631a291c5c700e207e228acd851b0e449c57645039f36496492992551126422a279c2f305920bda277c4ef226113c6179971105ed071617981c489df10c488f44eb8a8605dc0b290a70862428a274c54302ee107410c8b4b02ca429c1b88c8a89b71be403844d7a8c217b439887a2897b1c040389334895f0dbc21944a986de339a251cc991b3612860de85e703ba5dd47b7448582be359a22ac3c71b350fce2f38b871bae113c4c1434d8db21a5c389412982520d34000942f264d0d366e683f30f8a373a0a6c4e70a3a2af2094c0010252053409480011c2104a6a178001025238440a6c14d0f8a0f34741414d9d021f1c742412980021bec0948af9029a4fbca548455069a3a0466983c11b76147c1c7434d8f922a0c5408cd11c560d34a1a807500ee4e2c68e96b51cc5115622a8bb8829b04a457c8001173e393c65a8dbb0a3e4d8c1c741298002086424293ef295204a45dd8a851d02334c1e08dbb09b60e3a094d3ef295206244af86fb0f922a045dc8cd11c561b741a694352562209c415806f271636ec73b884911621c3c2f48129088a14bc0638e6308de) (q (ReplayFast.packedGroup 6 0x189a004c009025e05fc03281bf02aa18342f38535083a06d42fa808315c6114c293803308c60f1c3bf82090a9e206440e92cd10d60d4443d88b9044a0e6c6668a7d1cbe12e44dc90dd126607a438b816702c603c442d4209801236fa019c1bf083a05fc0aa860d08a6149c57181b5001204bc0328b2112b225745868b2b164e2b043bf803282ff06fc9e88155837e1074216800902aa0854097820904ae24ec5508b99175a2ed41e3912682ab0d9c2fa842d025e06fc00485e70a6a05545508b99175a070c1e3877f0a9e206443d8351096a106c5da41558bce16340aa846303861dfc1f1885f0a922064221886b044a05fa231c12f001236721b3c42d025e06fc00485af1c6a2f0c5978dc113f60d9a216c12f037e4d441048009085900ce1e385e70a6a0d44019881909cd08261048009139e27345a88caf318a05feab483e30efe070c1e3885f103221ac1ce86af120a0e6c38b881d117224842f3858d0a92191c2fa87270d6a241c3a187e10f7260e4333817f30c5082600485af1c6a2f0cbcd8cd8825f06fc004812f0b4e1f5c30684f530ca0224286852715fa326c1de8dc6825f06fc00484f515c6105c044820915fa2e0c2bc8db5258a1aac18e80cb04ae04bc6c68c9b0a2e58ec6e34209837e00241048c9b085b095c5c144238b12143c4fe441b821e5cca1d0c3e707c6377a1b3cae31cd90d462f994ee837f06d43e380091ba106d600485af1ba9020e1f183e9195d01960de81c3195d008e2189250801300240118351010606fcc2985f90b5a2b8cae7852708361d3c1b4818f28260e241b78d4f0cfa1a4c38387090e4a13941e384a102be06d403285830742250458e82fb06cd106e57181bd0bce102415984f508360f1c6c98d971afe3564577441b8a2a06f42f385350e8a1b740c388271092077c20780cd15de250c4a38af315ee1dfc019440f9b5e2bd43308db88813022420b8515037a1b742e0882730b62bd21b7d5cf28261c242f683690a4e01c40ad87870f52196cc2984f5085a0e9c04480e7066b5b340a841bfb0a6150c4db89b5157e324c0668ae32b9e17b4648866f0a1a149c2c48c952a161c94a73408386a2008c00485af066a1f1c22a8083037a17d42d685e71b361dfc0df874f031e504c1c493190cfa1c946d984a302be06d403784231b7906fe6cd877f08aa0fa420e841b1b161b740c3883506922b64414815f0dbe0a6c9b981bf08c61024c01433586a2002401187c701060fa42f38543083a288451184690e9e504c1c4815b263219f4392842d1b660cd4439821b1b7a26e404388b51b8a4b3429486ef097e0dbc20744699446288404183e9037a179c6c586dd104e4b34424868910fa11a41e58d331b7a1b6c30787250e621cb44dc8db308e31a6cc0044699b16179c20e81dd03be057c06381bf19ce12bc69984578db61d02216c18f0e9e101c1b34427819640b2204c24506210fce28d93fa86a3008c00485af06a20fccc2984650cb60e24a0987250cfa2bfc6db8ceb28a237021a8c4090d420d44c298aff0d863272211c5e70a6a113c4dc9475116a22f443d88230992077a204c7890bce0fccc2995cf0bda13d40738089082e2b8464e81bd03be206496686dd1b1e1d3c0c794130cb61c2497787a902a20e8e1d183a706cd0fce2f383510e9e0e2498c87251ba636dc6e089b9256661ea1a8cdd3193a161c6c78a2914560f940c3815b09761b4c3788f5885e31c243c541bf8e8e16b4c44821b2665040e3a687490da9009e0818026804700242d7802306a20bc420e8ad1037d0d465c282f185e21074568979b06a21f1c6cd435185e25e6c0b2841d15a219ec22b874f2632131a178c41d15a20bc41a8841d15a2086427542f1883a2b445a982f108e219ea178ccb116a663146534023801216bc20e802315a20fcc1f48a0105e10fce20e8ad101050d463e38b4e81071f1c64c40238106008c3a79319170a0d446e040238812008c30084e88107150c20e869d292e05dc40a872507e61d3c23490a7084e10b485590a907ae0e8c521808301110fce1f98409970a4d146c743f396a627bc653436f81da141a12bc1650845008e66b8ca708ca1a42004c5af004600220e0c0cd06a5017633184431191008e02e802302264f441f9825706de1f1c1b785e70382118c22a8ce71b360c7c0e18a31019a36f212bc3f3031616b43a7841307124c6412b436f9ba612a43508ceb1b1e0c7c1b784088953367c1ef8d8e80bb017401144638952362a204c41d11ba1434290851f0d7621e202ec1cf0f12044c02e41c187ce0f8c6ee4023804607049e887c715f50fce34e94e1292e3da42be87490e623eec156c47f0896557c038429f81aa2c9202ec41d081a07f4328822d00e2056c7dd86250da60ab414f931100ba039c163c427058d070657f80238a8608040828179004501760ad8fbb0c4a1b4c156931101ce0a52029c31f09f500262d7805d127e00240e095cf0a4e2b8c5bd8a99019a014c2fa85e70a6a2dd45be81c30efe55ac22241c1ab9e149c28685a50bda2b8c49f85ff0bce13d40448a9303821d3c0ca93b1003203b43928b7b15320c7409587fd0d1226e45bc41c181122a4c20b8b7b1532014c5bc85e70b12113c454888516e62df41f384af2a1622645aa40538bce150c5d48baf176e20542c4855280130174ae785270b4a) (ReplayFast.packedGroup 6 0x13c2a7881f114e0c7c954844d0aa2173c4f8974b1b3a4b141f18f3a863f013c6e342c7809e2bf2116ce1b01da05149c9888e83bb043c37e85270afd06261638189065e077415780270b3617ac30485270a1a013c27a80892ea6371a0eec1bd080e009c2cd85eb0c12149c03894a9009e2c9c4ad8b2f165617a41f482af09ea1e243c880e7011257cc7fb974f2d0e3abc40c905f0f5e0d420c4c0270b3617ac3048527273252a420e82c728a608540278065055e08b41b381dd16d60c7c72c8e6f070e062218fc77f07c2013c893854f1cbe206440f92cd10d6248440097e925ba0e74076856505361ee436f831f09f60e4a18fc31f07270c4c1288d1883bb009c2cd85eb0c12149c9cc94a9009e2c9c5978b2b0bd21dfc1cd881903ba0e1e0af89171acd0d9e66289cd139e2b0466c8cbd199a17a42a785f50efe12dc40c881f087a21ec9f088a70dc61b8429b8539028a1144c4c432f809e326a116c22d16190b1e27c8026855f009c027841709ea28b2116c5cb195d009e013822c8313539407a851708de209c415884911624d2c2d884f6804f0e4c0278009083a178c01381891c5a2be46dd83c70386147c2a783cd1032212496688d70c06157496e942f19a50626027841d057a50bc0c441cd9aee153a0c4c32f083a009c10d85a1070e50d42c08813072606240278a2d144d06260278393083a0624a54804f072628b43e3804f0726019420e802704360cbc66c8b2f27560f8402782af0aba220c73a4189949a293c1b38188804f013c01394a90f8e37520c4c7c71c69009e02787c71baa106c0c483bf0726013c1e085ef065e168420e895f0df650d42cc857d0eaa1d440e68a3b2dba4e2c9cd8b6525860f6cac9852f05564c84163878d2f06130c0b78026839b0e4c958895f009e0cbc51685ef0b42178c41a815f26aa28946e38dbf2586144429781cc8837013c1df8c9a8833013c6ce43bf809e0cbc20e844105790626197804f001210745438a851b7606241df8cd30f8e1b7474292cd0df650d495888d5271639e43878d650a5e163c73243bf88820f321cdd2cd06a2158496e42c7ab964f3c17a4295858e0a521c9c393009e4fbc6ea4145896e05121c9c7c704590cbe1978387809e0dbe20e82bc80a71d143bf885d10d624841aa839d00a61ee2156c6290c660ab2197d4a9065d0d9e3ab93410de61bb43c193e321ea5dec1b2432f865e50bc9b1836686d30f5c0444367809e4fbc516804f1706013c20e8c9b2b224b3443e929108650cbe11685fd0012013c0948429085e50bc197838b06d217bc3c19435222e15bc1b38b8f16a22a846988bac86d308b4004804f0252257ca1a856f17060d9e2f785e31936201c1c7815f0a1a4d5451292c2865f013c9f78d9c85d7106437d81050ad508b60278dd0844b11242258404815310643de40518e6650042f7937d0f1201443d14053848a0a6cbd1404f801202a402786c10f1e614c2d285f915f208945b783692d46504c2328d4f0d2608b402983c3082e0b8e3ff893880a706f46dd854f224e207c40095cf0a4e34540298e5c845b1e3c11284650b4a2dbc6dd985315f203342f48c6f19720c7c27d87fd109211141b78caa844b08943c78c97045a0f1c20b84f51b3108b6c298af9037a36ec499912717fa37ea112c78f30a62be46dd82e3044a08b2171c3c3082e17b4b8b8dce845b2b9466a42259a62449c70397491bf506963998388809f02a4112859f0bde1ccca00963726fa4f24223804f045a1d3c1c481690a9a53ec0d2422d845a178c17187c7315a50040af8d8f145220d41e189f885c708b4c5682e30f8e274a171d637088e34e2116c22d2802057c5108d8b13f20f0c41a85e91b7908b6b1b8447139234e2112c0091b961074572839284130f9441e41b580e214a40f541698b3e1cd4bf141458a1e5192054c009028a05a405493d10cbd02a657c95cf27a217b42d285ff015208249cc85271b760334112874f032a22ec20981b500322a7c053977f0e621cb423f8dcf1b320f8c79d8fa31d2a0b8c1758310844b2be46dd80cd0bd217b49cc8d99088a20749b78b7f1b120dc40c193971b6108260548af92b9e4f442f685a50bfe073c3c4840d03fa08b4044831d019608243a781952c7622ec26b93990032039c6e78a9f014e1cb4817847f0f6e3d02104caf903fa0224065831d081a02a40738dcf205e0f9c6c441f7840a514a0b4c00902d21f1c6a28dcb144234e20dfc73108e905fe0e7840d045a0e1a0b4c145001205fc0df98ad0cbe07dc2f1940102be2bfc104934b1092235c47987330b3e4f242f7937d2c6e111ca008a291b6e014422f8168841358dc2238a5129f107de0df98ad0cbe58dc2238a8d29f107a6b1b844728021ccc2f7937d00a2187a0dfc0a91b9d05fe0a28009039e05fc3c481bf07860efc4fc41bf837e50042ff853b0f12073c2f785db096a58dc226815f03d207dc066928d291e07620fbc37b30fa29e40aa41e986f661f44b08154837f0decc3e8a8d02a905fec3e8dce828b24fc0a2800902fe1ccc32f8201020a07dc9f885d912a506d61e38d9882ff1f1c6e541458bfe00240548dcf0a7617bc39994010cbe080408281f70bb2254c3d387a301320cbc0a24155a8021ccc2f7853b0bfe073c3c487a30d660142097c50500e103c610081f681071e24c5740338bce))) (q (ReplayFast.packedGroup 6 0x95c64c43b580724fbc6e9425780121f1412b429f9f1204548434257855e50bc104c0391ba507de3568057039b19a412688430dc90536065829e81fb0dcc6c5405380121f245c0803980121f1401c804f00a617b407e98290252095c0f1841d264e2e1207ec0090f8a03f2095c5e70bd236ea085c52708a503f607e810b29522b8cba494350e76002401c8af90b1614d402985f715da2bcc57b86dd030e5632085caff01fb042ca5480fd00a6078c20e86a108a6149c219410b81fa014c0de81e30072107408584530a1a04ac0448417063a0ef40c48ae3264e50d429385a70b0237646f88dfb1bd2053448785be831300241b982088257014c0f1841d0216114c07e812b1afe0f1c293842c82571e0c029812b1a620f0c49c412b80a6061c36e80090e7e078c20e845300722b8c293840f1b75042e07e80531b1e1a8435f40fd821603f49f18afe81fb00e40858af90bce03f42d3805330ca13d42938408821703f42d3986502164f8c02984f50a4e370420b8188821703f42d398650a1a014c01c84f50a4e022420483bd0bce370a07ec41d00a6078c10a8039009e04a43c481bd0bda0ff49c8856f04ae2e145bc8d7316fa12b454c405380be014a077c1650065014e029853130ca15bca1a805326a23272029c0ef01fa4f4455f80ef00a60f1c0e180fd27a200e45719749192a19bc0e68c9280a703bc02985ed03ee03f63c1841d282e4c9a077c0ef021603bc029803901fa179c2d38ae327a261946e08cb1197e149c066844f199e35dc22240ef80a600e4027812901de2c3c551816503860f1c5718b2300662ca2077c0530072013c09485e700122b8c6db8d9f0d422e1440a81c301dd042e9e88ac281fb4f4466a4053a7de014c3eb8c9c80a7014c9f78ae309ea00245c28aff102a5f146db83b500ee508a029c039009e04a401c93d127de335201cc0090f8a2b8c2f5859b08320024029982903c603f457f8af3128a25243c1810b0b2a43d4965895315da00e43ce87250e5e1cfc36e9801025620a207ec41900a603f420d83c7085e078cb98810b086706246e0442f80a603f420d83c70d860024b9894350e7610b469886dd030e36bc8838db8885b36148938d868837367c5068a0b2e6243d46cb8d950786449a029cae301fa10642cd85eb0012013c0fb83c703864f4464e89b5136e32443c190f50b2a042c96589530f3a324c02995e10e4a1cbcc00867d0ed260a448997b5157d07de9ce8c8c82171e0c085412b918a506207ec0090f8a166c2f586090a1a1e249658419305207dc9cc973109ea254c044872f01fa4f8c6e08ae115fe143418e8c9d037a0ef4bb88a7f1cc2207c23f8801281204ac4928d1a81fb13d404481f7083610b40de93ef165219fc07e442d83ee4fbc561441b89ea105c044973108360ef42168d311b7110b69f78e00883707dc9f78c9c83ef07dc20cc00908321074885841b279a1f14be2441b80125cfc20cc41d221650bc20e910b0c16106400487c515fd106620e859b272217ac885860b273200241f187c51b8203348158429208a07cc7e2811b1e6e0f9e4f8898087c7166c2f595cb01c6173c49a43e18a2627da0abc2d302ad0f7e0de8954878319a437343bf80722bc21d0c1eb08f10e7628997ae855b1124156419187b206421cdc4d913b10e4e3a48874870f04c442b43678bce260a197c03112fd0c7e0008c3685e7012ca1c42c78a4a25a2157c7c90011013e3ad804e852b536437686f3200e01c447c41f58bf607d20a9c26d02a508b631f964c841f17ac2cd82f905e602dcba541ddae7e44c20c4d1271b910566945974a821741ccba4859b0bd617e429d93e32d425c74379847b00160054b7d81592571017e3e2800880a70dcc645403986e62bb2013d387112d0026004804f004e00e409485a72722014c1e3841709ea38b2029c0390012013c013805f1b76381409486010a82083c6988af880730624013973100e2501c29882af15c600e4286945300be013c20e8d8d03ba08144f592910152042c20c81c31b7e2e0c6ea854f03060c7c40c81f300a50776027805f055e06246c6804f0c32326a0ddc18726ea1b720c4c027280e14c41634039804e501c286945300be013c0c48039040a5cc415784f5011206ec0ee8d31193507760278cc5077a39ba0ddcdf7194a449c6ff40398f120624089802728a617ac2cd853b00be17e4027841d042a4a440e785db2e6213d406180892bee00e44cb4189809e009ca29805f0312083c3eb8b03158213d40de86dd0d062c9a0c4c04f004e501c9f7878928a617ac2cd805f0bf21074948818916062cbc10a84f507ce103404495f71fee41120c4c531004d042e1ef83a11c69017e004804f0216009ca548e850252107402f81e3037a0fa43068af91b76114c066850d0a4e39e489380f5085e4b3a02fc009009e042c0138129150a2a1c02f8cd28217009c0c49443082617ac2cd853b0bf207740dd81cf2762042cba584f50f12022401c85db0186131436982948377009c027818903ee104ca549443032a36fc013859b0bd618249cc804f058e375406685e9004e27ac157850d03ba01c402781bb17322e9c5da81c30efe0f8c22284dd10321cdc397886b27c25a1c1ce8145053603b418a41bb819a009c0ee804f063e06ec0e181ff045a38a218fc0cd0bd20abc01385eb0b36) (q (ReplayFast.packedGroup 6 0x4e349668aaf155a52ec55244c3860212fa12cc12120b2415c12c9012897f12bc79c81171e8d12e605a802d0d3e4bcc17b84310d1e194c33e8227186630c44cc8ab118761d843ff87a90bde0c7c22794110242414217bd0431f365b0c0908ab480f70bdc03d44b3b1163ce2257c11b02423f1a011c429004502d638580b518fe00b205ac70b016a00b4b16802d00921c3c09a980d05120c4a05ac02d00925cdc05a84ad81c602cc1894283850609a48dc44a39eee11d61338f9a865b09fc8d742a98a4a01c434a42319f063eb47bb832310a2213442092ed305d04367d68f9b1eee08c47ca40b5805a012423a80e701c602d400a801d004202cc250825d005a089c33986531dc6043415483fb065a13bc171821a865b2ac45e684a30e1e3d1c7ae89bd065912a608d8f5c894709fcbd944a189423ea413f925689430a0c1408f9a88eb00b4024973701c6005405984750e160c5477183fb049e0bba23ac02d05121c2a231cf831f5625dc7a342ef9f36422c92c877523bd09e68f88fa924ee1dd484a402d805a0bbc3c582430f161164016c2ef22de00b47c4827924150bbe016878b08c611d4177915108f3099c8c142ef84e60bba23ac70b07fa1c3a234c4691ed60a0c8c8446984ee09d47d44463805a118c7b5827f2305118e016827504e63e6a22ac5d304ea097c7bb4243827a447a016c70f0f1600b41218f89007e10ac05b84548487090c3874459807e111222bc7592365090e016842b0f1602dc1218fad007e115609f80e2848700b43c58243028204fc7ae4243805a10ac3c580b704860acc0718029007e012c7b58fab07521a9c322861a84870224121803f059b3dac1668faa88a3198c33491b8853b198c3b284310d020a74191443da36a08d4419884f064610c48d7443b8d4e186a202c449080900b6385878b005a1c3a219d2732326049c017808108fa1224468926c885f134490e441b824e046c84943b782664422150c133087d05b6179807d054100b6016816d05421192190c66913ca598216ec22b09665f1a150c46901120b3416e42598d4e0ef20b6c05705e60acc03e916f244a00bc1d48831261e595a03ec2b302da01f412c9099232a0edc01782a107510966212883f261e20cc4268391076e41f20b6d279232610940178859075101f6159807d231a465432186a7084a16dc41f407d856610ac01783a9106220cc987884f084a1d641809266805b00b4179845708ca10ac05b816d231a41f48c1803100f905b6044846308b1015622a9150805b0acc12c842d05e610ac05b843b05e602dc01783a9106e20e441d880d0fce23ec190921d210e488c912920b0c96015435384330d96038c02390d3033a00b4227816c8643106c21782fb08a10966215825905fa454212cc2b305e610ac01783a91066213c12c843d23490b7616e80e680fb015408d8431065221443f2807d033a0c8485e446981ce05048a1446595be447a231c02f0112046c166925924da10c4325832910a24b8411b4459a10e0b3484b4457826a039a22ad1a5059a46ea216d1a522a246ec83f842d072111468489087211e08d41508758888b579c2154441856610ac17e91a522a246ec1c88833109e10f63ac8301236510ee8b7918d230641f408d8031076e015442887e500fa067485e90fb008e05040714433828241d4217911e883700bc9369253243a42443228431083510be11a842d9066213c1db441b82360ba212cc2fd08550746326822b00c659d417e803f05ce074412c4419822e584220bc65d08fd0c9608f9641064a4c8cb1f43fd80c60a2c1fe440f8cb2089c2bb437d98a20df46194409893a4bca1fec03f027e59e21f2c4d10a950f2e018963d065d0f1e09a95e4877b109442183c0876f046c19243b5a61e08c21cdc03705a613641cd92e901b50e9e32b949e86ff0dd46d943559c8a393c2278e3c865b2ac407a8c34863317dc4618827115a5eb2157cfeb059643ea12bc03f296509162d080008413368c0eec44f1b4106ee00480cb01aa2c4a0dbc0e72205001e00392f682b30e9c49640c7a802369a054c4d924d5017e29d815880a70de4645404f838600ca01cc401041610ea004c05f082e02a401c80530332107406381e30432017c004804f083a0f6c0ee404fa7de013a0c4c2cb2305031e15783bc80bf017c054d4a9009f00e4027836e80bf002401c87c91b16014c0cc804f018e631409480090f92017c36d8053007200246e98a23144202a437d8bbd19321c2c39286dd0cfa16d2063c00900721f246cd93ef009e00e400487c90f8a014c1bf81991c66115cc3f81fd018e17bc66b84590251014e15780090f8a014a07ecf89243e122490e405380a6062410494a9079600e422a8039001203f46c58d33076e1cfc1f2832d0375062602983c704ae00e466b93ef1959014e1fe83b5077a08240298039001203f4204818927de362c01c8009009e107439f81870dba0f94510882926e60d54122895f281e1beca1a856f0b021d449c595930e1e1a5cc3b81b707b643d4c0c41b7812e0aac1898341036d062601c8d8b009e002401c80fd0e7e061c36e83e5031220a4673937306320d54044824504be09a437d94350db6564c387852f2642194c352814321f1102601c8afa876b0ed41fed4a904110ed61da8039077a362c01c84551a6200e46de43bd8072) (ReplayFast.packedGroup 6 0xf4401c802d15c610bc389853107fe08b214dc0492c5a039c07191c7056602cc354932f210d08b6910842b0f1645bc14d82ff060a60742af91a5210e48747c4848b045910be016803904fe17b43d487852446110c383936b0d72487c223842f133d0c3e2cd830e84ff09fc221802d099b1bdc37e86f10999137610c911e899b01c415f44178cda1a7426684d684c7098c7c4427f807200b413f84dd082e1bec1e88197187a135cb739711060a010c14fc29f2059137613f8039005a105c37e955507a2027439283ff0cfa1a7c14484ff0e36161490591a509730d1c900441784fe1324016427f805a1bec1b941bf823a421a01cc1bf00720f4439885ed0f521e14016844308fd00e60df85ed0f521e143c1827f07a200b43898ae30a62149c27584172c2a0ffc01c84b9178a2fa45f18bdf154e0d6c59944178e4a110c36f847f07fe1cdc25c841709b913ae0df827f0e2614c42f687a90f0a0f4401683ff053710ac3c582ff016e569414941bf87a2110c01681bf053513a6b328bdc89af135c1e844e78f1604fc14944e5935e1f1c4cc429b805a1bec13f83d1005a0dcc0cb8c3d013a132c18d808909e20bfc182840905be0a6a04ec6fd032e1c4c2998437087e100412b809d042d13262548436835f008407141ab835e06ac2c1427fa6d60f44221802d0df611fc3c2872d0f5217b413f819706e730e41b987c90f8e319a1b9cc630f8a319213fc44326d600b423f87850f5217b41e8872d0df630f413f83730995110e113822b08550dce26484b884ff00b4383827f054e10ac1468373086d09fe01686fb26d630e418e827f088610aa13fc6fd00e208ac181827e89bf19b4164980d00f6004c26644dd986230ec619831f2e2630d226bc42b09e24b4a266c22b0d7a0afa265cbe917ce2faa20dc41b01c5029600a800d0149131e11386fd00e21bc421b830300f65c443b884c70ee5132638382c918fe128a263c69326d912e6215878b05fe02dcad2845489530c0c21544a3849e131a221c43104ba008c92c91df06120c3435491af21160bbc997828d0cca495a20dc03f051d105e5f487c517d51026204825f04d64642204d15104ee46e21ffc227082d0f068a091092c2241d21c0d26b212258448da437da0a2045c8484373861a092a151c76525a90a6e151811705350a8e82a826b20250a6e84a826b20fd095eb428436849f049c09090528497106c7d3811f1e8d0886254907483ef095c14c40b5808659ea040c4d909aa4874204921e805b00b404092230e1e1c2c204921d016a40b426c8c08816b00b405a870b0d3a0b2206dc021036a038a05ac1f7010200b4387870b0812487405a9223241610fc06d902d09b22f84628838106ee2cf460c82112dc254c462741f7816a00b438586530e1e02049129223241608840fb85310a564bcc351921d0ce613648d2902d0abe3e2413680aa83ef02d4040920b04421c2c3879223005a036c81681f709b2127490e422186fa2f820fbc65325e64c8490e934109b230e46e087c518a1036e05a870b059200b205ac02d0e16194c387808124464894353822704ba1a3c34f828d05124bcc7c491a5243a088433484430c8602d421f843707ba036c816807b09b20a6c628899f03ee313c2f695c883ef1f0c62986c707fe4a8c9c688f51832309c5e886210f022b6206dc141015502d6040802d0e161a7c979921d051246941468f89241609743879225244602d429880ab205a13646288c3306e61f1460c94a918a502ae024962d01ce038c8e382b301560a8a05ad2f3243a1a9c05a902d09b2314461987c9189d02d6b1691c703ee1eb41908c3909c613bc0a08532813f5aa45478a5d0f8a2a2a040c09f0e1500ae0158080813f00b463f80b480c3018404f81ab087d02d61278197005a093c387852f25e614c429484b9022619f405a824b07a21ccc39280db0862128a125c02d0ca61a8c9908673268230e421883c081b7410c02d8f9b24b64964b6192530056036c32187f111f6092a25cc69f049e065c05a824f022600b414492f309720f061e08f9a897310c4387868f049e14a40da802d0ca619f411383d10ffe1ea439285ef094730cc6188c35010e0c7a1e0d04300b6496cb6191af005610943f780da84ff008c37f8c38849f09fc127849d0e1d096612c8f391f563eb42598fa51eee1a9c32183c111fe092a13fc02d25e6093e05a807b0972093c21b84c305f62a9c251827f09910bde56a8ad70f862b4a127c2f70d36093a133d1bf236a1514861424f805a4bcc25c80b500f6132c97984bf05fa093c13344cb89963ce47d58f9b1f4a10c426c8b1289971334218802305f6132217bc4b9005a02d403d82f70e1d0e6e25f82fd00e2135a17bc653044e0bdc03884cb08fa1274295839b097e0bf413384d78242404c821826908620c0437f826e87370e6c2188ab08737410c92c839b24a513365648b1304fe5b0a265c65325e61a8c3398267049e132413f8431159113268d796c304d22b32127c1212026410c134824e85ef194c271852525e61a8c339826704b22a9c13f82f684cf3ce47d58f771f363e94133843109b233ea25cc69d0971131e79c812501ad12e60168653016a01ec113870f0d3e1a3c97982f7097210dc26385270bda01c4ae444c78a1a130c55a8ab9156e1d9c2f087c30c062aec46a83f92746))))) (q (q (q (ReplayFast.packedGroup 6 0x3a0a9c6450e0e0bcc7d68fa5087608d203ec221223d00be1668f88805308d47d2400f801e00bc389807d02a601f4017870b0052003c10f80a7307e16a4ad284c70f1501f613084fb005900be014800f04c2068c03e802e843f10dc2d684c70951068e014800f04c2110c016800900fa012a0a9c143087d01f60cb8c7f010d00a603e870b0df601f438582610052091a08dd223234a488490590870c7213aa043c4590f1501f6007826100fa1bec123819718fe135cad3878a80fb003c38784a509ee003c3878261048e065c27a8c7f032e56943c54029854e135a007c029001e110c2664039a4463e24910921d006318e42458031043d003e007871300521b7c1308443005a00241e8872500725d140cb852919f2277c1238d0319f633f487a971319fd00e6014800f04c200e47bb91b900fa021c56a8765235d021e8d2811b024241fc80980b30092038a03ed1a5005a0024215807d02360c1483f4039801e564c0438261001e00e401684fb05ee0f4421b9711098601ea043c02d04c200a426484fa81034c144434039a4463e24910863900ae482c3b295e280531c2c007c03904c200a40078707236e00b40048f77234a049c26f807c807309840078f77234a00a438391b7024e00e203ed1a5237601541ae9150807319b4383844307a24dac351807d032e054cb88803880fb2b4c49e82f728de2b3a014c00f234a3ddc1308029010e01f40cb808080fb00a40cb807c810f01540448441085901f600791bd0e1e46ec8d28f7704c200b400483d100fa0e7c8d790c3033a021c17b8a95268213dc2c092b6810f1a9c08d812120fe404c4b98e93236a0acc321932480fb46ec02a8bf722a100a61308443005a0024025800f04c2054c12380ab07a213dc2c08757235e0e7c95b898e801f0984007802909be10ac153802f805a00244ef84168053003c34d867d04c200b4004870f005214a40cb802e805300a4007826100fa0984040c70f0d360f44b88930d0a66138c12c8ac480fb488c1e89711205a020467040298e1e003c34d867d04c200b4004878b005214a40a0843f005f33e467d8cfd07a21ccc392808719fd00a6130802f0e1e1e2c179842b01ce579c014807d046e3eaa017c78b085602dc3878f8922de00bc0cd80df08c900be8b7842b005e1e2a025c9df034613f2007c04b001e194c130823104e21c1c0cb8039805a0024135930d007233ea138c2610e1e14bc990819701574d04123404b8096003c130802d001202ac383823109462b2442382f684630b2400740ab8156012c007865304c2110c0168009046201ec1388437060212bc20182f684e3277c1238ac909ee51bc1cd4231801e3a4c16f8049095902ae025800f04c200b40048fab1f3602ac38380d7046201ec25984a30a2e2b24192843706023d1a118c02d0012012474982b305be07ee191884d25da57a423140ab9f5a19a4055807b0966615c0fd8f4706960c047d140ab9d260acc16f82308097012c00780ab0e0e0b240e6c34f00f502ae9118261005a002438780ab205a02040cb8cfa815704d4b16831280973e240078261009602ac21b8707243e3e241869087023a1bec17b40ab8e0e0b24139404b80ae488c91286a70096486c055807b205a0c04843811505ee1eb40e6416d8f1605b4387419ba4461914912870f026a03a484382b30336596a025c6a70f6e0732017c02f244602dc07380e30566012c1d48bf7243a20e491288770e0e0cbc90f400f84c209c4007819704d7110c01680091a02277c123936b0f0633ec7a486a328de14bc67e851124e5003e130800f04e23eac1c184370f1610ac073826b2bcd0e0e3c5842b016e00b40048ac9024e038c07392730e0e01f2138c261001e054c138843686bb00bca20427184c2054c215878b032e579c014804b046e039c135c30300fb1e2c025807c846f3dac1668fa50c8a4a1c41d88fb0da21b2426886a71f4e1c1c7d641538856110c016800913be091c9b590f50f061bfc67d8cff1e921a8ca378cfd02a62b24297828082a7091c0048d010b72449c0e18c6b082233ca007c42b0f163e248b7920b005e09ac21b843f07a2488c8b78645005a002400795e702820a02007c02f001e011c869819d046e20c441b815310ce48041c1871b07626322135d2230c8a110c01680091a02277c12383d126d643d43c18cfb06ba3d2490e86a309a251bc90f8cfd0a5e1c1c5649225072e4f62134c27104d609a47d4432da34a0cb47bb428186061c3a130c26108ea11e47bb91a5235e0a0463f91b888f311d419691a488eb098429c826c84e700b400492231f12487c816812309aa2c4a136c26d04d211d2136cf8904da482a130c261234a454413991ae84c3098423c916e84c3098412f920a84c71154131916e8057015c01545418cba0f4229cc0432dce0f4229bd013208609b479c449f893e612a28bcfab09aa3ce228ad1a123be09b47c1450f9c9239143e18e468a0b1bd415f4501962e2c643e18b1489fb13a427dc00919bd13de9a0936b264113d6252984a891b24c43bb85a9014d121e243848c879f1a4c2d683ce89d71d9431d448d891a3e92243c48709123ea21a1d31902b6029a137d36b0685091e123826e845b00e4939822d20ad10be285853284ff142c48c8532845b134c9364039ae4e13542689050805b09fc2f687a90f0a) (ReplayFast.packedGroup 6 0x240078057007a01ec3c59013051a46e438591af060a1d9483f8117162e17740368e46807b00148dd91a5005a0024007825d007a46e431c82212c5a468415d86a9264900f602b803f000a46ec8d2802d0012003c12e828d0d2e1a7c8a880550c8a021c08982e908ce00f48da4087801e015c146808680af003c14b80051eee46ec8d2802d0012003c12e80570f16404c09082d30d3e0cac42788e5005601b626c92f32369015e00780051eee0a3c024805701660edc0714057800a46ec8d2800f04ba41fc3ba962d234100ae36686150da100a68c087a8800b00a40cb8029001e00143c5807b00560a340a5402b801e5ae4015870b000a01ec1538028807312fc14f402b800a01ec0158aa9005100ae007869f005200143c58437051a01ec016800904ba4bcc01584bf00720cac428884101120014007878b005210dc03d802d0012110c1408707044a0a34137931d021900e625f832910a2210418181748057488c7c4902d210e015c08a80390e0e14cc0459224800b003c12e802d001200ac036828d005210fc09e800480db00ac01f8029087e04f4222402b801e5ae4014802b03aa00a4015806d0e160274007406d801e0a3422c405b850210aa01cd223243e487407e83ca805700b4004800f04ba00ac38982932c5a016c08985dd026a4bcc01c832904f22144426884125da221c231405bac5a012407380e3056602cc11b40318b1e0e12017d6d90f7500ae007869f11a200a40168009088609741e886eb032e039c1599671051e0124b1680e3035e07ec21f8437016602e4137805702fa10049638a97042e0664a68802b0e0e10ba015c0d30a06092c195885110820372002c0e72c5a58e41598004805300b4007825d005201ec3c5802f02261774018875b0d3a25ac38592f30056050c09c911f0236016c93b90970a8e49b202dc2d3078100ae0898039060a00aa01bc63d0d0100c6017811300521e2c0168009001e0974018828d0e26050c09c964701be046c1e0800900b60b4c06a816d24ed00c6007806d052d00ae018800901e60e04195803710a2213c3f287d902a600ac2459277015a42520a9cfa908323d1a079c4b305a6035493b80f324d900c682a90571e7200c48284081902e0202036c00f005200bc2ee878b25e6073438381b500da01ec29480c3022600b4004844304ba0ca4428884102ea0224086c25d07a21bac137967102fa4b1c0868057084a054c93c4175810212cc169842524f1020679c842520b101b63c5802d0012110c911920b205a487426c850f07a209bc87a971d258e12e46f1402f8052003c017806d010102a60048b1515362be40b294c080db1e2c12e80a9292e1974385807b060a1af401680090886046c036936d12a2033452c406da632538403640a98e1601ec38983050151046e82a90571f8e587431c98c681531e2c01680092c8e037c054837d0236045c0669095211605b63b28e46823741547e3961d0a8d02a65898b172d861d9493b80a920a9037e911920b244240b4151921c810300bc118406d843a01ec38586bd0e2600b400484430a661a64282402f8052003c34e869f0f160a340368239005e1c1c016800908860974979853309c6020412c8951162a2c5c58987c304de5b0c58c971d077d02069118f8901024892017c78b005a002413984a307a2513c017406d801e00a43c5828d0d3e00b412e808900da1c1c0dd853320ae3ce482c808b89c60206353832080db1e2c146802d001209cc2519387005f08b45894029805a0024007825d00da044c2ee802f056600a416f92f301161c4c1e3813f007209e404096111e8d022e007806d0bba00bc01492f305be0acc089802d00120974146808b0e0e037c099911f06562144427884111ca046c8a1805702a7594c126411b9f563e0c7d280d70d52190c26886ca81bf01b4017802905be003c34e808b0e0e0a342ee92f30566044c0168009088609740bc83d104de1ea42f792c701a60bbc1958851109a2104976846300ae037612682490c26185c1a393252499034e9118f89210e471c90f921d11ce2224197408b8e1e04d4189402980da003c045806d005e0acc00785dd022600b4004825d11a2034c098813502360cac42892e1111a1f94014805708660e448c7832f2319034e036802f001e1774468842b01be03741598113005a0024221825d02f2034c04b813f027a1c3c35e824306562144970868f04ba09bc1b2817721d20ea487d40d38bba2344089802d00120974069870702360cac42892e10fca00a402b8433072241f48c7918d09a20c92014c0291ed5046e911916f1f12487c90e848907c9034e38780d302da3eac0a98f6a81a745bc0cd8f88805f05d4036800f005e022e2738712805f01b421580d3016e110c007868f0d2e0b040d1808b01120974017816d0235068e05b82dd0d7a0ac431b830307a21baca9f411b88ca1c3a036c02d0012003c12e81a3044208d415982df04c258e4002c11b06462144426884125da01b44739097212a59cc3328005049901b68f8806d21090986024802d001257a411bc04903f608dc040c08104f108de911829b0cca488211ac1a302ea0882118c297001d0886148800e8347068c007869d0d2e1a3c024844307a206bc3ff87a90bde1ce438c821fa86a0af20fdc1fb1f11068e04381a2837f06fc90f41a3851e)) (q (ReplayFast.packedGroup 6 0x68e021814081bf09a406f91a4833700140c2c6db03c1048690e84d3243d037e13482831eed02c609080df0242065c05841759faa41442a2905a829709b419640b180ae02c4021800502831b6c05f4037a0b2414482a84512c3a00da058c0b1052e0502058c14104ba05d4090841d000a015c146869f0e1205f436d92f30112052c1948851108230f4058814d95c23fdc3e1814c82973e24816921f13c248720a0c14b000a015c18981750242196436d8089047e002c006804302820bdc26583110802032c088902d09c606120a0c26925fa05048d04185a0b2404c80d8f390d5a0ef20bec4a31f1240b4091921e82970014384805702ea1b6c044967d02960bdc26584a3084d052e0a5808882eb001402b813985da039a090c00500ae089c0908139036a037209cc00500ae048418982270db64d04044938b00e2043c10d8ff28243015c00283130242044c0a9825d02ae05b414681390e2105b636d808906e604340048081a05a020480941578db60124a2f4153800a1b6c044865912ce08fc1238043021a14da0a5c26d0a2a14dc0a0c2b92349048600280570626048436d808906220504146814b0e210506188800500ae0c4c36d80890282052e1a08ff28283001409681358db602241b9810d001240b479c824f0a0104b602498b6824300144b3824702371b6c0448373021a0024816831b0a0104361b9800901aa143a07ec50100120dca060c13f0e21015e060845d00ae0c4c098828e81e704cc11740df88060c42017d39b005d030602b845d062602cc20d40578182117402b82a1062503769c5934081b71b6c00240c181820012069c6552ee5030604e845c817304f4054d84321f5016e12380ad0d36340467d851b19f1015e002831300b60b9405481b5021204d4388864d0da61b6c044819f2c9e02b4a6c805730ed02b600484e88153016c1728005013b1b6c073408b8d16299ca344087a43e0fb48db407d88124694b12922080db098c22a91a480b7001418986db011255f4059805b02624e7a02dc2630182454202bc9e30f92279a025c8f928d1011602589e31a2227e428e85131a1a345c23998830b52011448e404b8f8e2b72015c4a12442482c1428f88805311a48b78f8904fa4882002c005005600a41848436805700a40cb802a808f0c1c21b402b800a00a4b3b802900561c2c002828900f60124aaa8056805700142159677005300ac37d8028805b3e24843920b243a48843b28184805300ac002830905fe01ec21580490dfa01c411480470e2600a40a0804b04a200b400483d10dd6193c05f92a71c1e5f5c0964055a6da3c4a014c005009600ac17f842b00f6012414386fd00e20c2c02387130cee00b4004822907a2193c32e83ff0a02038c3ff802909fe01f42998a972e460872025c0050056012c002802b05fe10ac2a080490481011e002802b008e0a2417f842a808f00ac002804700970bfc03d40478056001417f82c9085500f612581bf1f1100ae002870b0e1e00ac03d878b0ca60bf402a8225008e14bc002878b051219cc32986a300f608a401e4047800a01ec3c5828905fa19cc01680090452012c01c804680970a2425280432db5011e280803d80b64b4a015c0050e1608a4015803d036a01b40258697008d01b6385804b0d3a0af2025c00504521c2c01680090e1e4dac339803d0a5e1a8c025802b2c5a05041fe806d2c420ee426e90fb04ea3d72036c02b000a08a4385870f26d619cc01e852f0d4606d4771826500b70aac15f403d807a00ac002870b26d6015617e82250452011e17d86fe807b00ac05b80050e161c3c1fe850d0ce600b4114803d0d3a1a7c04f83d116d2038c39285c50bde14cc02382fd0a16534410e807d015100f6385936b0056001401680090e161c3c17e8225016e0ff4339822901ce0d5c07182ab1dc6011c3e986370a7e00f403e821d0436063c2ff849725e21a8a01ecb1516320f44396803c80570014385870f0ce608a421582890ca601540da852f00561a8a02ac70b000a10ac14480490ca6015406d867304524d74b8e83571dc5015621580492bd21c2c002842b0512194c024870f07fa19cc01680090452089418a805500fa086c2098057b1463b8a02acb15163200ac01ec7c3162d00ae5b487ff0ae60afa007d4131262096a002c00f04ba00b4004800523764694015875b007a01548dc829100b601ec8098aa905a641fc02b92f480b746e431c8291052e10dc21f91af234a097402d403d80561d6c00291bb234a00b4004800f04ba00f43c5901305a601548dc805702ae4bd48db907f22120d0422b40578c7201b202ac02b0d3a003a015c005237646940168009001e097402b805500f61e2c80982d3005646e431c91af15521d9483f92f500db214442781d311ca1a1c340847d00da58fa015d1bb234a404c169878b005a002412e828d1eee0484195884f11ca00ac9df84d900da46dc24e91b480b704f4be191a100b60aec186829d2379015602b8005237600b4004800f04ba021c02a87130e1604fc14897c3086e0c3402dd1a523420aec83f87d512ed015600291a5001e0974146915100aa10dc02d82f30879021e0028f7700ae46ec8d2800f04ba0a3c21f8437010e0504099870f20fe1dd418191a0810f003c02480052376469412e97c323421dd4af4907e80af00148d291bb005a) (q (ReplayFast.packedGroup 6 0x22400e867311a201b400e8229000a037440d84ff06de02a204acf83056a3daa036d18d012a4872011c0db011e05e400e8005032e008c143828b01361c440a1914909de0014044957d0d6e00740368255005b001436b801d045218dc02284ff01bd008e002808f01b6065c044817904ba044c0a387090a5e0a64979802d015e01b401140df815204348284023800a1adc979801d0452095417d840f008a008c054926f24d6494c9318765018b1edc72a40af805a037c06280af0eca10c407d80f281530d540548e410f8638fa079c63d0d0e1a0424586631f5903160629050815f496c82180af23bd031693780af23d902b63ff804b0726451419c408f803a0bfc0028703015a023c14c40ad800a007438282ff0db60224989957d050e051a04bc219045d020610c84dd12f20b12022c8f90ee1007602286fb003901f602084a50071016e2d4981e808b001436d80448083016c0208080808b001402280ad01890116002801d0112025cabe870300fa03140228291032e001436b8705060a024c11580890e061ac4079936d1e26029c37b80ff91f21532079c2f70996032c02d40dfa3e20ae482a40c5818a001400e8703052e0612062c01d000a1c0c14980df0112011438286b10dae065c04b957d201606d4115893d05ee2b344fc936d15f212c4b828acb090e54d204bc045032e039a02bccf91a1e1f1c6864045800a1b6c00e8057060a001402280ad070e1172022c089003a1bf403886f7000a1ac402280970173089c05c4097800a0224022801d0e06037c02b830d0e0a025c08980ff00c24e1cb1580c501e610a4194810d10a2404c82a8f391082221a079c12120590316932904f09a6498a054c061089e0f341aa4045800a007438180df0dfa015c182870508ba067c14982472c9e0114079966280af001436d8057000a0074358870501261bdc11380a9017323e45fd40a980ae001405480ad80865ba2054c057000a00740a98703052d025e00280fd027205f202bc005003a1c0c1488056812b0ad48f640938892112c097405b80b63f1a047c0050db6022422e80e7010f04f41174057803a0014381807d00ae1bf403880050dae1ac4115824726da1c1438183030dfa1bdc47c804b0ede17242b885ad09d2108410c80092c9e44fa02bc005003a1c0c03e86db01121c140cf86fd015a593a00ec00500ae01b400e4081a10e046490f406d84560374a1e844b0602101202dd02d023e414a01bc43f08b6085a00ec03700ae001402d801d05c2196414b804325f101862878dc10f8a1f1c739405b800a015cb148037803a0a4401b4055855e137201bc01d00fa001436d80890dae015c35b822b00b6065c01b80610956008402a983e80c300140d78197083a1b6c0d181cc806f016c0cb801d00fa1c4400286db011206bc74e80bd00da550400280570d6e0ac424f82f70112007400280570d6e54a415892df06020034c1f984b00c212642d58583018a132c065803680db007403e82f7000a068c02b405b803a01f427e401d80ae001400e984900b6044c0cb962d2c52097434e816c80b7001400e805705c2612402d814b03a5016e0028057003a0b8438497c300b61074c2481b5011201b412e8081029a30f2036c14b05ed016ec248709036a58a434e80fc803b001436d801c8083049408b9092803b001438481eb00b601b402b86b70456010434e868f0d3e2aa421b979f002a003400e83a108f6065c00286b7086e5e7c006801501125a4474e83fb0456193431b8233087e02840d587190e3a1c7c06c8207087e06b4b178953000205d464296bb04ce0d1c0c440418112001438481eb00b601b402b86b70456065c0208e9d017a024c0ad800501121adc3268197008202f474e962f0e1208ac04b849b094e1a5404a808f09fe01842c18719040e021c00084cb05ee032c0ba957f1fd5021ec1e8135010e3fdc2698dbb0ec2151405481ad21c1025e0cb86a32642612c33881ab02b9024e0cb870903d61adc115983f014e0574bcf96f70936129c34a8217062e1e24ae981f125b20eea02dc09300da015c02d80050d6e08ac326870903d64db434586370d361a7404588f90ffe0e4c2e48097000a1b6c35b822b02b64f2c0548137043207fc1d880a50561025e00286b704560d0a049c06d000a015c11586c5013e1c2436d962f011202e4347869f103613fc08d8097012606fc1b9810d001204a482890430a1e0d54227827b0ec238fa0dfc0050db650aa08dc22b000a027c40d84ff0db602240208373021a002482990510a1e140428f83548173001436d808900da091c08d80b9021a04d6816901304be400a08dc247000a1b6c02b8041023502f676a8f0b05963aaa036c0050db6015c09a806d000a1c2402d86b703a606fc0a380bd0955074e0448057000a016c20e81d28347068c21b41d38e121a7407381b5039b020455380d51599016e34d80050e121a7411589f9015a33ec02d973519fe54d467c4135851e04d20dac1b5039a487c1278fa6839b048c0928f88837f0b9cb48969b02660c5a09ac00500da1c2409a81970db60bdc04481af0996032c0dad02d049e3ce20d7c1970139068e35b96912f3e02f401c413580da0a3c12340b18db6039c09a4037a05a41648099043006e40fc1da88ea80af015c00281a3000a015c05896b90309028e34e869b0145) (ReplayFast.packedGroup 6 0x2c440048ab2805b4c04948402b830206f42f3816526924f02014c3af0661008e2f2953c803b047c0928f2c802f048c7e1400f82520c7a002c017003a003c00282fd0056117401f80b302624d5a00bc01d001e0c2c01497a500460af400e8029000a005c0168967001e0bf401186db0112039c09981050772025a014c005002e00b44b3801d001e0c1c17e80230616019c114976b1dc6188c316867900521bfc05589f90db65a2c044804b00b6015a016c00f003a0bf422e802b8336005e007801d000a0bf400b802b050e117401f98b68057003c00e830b060e008c015801704aa0bf41148005005a0a64326870903d61bfc058402d84ba007414480050cb2003c00e8229287a1b6c369812d013e03f403080890c6e103c0678715299a406c82a905120b2587411186ad00b900ae0d38005003a08a412a82890182004c0a04023803a011c0074017803a003c17e8023021201c41838229000a005c37f86592e01005e00e800f05fa008c023810900e20954183830b000a1b6c3698089002e0a643888157270e14bc09d841f0059005e00e800f008e0bf400b810900e2001436d8251061600ec34f809b08b9008e098828708b9005e00e800f021201c412a8229000a1a74060400f800a0154002801d0452008c0078017005600bc36d803d0112091c030831b019e40b2015c03d01f9005e0118005013a007400b802f006d005e0028055005e003c00b802300725a6401582f6806f00dc16b8004805f00740078017004608a4002802f050e1b6c01e8089008a10dc07e8061019e039c21b804120160ecc81687052c3a0c740629058808b1b6c17d80e708b900be00e800f002e008c11480050db600bc01e80fd01ce00e201ec6fb044a0372017c02f02720a62017c6d30db600e4044825504ba0a6412b8437044a1c4417d840f129a02ba007c01d0046005c017803d00c6011400793d2808b001400e8023002e00bc01e82d700d2089422e86b70452034c022936d091901a603182ff1d22504c9e980b508b9012e0259165091601b201ec005007a0156011809c807b00e400b802f004600140c28029158900be00b8023003a08a4002802f050e00f4112805500d2040c0734069a9c24c640fb4055800a00741148023002e00bc01e822504aa0a1c22e86b7008900f63b8828704a608a438282ff0126349422e94e1263211da017c005003a08a4011801704aa00bc38882250dae1b4c0f48081110215b42d4973504fd00be00e825504a2008c11480050e0a0bfc18480930d621b5c36d881b017202b4070845c802f008c00e8229000a19cc326802f0e061c24112801700aa1a8c043807d007a259c0e89675094e126c18a835f06c21b6c40d80890a7e3b342c14055800a1c0c112802f0c9a0074339802304521a6c02a8063014e59d40518389008600fc22e86b705f618dc38d8a6880ab0014384803d002e00143818225005e193400e802304521b6c36980a90112299c04585c900d20e240f0821d0c920152034c01d0452001438182250c9a1b4c04585c90db6022401780a9002e008c771800b00d2023c0ad814105f608740ff8054806f59dc22e4017803a5a3c002802f003a008c36d80e70e06089401a864d0ce61b4c114881b0a7e00dc35184ff0ffe1b6c384806b1dc6002c00a801700d208fca39845d0b565bdc0ae817f042d00de1149555011601ac77185c300d20f3c01b402f804600741148005051600bc38187090d3a089401e808781ba03f2017c01d05160a240118005086e0bec201845d0e121a7434f803d0db60e9c044806d033e00bc025848916461f0c58f404b812a3e22017cb2113662c9a011c04b02f20014011802f12ce007411480a5017a1c4409f802901ba021a05ec04b02f200bc011801d04520014339864d017a52a49ae8ee30f76002c00a87510daa03a205ec0a5032e0af2052c04b02f2001400e822901ba012c0028023005e259c00e8229017a1c44297813f074e00a406186db13f2022427480a5001249bc0368d050f6e0bec93140c3805e012c0e38710817b012c0bc8005004600bc00e80a98c9a19cc11486db0da623e440d87ff26da1c8c1328ee3066e0d64b464087832e091a040c8f90901012e025801d05fe1bec0028703004600bc4b386db032e022404082468097007418482ff000a1c0c33b86b102f2008c017896704521b5c36d81971102012c04485710b5a17240ff80968103021c014402f805e089400e8229000a037404040a589d2002467d8cf9089e33fa040c197005e0894011801d01b6029438880df08ba0bec29480df08ba030c044900b1d3a02f42978081048e04340544081800a1adc00e822913f21dc40ad879b0f2a176c07581cf0101037e0f0800481831b4c02240a581b602240cb802f044a008c00e8229000a19cc3848147029259f4b3a845d017a3a7432686b70fa618dc05286a30132129c24d93b70431029632686b70fa6056c98c8a67014a0cdcb7b40a9a05a09dc801408f88ba022411f92e50016010c771802b015d00be011801d000a1c140a382ff05ae1172011c08f003a008c017828b018100be0028023005e4c4c14c402f8046036c047817904ba044c00e8229000a19cc144864d0d3a1a7c384819711a2026c35b802f0c6e0bec27f836f015249bc8489269243a498c27683290f6e213446686e88137)))) (q (q (ReplayFast.packedGroup 6 0x25b43008b850f862e0c04083d913f1024e0148a99271a012e2c38b7512de25b43008b850f862e0c0258b7d01020f6436d83d10e4a2deca6588d701261a2438583750755024e37a86ef057d02065ba808116be0214002404b970a178c3bf853503861464a9d88d506a22dea014c2eb0096024c0cb860100120af46d680091b021d145088a151a7200246c081830116164c2f186010be2369c162852f0d365f7c2d48725005251ea049c1970c02065430381970c020af43a7819700960024508808b0126369c04a8da5012e153439294c10a22368a04bc197001218041624095832e00245088a150e9e180408382d9012a025a049c9f901260f6a04bc0090589025616380fe8097065c02540938db6023ca00963702d23e72047c69b2e89022e004815f02ca031a043cb7501030f245af407d87922dd2036c045011100b6c02802c80d717ac1874069800624e2033c6350559018e3c2839280c3000c9a1405b80060b8a02ac37b02a9013e3c99520808f55f4b7b9102808b0f2400240418a6a05941b388bf0906068201fc9a90012297201ed0d9246e1514922403b8b0e59a2014c06f286d001e0de83948007013c539800727a2000c0cc803d078600ec0194007807a00a40038ad1008d00a60038041007a00240278d2900061e0c2fc823d00522e8402a802d008a166c2f590730c16017c71f8b1707ce4e52014c0290079001e020803d0012000c3c185f90eb6001c007859b0bd641cc885860b00be08f41f3803f005a2ddc004939515e1015e0048d90800f1d6c020803d0012013c69480030786015402b803b0012001c5718da080af000c01e8009009e34a4020875b191e01562a1817700ba1e0c004823d005a17b457186db0f4654040ee90e4808300cc01e403bae92002401d8b770c1a2bc201ec0032d3200f42f6982900064e3c3ed403d809e29cc00187830082013c1b48089285e2b8c02a805700b600f40308c4701ea30ec61698bb2a1d01862f686db0f460a5400f8011044e08ac07182f4807b5d24038899d007901065558003008250bc57197492952302c6038bc9180261bc6014057ae9201c402b4055ae9201c402a405bae9201c44c281f917ad013e15980030f0601049ee83da80834fbc001403d83f2314200cc73f0191001e0de80ee800700640038002805f039c1a28088803300640048dad0006573c298802f00064bdc10a8171003200245788003003200bc571803325ee085400483c300820e2401e87251b4e00246c88da103860dd4957854e808300246c0805b191d00f600483d71a52039c3c492f7042a1d3c1c4818f0f3a0e8c2f68495066900ee0048da5224e323a017c003003200a69e88ae30cbe00cc9e8893f0256573c28685ed0786149c014805d007a00ec01b804f005d00ee02e8535001203340e0803b03b238e4705877b00c6206201ec5ed00120f0c3c483d7007606ec694403b801201741a981d9173638e440e881f096e22e4453836c806700246d1402b923e5cd438940298012369a00cc0030b4a00642f69853127e500a011c589004500666098aab180a006400195cf0a4e1434604802b166e4f443608c0b005202241eb803317a606e4614403388de113c2c48033007604540a288ad115e1a2444d83751f5e123a014c0cf00762f4c1f480f52f821fec014403b8bca113c2c480232e52542c03c88a10e4a010421a4033884603d45e4402bab9e149c571850d167631049e88171096e2f3c62183e901ea14d42f297c10ff600a404483d7184a1dfc0e483188053033cbde40199556301400192f70332085460480330cbe573c2938019181a00a403b844f181630040c1802a8033573c29385ed0b4a17e43a7819500321c9460680770b2e113c1ba803b181500ce5718c068057165c0f6976c80530dc4600400380b200ac014800900060f0c58b85ed006613e47284033801214b471f98291742391c0b2800926a200cc0de8cb6805701642f68029007a60a401584f9025100ae2f6803d305200a41e1802b0bda14b4c14800907864d4401f805d00660d4c0de81c301aa5e84654405d801205945bb403f80123682015c009173a4d440158cb2807b00a4004800315e100a66088191007a3012001c05902260f0c014803f0006391c61d93d1196e449c0858e4c800700fc014800918ce017462f93d117ae0fa42d398650a1a31444d58ae32e62311c62c846f2a1e03d4be0972d11661fec0c3882f0bae3084a728be9000630b202ec00927a22f5c1f485a730ca14346288bd70b4e044c571810b188e316423780f52f825cb421188b5030e01bc86e84851841000e12887890f22101c9658159000500fe01493d1007e044c1e18c051b46323c893810b1b49016e0de89328053016c5bb806100b600a408983c3180a01740078ae307ce0f8c6c881c32e62019c3bf8dac80cf153c40c80cd0bd2368403b8e8706a2369202ecae300b9018e0e1835080c3016c6d1402980b62ddc02d83c307ae34a46d1811301ce1e242f68ae3180a0174007859b25965cc488589ff039e1e74014405d82ca07046d0405b801200fc6084057926e07e455c405598b2268c0fc404b80122dda023c0091b5500ae01589ec808b04a462f4041a96e1edcbe0402b8ec200aa01fc009007b1f14609403b916e5db2014c5f90a76009c0148150806f2c1c0048aae805f) (q (ReplayFast.packedGroup 6 0x266202fc06700be25d4004896480cf00cc010808900be01c431886fd00ce07ac293821702ba3fca023c021008d01960198089002618a497c815080bf0194009801b00be06340d880a31e250196032889d040a080c01f802909c901960328211088e58dc511802f132101964c4821a80b71bf40f54055942200244c64033832e00ca025c1bd295e5642019c3d908b600cc1ec86db07a21cc402580550bda169404e945c80ab00cc1ec86db07a21cb421b96b700aa085a029c07916f100ce039961501521c941ec843f086e082c1ee803300a60e94041805b00ca0202041c05300e658545c1408180020fdc2059633157d014e01983d900e610fc10585ed2c2a02a439283a50db601a457197170ef600d4041959d00b6000420580532815016e034878500961b6c0b987370102022c02d408396e62e1454c8b4b16f22dd41a4986f0dbe212c5be4033982201cc034878515c60e94b4c83d9087e082cb0a80a91556304c6018bc9166e020c01997310a4e2f6c1a6873880e70f64054843707ba555420080ab0db6012c0398dd12d3200bc2f784ff0e6e1ea423f87870e161c3c154850d042501ce1ec83a52d3202ac02586db087e10dc20082172aaa02a40398dd31e86036464c8d9b144654543bf882710520d2434488c50dbe1c2c9b580af0bde13fc2d087a901220234049868d03525e0a057c67d0e4a0004c09876906ee02ec6de869f06fd01ce1ec83a52d3210dc20095550f86036403980d081575a640558c10815b17bcb8a40abb08a304a054c3d92b1d029e4d7802f151d02960178aaa813b353c293807100b5024e2e885cd2a8a1ffa048c7ff2ba902369e795cb05f1021e392803681072aac5e48b371822301c1ad8c0a81032b8c36d806b041d01ce1ec86db07a2374c64e8a2b005e16440c383eb0bde1cdc25d98b90ffe14342ac404b803e004407196f4806752840c093ea805f02041ec86db0dd6020c0198001005e5a6402585870c02034403994cb006a2354a9980d881071e241e940819e7e5a640178601011210541068004809700a411d402f9e7e180401780590066044c01a84371472018c0258055b02e1b6c1e8873108fe1c2c34e84f306020aac112815a809700d451c80630b5a353c0448045141628347dd881b25a606da017c033000200bc0b29289009500be30080290066044c10b805902ee42a40178601005200cc089821700025adc21c808707ba0152017c601005200cc0898217005e323202ac1bd0b0e06045b1838f02ca209c414884926de0cca01dc8d926de235c42488d5259a06f40b2818128b661d40ed40339e7e00cc0cb8aee806700ccb4c8197012d00ce0198001032e18040228945129202240ad86db07b2189431783d10e4a2bd401b847115e500dec3d92b306e900ce0148601032e085c017d6b7013900a604093ef001201546d680550c021eb415e8029006617bc01b846100aa02342d0818b0bfe58dca00844702de00bc3c4817e805f0024520802e806f00240148055011a1eb40198601057a020c52080908067015430082a501020154004803303fa34a2019c02900660154004803b006e2854508808108d64a947dd80ed014e337c18d93d880771eb402a8601057a36ec2c38033006e023402a80290bc6002402b8a5714b207f423592a51f7634a40768e43012633ea019c055006e00cc004803b2996235c34488a311aa4f8428f8081005202a4235865101da0292054c0cd00123684104837509c24a3439286c50b7a0f441e185b8806701540194081811a015402b403780aa002457886010052015404687ad006e00240548080806f00245208036815313044a740a780aa00246d24081805201540468601098200de0048e0f010200da052c0091c9636eca238e3a811b0024046805514210236a17808c813701c44b181f504490236014808d0c02015415e80918bde1cccb1b937d088e056a046d42f0c02015415e809100aa070c01485e3001202346d38a151b5a14d42c3877f01363694163815a8137146430188d52ffa368a046c09100aa0024300808d0db6070c6d38da10aea235c42486890412368cbdd854f0e4a31da048d42f0c02015415e8055005200240408af0811b0e2c1ed96830009022e3479800805f117c2f7853b0d365004399802f00be4df444040818b5a08040c594c50366024402f96c5039603c202fc025088e0c9a02ad80b005100be3a693ec805318040148009010208742ff85e315e22ddc017878306c6528c6c88d810386060c02a802d2aa2368404585ef0b3a368c02f9758811700240bb8da700ba429a02ac5930012022c4418da2805f00240408a1116ee00a45788601043a0af4045808d00aa05dc6d38da3005e0f5ca1f408d810200245bb8601057a022c2c9802915e236440e18883006502069c68f3f0c020204068804501120f6422d4081805202041b5809b0c02023434e94970cbe1c9400081652982143428f87130db6365404ec04501110236046808907b21b6c1e887250e6613c4000822b02ca530428685210e1e4c2c2ac86bd142e23e2046c601008a35fc66e808d1b29026e2f18601128a2bb45778097008a02241ec86db13f20f44000872502ca4a3ca608ac50a1a25aa039c0731b7d01160428044812f2bfc3e18afc812b058421b40938a32032c18d8bc681030f549c680930002) (ReplayFast.packedGroup 6 0x22943928da507a21be4039402f801200640038011005a0af46d48dab00be369c0de8591003e059c0b1802f16ee368c5098a0f001e11f42978099007636946b280c50a2223542dd80f701f21f443f1807f02d5007e0048019000e004402f8da71b4629946d0803b1b4a144448094c101aa1c9400f403b807e171447e402f801200640038011005a0af46d4805f1b4e368c0de81e3001e06640b2821902ee56c4532945b1b4203b429785c72ebe42ba016c019001e0024298802f280e368c6028b771b4e06f402e858d005a36b401d8dab1246015c2b38ae301aa0824481403b97de003a016c0110a46002400c93ef1b2200bc5bb800f0a62501c6d3858d180a01740de94a91b0200b4ac5402f8c1a003a00cc197001f00245788033001e2afc00c989b04162aacc6094b115f22bd4579844f0066035400393792e0a2bbc1e490508033003c55f8afb00522aaa007c00915e2001c00783f915de00640368aaa80330024578800f27462bb40c380070022017c57c8af500762b8cba4806115fa2bcc57b87250031003e0048af1008e2becb0a8a99005e2bb40208afd06f22b8c579859715ea2bfc0198aab3182003c06a85271d4a022c57b404180122bc40238afb2c2a2a6457a8aff005e2bb41f88033000e00444fc8aab000204ac06a8040808f002457880070022025c4fc80a4803718ac00d402f801200d4578401b8c5e00ba004c0090172303c00d8011000e17b4023401b8012304c3e3801b181d026e2c783f2811f02a40194003800602ba03cc527021e01e200dc01b00121f14608401b8022169400185ed00361cb43988d4f005d01e637e808e80971a3c009402f80ca00bc3d4400f83320de4bcb9407001d01060b2804a802f005c06b807900823d1200ec01702d6010400e8f448057149c37e809b011d005e0158016813704240878301000610dc085408f8a12141c2b6955a810f1a3cbe94079803a28fc06b401d947e007202cc05707920f146024051a59a235441588b11aca156ca224041823e0464799402b823a02ca00bd089024e005a010c5a90d3614bc047814f0dae1b4c03c40078006001c02c8020800f0164003802b00064fbc15e40078056004402880b900b2026c6d68003018200a40038219016a06f401583c306d201046d39543071236840438da28137016405c8066800f00ac9f7802b0022026c02880068137016405d40078172016401583691b5a030401480b5037a0f0c00380419b02545441388492e9e368a003c059017236b40608da70b0e00a405a81bd005617c41e1874f067e2ddc0c080072256241440c881d0f6a1c949b788b9008202fa015c059017200ac05a803180523012015c0b9005636ac2c88d910f8636b4602809b0f06529c6c0818707d612ec28689930df61c3a015c0b900b200ac6d380c3017a2b946d683ef078630142f1940102be201c48a8b77034a3602015c0c3017a02e402c8ae51b5a0fbc3bf8c050136264c2ef8543039202e42f883c31b4616e406280c715e2369442489bb0a52023c0ef802b1b42133c01840c78392209c46b8b63297661ec5bb8d812a863682062c5870732168a033c74b002253649bd80670dbe36946d1833d1b41030e05a8029018302e402c8c04817f15346d040bd817201646c840bb80060af205cc0090f92304457287c7182502d60018c990022016464787c70f92327464d94d900ce401c36f8c9119260cf464a405780ae300a059ca3f211204548194089856606da009c013011100ce019808881630acc0c940278566009a057c20f011102b615980be81570accb7b40a985665e7a053c2b32acd01a6034808881470accb74409f8566078204ec2b325ad026e15983da8037000c00d409380063dcc39b96be812312d42ea941a811b0e7419d912701ea1fec16893d680db00cc0364083806602242aa8082811711bc30e40858116021416782b71e61022e04682cf0586022a046c17b056e40640ce8fce811747140ce90c6810b3ccc1618f7e810700f4000408180b200cc969403d810200f416782d120ce41ac2a28fdc807b00f416d89a481035aec0ba82d321d649b42a2927a8027004c056407980262202039c01301b90146009805080e3004c0ad4067802628da032c0131035017e00990f480b7004c7dd405580266002023c0132db900fe00996de8077004ca91402f80261ffa00fc99307a1004602a80590066022411582270022007c0cb957d26ae0402012c0330112021421f40219b520024607401b80260f4406985ed0b4a51aa009c05b005e01c42fd86330a7a18d431485ef0026017c3c184bd09b6026c9f79116802701c400d86fd1e7e0894019819701ca02240178013008e064c21f843703e6085a009c02f0bde01c42fd84470026112c29e879d28b21a14bfd8556803700cc0cb80e5005e17bc00980250042006c1d6961f00c900c628d94ce805f01c422586330c6a18a402d802f11fa12f43c1943d2e3a0f74b4c803f007600240148a2f14b229544df8187006100ee01d89ad0f922662017c05b0076017c053802f135a1f0c4d4402f80b6017c0178f3f006602240228a4a80b701c4293805a80bf027c01dc44900e25dbc033803b131200fa01dc03b00ce01c48038a61001226ba01dc7c70076019c4df8029133100ee02f859300ce111c3e389512c6e296c52c94cb0076))) (q (ReplayFast.packedGroup 5 0x3400880430d8a084401381770226630410580170072149c0428b7d16962dec19d8b3680231adc0474001842200cc013817700021fa408998c1002201ec01e865d014e0c040068043002e023c302801a801f000c01980050226032c00785688013002479f80028013001c0048013000611740d780208013008c0018403000600cc010809f0146010c004809d0022021c03280630006006401940218042004c00381c50092000c019800701590086009800700f5007e010900a80270014089801f2f86000c019801f0fd2004c0038011010210dc058805b2a8202b4006804d0156023cadc8033007a0914041401f800e001408980030052007c3c540298026000c01980110d6e008c20183f500e2006600c80030066034402281e680470254001401f8066550400f40138006004c0028113000e085c21f4021863600847fe827d1e65008616a907b022a3d9a00fc0b70156022200ccc0f008a366a009c003000e116a007c0030066001418d8f3300ea014a004c035000700140048c05000636a40148c8f037a003c6d280f51b465ec4028855d2a39003e0048da3000a044c0018009180a36a4014821b0a3e0334007852508e64af47f8982d0ade16a410f400f8012301400280cd000636a428f86fd0052323c0de85e3000e368447988d511ae4b34451800f08da158c0f280ed0a161714048400f8012301400280031b5200a464781bd0bc6368447988d71092153c47088030b1e220c0af80cd0a3e044c10d80070022003c02c940927de337c15e89f929d60b12007c009000636a460280050bc623cc46c889b0b1e147c003801113261c2c33e936b0926026c66f804b1b4d000e00281130006149c03c8452800700246d18c05000a369457180030bb2003c647808d00d1003e2e480091b4230140028da3019a17a40898007273a073c0e58b771b2201dc2cb89fb1d1a369c226945307c60f9caeb969303de3ce47df8f3b071a3cd2001c0091b4a368c6028da10006169c00793d1191d003e237800509220f841ef806f1469000e0048da11b4a30140028da3019a17a4089800700222ddc03b85970922008c7468c8f1b4e113429d85eb07c60f9cb498f390b9e003c02c84ff0126264c001801300aa1a3c035400f800e17e4206804f098a5aba002c00900320014647800f26a200c46d440058032002460280090032003c0088005003e00846d0401f801200640088005000e00b46d4801f13f2369c6d68da3006e2994c3d872500ba23541c492cd2a2a360200fc005005a006400480671b5100160168019037a001c00280091b5200446d582bd0b22017c6d18da7003e075c0178da1006e) (q (ReplayFast.packedGroup 2 0xc040068039001614ac1788299003e003c5ed400d8022003400a8ae30141002e0018023000e001408980333182000422e83010039000600281130012000c01998c10046082c1088007004e05dc00080a3001600340218011002604441fa852702fa021403e8b368027000c0118007000a002400080330146) (ReplayFast.packedGroup 1 0x600940118009000600cc0028113000e084410598c100021e2c22e86c50056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38273 : (runProg 6 (evenMask 217) (s38273,get4 s38273 0) p38273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h26 h64 h78 h87 h88 h90 h92 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38273 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,(R Z6936 u92 92),(R u1 Z3 1)⟩,⟨Z808,Z4358,(R Z7634 u88 88),Z808⟩,⟨(R u87 Z1606 87),(R (R (R Z5115 u26 26) u78 78) u90 90),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2435,Z5692,Z2435,Z2435⟩⟩,⟨⟨Z164,Z3616,Z7087,Z164⟩,⟨Z1007,Z4674,Z7819,Z1007⟩,⟨Z1840,Z5215,Z1840,Z1840⟩,⟨(R Z2650 u56 56),Z5854,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z330,Z3823,(R Z7303 u16 16),Z330⟩,⟨(R u87 Z1188 87),(R Z4841 u102 102),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2038,Z5377,Z2038,Z2038⟩,⟨(R u87 Z2833 87),Z6438,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u43 Z519 43),Z4112,Z7440,(R u43 Z519 43)⟩,⟨Z1433,(R (R Z4986 u26 26) u90 90),Z1433,Z1433⟩,⟨(R u107 Z2240 107),(R (R Z5588 u26 26) u90 90),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3124 45),(R Z6808 u92 92),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3456,Z6965,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4450 u26 26) u90 90),(R Z7655 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1627,(R Z5135 u78 78),Z1627,Z1627⟩,⟨(R u49 Z2505 49),(R Z5727 u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z189,Z3671,(R Z7175 u16 16),Z189⟩,⟨(R Z1064 u23 23),Z4748,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1879,(R Z5250 u102 102),Z1879,Z1879⟩,⟨Z2674,Z6052,Z2674,Z2674⟩⟩,⟨⟨Z365,Z3880,(R (R Z7335 u16 16) u88 88),Z365⟩,⟨(R Z1222 u23 23),Z4873,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2067,Z5411,Z2067,Z2067⟩,⟨(R u113 Z2937 113),(R Z6540 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4161 u78 78),Z7492,(R Z587 u16 16)⟩,⟨Z1493,Z5018,Z1493,Z1493⟩,⟨(R u107 Z2272 107),(R (R Z5608 u26 26) u90 90),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3204 126),(R Z6843 u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,Z6984,(R u65 Z63 65)⟩,⟨(R Z933 u90 90),Z4514,(R Z7680 u88 88),(R Z933 u90 90)⟩,⟨Z1678,(R Z5158 u78 78),Z1678,Z1678⟩,⟨(R u49 Z2527 49),Z5760,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3718,(R Z7203 u88 88),(R u65 Z237 65)⟩,⟨Z1102,Z4781,Z1102,Z1102⟩,⟨(R u109 Z1931 109),(R Z5286 u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),(R Z6242 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z394,Z3992,(R Z7365 u16 16),Z394⟩,⟨Z1306,(R Z4915 u78 78),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5448,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3015 43),Z6728,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u45 Z627 45),Z4220,Z7539,(R u45 Z627 45)⟩,⟨Z1518,Z5050,Z1518,Z1518⟩,⟨(R u45 Z2312 45),(R (R (R Z5631 u26 26) u90 90) u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3262 u128 128),(R Z6885 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3581,Z7014,(R u65 Z116 65)⟩,⟨Z991,Z4588,(R Z7763 u92 92),Z991⟩,⟨Z1772,(R Z5182 u78 78),Z1772,Z1772⟩,⟨Z2575,Z5801,Z2575,Z2575⟩⟩,⟨⟨(R Z294 u78 78),Z3764,(R Z7248 u92 92),(R Z294 u78 78)⟩,⟨Z1128,(R Z4805 u102 102),Z1128,Z1128⟩,⟨Z1969,(R (R (R Z5344 u26 26) u90 90) u102 102),Z1969,Z1969⟩,⟨Z2801,(R Z6354 u88 88),Z2801,Z2801⟩⟩,⟨⟨Z463,Z4046,Z7416,Z463⟩,⟨Z1404,Z4954,Z1404,Z1404⟩,⟨(R u43 Z2218 43),Z5480,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u64 Z3065 64),(R Z6773 u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z697 u16 16),Z4280,(R Z7589 u92 92),(R Z697 u16 16)⟩,⟨Z1575,(R (R Z5080 u78 78) u102 102),Z1575,Z1575⟩,⟨(R u45 Z2331 45),Z5662,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3339,(R Z6917 u16 16),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,Z6940,(R u1 Z18 1)⟩,⟨Z812,(R (R Z4424 u26 26) u90 90),(R Z7641 u88 88),Z812⟩,⟨Z1610,(R (R (R (R Z5119 u26 26) u78 78) u90 90) u102 102),Z1610,Z1610⟩,⟨(R Z2482 u128 128),Z5701,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z172,Z3632,(R Z7112 u88 88),Z172⟩,⟨Z1019,Z4692,Z1019,Z1019⟩,⟨Z1850,Z5221,Z1850,Z1850⟩,⟨(R Z2654 u56 56),Z5972,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u87 Z336 87),Z3843,(R Z7311 u16 16),(R u87 Z336 87)⟩,⟨(R u87 Z1192 87),Z4850,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2047,Z5383,Z2047,Z2047⟩,⟨(R u120 Z2878 120),(R (R Z6456 u88 88) u92 92),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4128 u78 78),(R Z7450 u92 92),(R u107 Z542 107)⟩,⟨(R Z1439 u26 26),Z4993,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u43 Z2244 43),(R (R Z5592 u26 26) u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z6820 u88 88),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3463,(R Z6971 u88 88),Z35⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4466 u26 26) u90 90),(R Z7660 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u64 Z1634 64),(R Z5142 u78 78),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2509 113),Z5735,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z193,Z3677,(R Z7179 u16 16),Z193⟩,⟨(R u87 Z1071 87),(R Z4753 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1884,Z5258,Z1884,Z1884⟩,⟨(R u49 Z2688 49),(R Z6064 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3887,(R (R Z7339 u16 16) u88 88),(R Z375 u16 16)⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z4882 u102 102),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u120 Z2085 120),(R (R Z5433 u26 26) u90 90),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R (R Z2971 u26 26) u62 62),Z6614,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z592,(R Z4172 u78 78),(R Z7507 u88 88),Z592⟩,⟨Z1498,Z5028,Z1498,Z1498⟩,⟨(R u107 Z2276 107),(R (R Z5612 u26 26) u90 90),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R u126 Z3208 126) u128 128),Z6851,(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3521,(R Z6995 u92 92),(R u65 Z67 65)⟩,⟨(R Z957 u23 23),Z4532,(R Z7693 u92 92),(R Z957 u23 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5164 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2531 49),(R Z5767 u102 102),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z256,Z3724,(R Z7217 u92 92),Z256⟩,⟨Z1106,Z4789,Z1106,Z1106⟩,⟨Z1947,Z5292,Z1947,Z1947⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z6280 u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4000 u26 26) u90 90),(R Z7390 u16 16),(R Z403 u88 88)⟩,⟨Z1364,Z4922,Z1364,Z1364⟩,⟨Z2177,Z5455,Z2177,Z2177⟩,⟨(R u107 Z3028 107),Z6742,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u45 Z634 45),Z4234,(R Z7570 u88 88),(R u45 Z634 45)⟩,⟨Z1527,(R (R (R Z5060 u26 26) u78 78) u90 90),Z1527,Z1527⟩,⟨(R u109 Z2317 109),(R (R Z5637 u26 26) u90 90),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3283 64),Z6895,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3587,Z7024,(R u65 Z128 65)⟩,⟨Z995,Z4604,Z7776,Z995⟩,⟨Z1781,(R (R Z5195 u26 26) u90 90),Z1781,Z1781⟩,⟨(R u49 Z2588 49),Z5808,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3774,Z7258,(R (R Z298 u78 78) u102 102)⟩,⟨Z1138,Z4810,Z1138,Z1138⟩,⟨Z2000,(R (R Z5349 u26 26) u90 90),Z2000,Z2000⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z6404 u88 88),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R Z483 u26 26),Z4062,Z7420,(R Z483 u26 26)⟩,⟨(R Z1410 u92 92),Z4959,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2226 107),(R Z5485 u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3076,(R Z6783 u92 92),Z3076,Z3076⟩⟩,⟨⟨(R Z748 u16 16),Z4312,(R Z7595 u92 92),(R Z748 u16 16)⟩,⟨Z1582,(R Z5085 u78 78),Z1582,Z1582⟩,⟨(R u45 Z2338 45),Z5673,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3359,(R (R Z6922 u16 16) u92 92),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,(R Z6947 u88 88),(R u65 Z22 65)⟩,⟨Z822,(R (R Z4430 u26 26) u90 90),(R (R Z7646 u88 88) u92 92),Z822⟩,⟨Z1614,(R (R (R Z5124 u26 26) u78 78) u90 90),Z1614,Z1614⟩,⟨(R Z2486 u128 128),Z5714,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z178,Z3639,Z7138,Z178⟩,⟨(R (R Z1037 u88 88) u92 92),Z4728,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1859,(R (R Z5238 u26 26) u90 90),Z1859,Z1859⟩,⟨Z2663,(R Z5984 u88 88),Z2663,Z2663⟩⟩,⟨⟨Z348,Z3854,(R Z7323 u16 16),Z348⟩,⟨(R (R u87 Z1196 87) u88 88),Z4859,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2051,(R Z5392 u102 102),Z2051,Z2051⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z6464 u88 88),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4140 u26 26) u78 78) u90 90),Z7456,(R u107 Z551 107)⟩,⟨Z1470,Z5001,Z1470,Z1470⟩,⟨(R u43 Z2248 43),(R (R Z5598 u26 26) u90 90),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 Z3150 109),(R Z6825 u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,(R Z6975 u88 88),(R u1 Z39 1)⟩,⟨(R Z904 u26 26),Z4480,(R Z7665 u88 88),(R Z904 u26 26)⟩,⟨(R u64 Z1643 64),(R Z5148 u78 78),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2516 113),Z5744,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3684,(R Z7184 u16 16),(R u1 Z206 1)⟩,⟨Z1093,(R Z4758 u78 78),Z1093,Z1093⟩,⟨Z1888,Z5267,Z1888,Z1888⟩,⟨(R u113 Z2708 113),Z6070,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z380,Z3934,(R (R Z7353 u16 16) u92 92),Z380⟩,⟨(R Z1278 u26 26),(R Z4904 u78 78),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u120 Z2095 120),(R (R Z5437 u26 26) u90 90),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u126 Z2983 126),Z6718,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z612 u92 92),Z4194,(R Z7526 u92 92),(R Z612 u92 92)⟩,⟨Z1503,Z5036,Z1503,Z1503⟩,⟨(R u45 Z2299 45),(R (R Z5619 u26 26) u90 90),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3215 64),Z6859,(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3547,Z7002,(R u65 Z71 65)⟩,⟨(R u87 Z967 87),Z4550,(R Z7733 u92 92),(R u87 Z967 87)⟩,⟨Z1743,(R (R Z5169 u78 78) u102 102),Z1743,Z1743⟩,⟨(R u113 Z2551 113),Z5776,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z264,Z3741,(R (R Z7228 u88 88) u92 92),Z264⟩,⟨Z1110,Z4793,Z1110,Z1110⟩,⟨Z1955,Z5298,Z1955,Z1955⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z6310 u92 92),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R u1 Z408 1),Z4012,Z7402,(R u1 Z408 1)⟩,⟨Z1383,Z4934,Z1383,Z1383⟩,⟨Z2203,Z5459,Z2203,Z2203⟩,⟨(R u107 Z3037 107),(R Z6752 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z663 109),Z4244,(R Z7574 u88 88),(R u109 Z663 109)⟩,⟨(R (R Z1545 u26 26) u62 62),(R (R Z5065 u78 78) u102 102),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u109 Z2323 109),(R (R Z5644 u26 26) u90 90),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3317,(R Z6905 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z146,Z3595,(R Z7055 u16 16),Z146⟩,⟨Z999,(R Z4626 u102 102),Z7782,Z999⟩,⟨Z1807,Z5205,Z1807,Z1807⟩,⟨(R u113 Z2604 113),(R Z5825 u102 102),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z305,Z3799,Z7268,Z305⟩,⟨(R Z1142 u88 88),(R (R Z4828 u26 26) u90 90),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2012,Z5360,Z2012,Z2012⟩,⟨(R u120 (R u87 Z2817 87) 120),Z6414,(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z500,Z4076,(R Z7426 u88 88),Z500⟩,⟨Z1419,Z4965,Z1419,Z1419⟩,⟨(R u107 Z2230 107),Z5493,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6788,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z755,Z4324,Z7600,Z755⟩,⟨Z1591,(R Z5091 u78 78),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5680 u102 102),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3380,(R Z6926 u16 16),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3451,(R Z6961 u92 92),(R u65 Z26 65)⟩,⟨(R Z826 u78 78),(R (R (R Z4438 u26 26) u90 90) u102 102),(R (R Z7650 u88 88) u92 92),(R Z826 u78 78)⟩,⟨(R u87 Z1618 87),(R (R Z5130 u78 78) u102 102),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2496 49),Z5720,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z185,Z3653,Z7142,Z185⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z4738 u26 26) u90 90),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1870,(R (R Z5242 u26 26) u90 90),Z1870,Z1870⟩,⟨Z2669,(R Z6037 u16 16),Z2669,Z2669⟩⟩,⟨⟨Z357,Z3864,(R Z7328 u16 16),Z357⟩,⟨Z1212,Z4867,Z1212,Z1212⟩,⟨Z2058,Z5400,Z2058,Z2058⟩,⟨(R u113 Z2921 113),(R Z6486 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z565,(R Z4152 u78 78),Z7463,Z565⟩,⟨Z1477,Z5009,Z1477,Z1477⟩,⟨(R u43 Z2252 43),(R (R Z5602 u26 26) u90 90),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 Z3193 126),Z6833,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,(R Z6979 u88 88),(R u1 Z43 1)⟩,⟨Z921,Z4496,(R Z7670 u88 88),Z921⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5152 u78 78),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2523 49),Z5754,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3710,(R Z7190 u88 88),(R u65 Z227 65)⟩,⟨Z1098,(R Z4765 u78 78),Z1098,Z1098⟩,⟨(R u45 Z1899 45),Z5279,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2718 113),(R Z6108 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z386,(R Z3980 u78 78),(R (R Z7358 u16 16) u92 92),Z386⟩,⟨(R Z1301 u90 90),(R Z4909 u78 78),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5443,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2996 u90 90),Z6722,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z617 u92 92),Z4206,Z7534,(R Z617 u92 92)⟩,⟨Z1514,Z5042,Z1514,Z1514⟩,⟨(R u45 Z2308 45),(R (R (R Z5625 u26 26) u90 90) u102 102),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3237,Z6869,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3555,Z7006,(R u1 Z100 1)⟩,⟨(R u87 Z980 87),(R Z4560 u102 102),(R Z7737 u92 92),(R u87 Z980 87)⟩,⟨Z1754,(R Z5175 u78 78),Z1754,Z1754⟩,⟨(R u113 Z2555 113),(R Z5793 u102 102),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z270,Z3760,(R Z7234 u88 88),Z270⟩,⟨Z1114,(R (R Z4800 u26 26) u90 90),Z1114,Z1114⟩,⟨Z1962,Z5311,Z1962,Z1962⟩,⟨(R u120 Z2773 120),Z6318,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4037,Z7412,(R u65 Z437 65)⟩,⟨Z1397,Z4942,Z1397,Z1397⟩,⟨(R u43 Z2210 43),Z5474,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3047,(R Z6766 u16 16),Z3047,Z3047⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4263 u26 26) u90 90),Z7579,(R Z692 u16 16)⟩,⟨(R u126 Z1560 126),(R Z5072 u78 78),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u109 Z2327 109),Z5656,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3322,Z6910,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z160,Z3602,Z7069,Z160⟩,⟨Z1003,(R Z4646 u102 102),Z7791,Z1003⟩,⟨(R u107 Z1828 107),Z5211,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2616 113),Z5840,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z318,Z3813,(R (R Z7297 u16 16) u92 92),Z318⟩,⟨(R Z1147 u88 88),(R (R Z4832 u26 26) u90 90),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2020,Z5373,Z2020,Z2020⟩,⟨(R u120 Z2821 120),Z6422,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4092 u102 102),(R Z7431 u88 88),(R (R Z510 u78 78) u90 90)⟩,⟨Z1423,(R (R Z4982 u26 26) u90 90),Z1423,Z1423⟩,⟨(R u107 Z2236 107),Z5500,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6798,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z773,Z4346,Z7608,Z773⟩,⟨Z1602,(R Z5096 u78 78),Z1602,Z1602⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5686 u102 102),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3390,(R Z6930 u16 16),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3399,Z6937,(R u1 Z4 1)⟩,⟨Z809,Z4360,(R Z7635 u88 88),Z809⟩,⟨(R u87 Z1607 87),(R (R (R Z5116 u26 26) u78 78) u90 90),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R Z2457 u16 16),Z5693,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z165,Z3617,(R Z7095 u88 88),Z165⟩,⟨Z1008,Z4676,Z7838,Z1008⟩,⟨Z1841,Z5216,Z1841,Z1841⟩,⟨(R Z2651 u56 56),Z5856,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u87 Z332 87),Z3825,(R Z7305 u16 16),(R u87 Z332 87)⟩,⟨(R u87 Z1189 87),Z4846,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2043,Z5379,Z2043,Z2043⟩,⟨(R u120 Z2867 120),Z6442,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u43 Z522 43),Z4120,(R Z7444 u92 92),(R u43 Z522 43)⟩,⟨(R Z1434 u26 26),(R (R Z4988 u26 26) u90 90),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2241 107),(R (R Z5589 u26 26) u90 90),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z6809,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3458,Z6966,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4452 u26 26) u90 90),(R Z7656 u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u64 Z1629 64),(R Z5137 u78 78),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2506 113),(R Z5729 u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z190,Z3672,(R (R Z7176 u16 16) u88 88),Z190⟩,⟨(R Z1065 u23 23),Z4750,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1880,Z5252,Z1880,Z1880⟩,⟨Z2678,(R Z6056 u88 88),Z2678,Z2678⟩⟩,⟨⟨Z366,Z3881,(R (R Z7336 u16 16) u88 88),Z366⟩,⟨(R (R Z1223 u23 23) u56 56),Z4875,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2080,Z5416,Z2080,Z2080⟩,⟨Z2942,(R Z6552 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z588 u16 16),(R Z4162 u78 78),(R (R Z7502 u88 88) u92 92),(R Z588 u16 16)⟩,⟨Z1494,Z5023,Z1494,Z1494⟩,⟨(R u107 Z2273 107),(R (R (R Z5609 u26 26) u90 90) u102 102),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u126 Z3205 126) u128 128),Z6848,(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,(R Z6992 u92 92),(R u65 Z64 65)⟩,⟨(R Z934 u90 90),Z4516,(R Z7682 u88 88),(R Z934 u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5159 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2528 49),(R Z5761 u102 102),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3719,Z7206,(R u65 Z239 65)⟩,⟨Z1103,Z4783,Z1103,Z1103⟩,⟨(R u109 Z1936 109),(R Z5287 u102 102),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2731,(R (R Z6248 u16 16) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z397,(R (R Z3997 u26 26) u90 90),(R Z7366 u16 16),Z397⟩,⟨Z1360,(R Z4916 u78 78),Z1360,Z1360⟩,⟨Z2155,Z5449,Z2155,Z2155⟩,⟨(R u43 Z3016 43),(R Z6732 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4224 u102 102),(R Z7567 u88 88),(R u45 Z628 45)⟩,⟨Z1519,Z5055,Z1519,Z1519⟩,⟨(R u109 Z2313 109),(R (R Z5632 u26 26) u90 90),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3270 64),(R Z6889 u88 88),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3582,Z7016,(R u65 Z117 65)⟩,⟨Z992,(R Z4592 u102 102),Z7769,Z992⟩,⟨(R Z1778 u102 102),(R Z5184 u78 78),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2576 49),Z5802,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3765,(R Z7249 u92 92),(R (R Z295 u78 78) u102 102)⟩,⟨Z1129,Z4806,Z1129,Z1129⟩,⟨Z1996,(R (R Z5345 u26 26) u90 90),Z1996,Z1996⟩,⟨Z2804,(R Z6356 u88 88),Z2804,Z2804⟩⟩,⟨⟨Z466,Z4048,Z7417,Z466⟩,⟨(R Z1407 u92 92),Z4955,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2223 43),(R Z5481 u102 102),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3067,Z6779,Z3067,Z3067⟩⟩,⟨⟨Z724,Z4294,(R Z7590 u92 92),Z724⟩,⟨Z1576,(R Z5081 u78 78),Z1576,Z1576⟩,⟨(R u45 Z2333 45),(R Z5664 u102 102),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3351,(R Z6919 u16 16),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3415,Z6941,(R u65 Z19 65)⟩,⟨Z813,(R (R Z4426 u26 26) u90 90),(R (R Z7643 u88 88) u92 92),Z813⟩,⟨Z1611,(R (R (R Z5120 u26 26) u78 78) u90 90),Z1611,Z1611⟩,⟨Z2483,Z5708,Z2483,Z2483⟩⟩,⟨⟨Z173,Z3633,(R Z7128 u92 92),Z173⟩,⟨Z1025,Z4700,Z1025,Z1025⟩,⟨Z1853,(R (R Z5235 u26 26) u90 90),Z1853,Z1853⟩,⟨(R u120 Z2659 120),Z5978,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u87 Z340 87),Z3845,(R (R Z7320 u16 16) u88 88),(R u87 Z340 87)⟩,⟨(R u87 Z1193 87),(R Z4851 u102 102),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2048,Z5384,Z2048,Z2048⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z6458 u88 88),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4132 u78 78),Z7453,(R u107 Z545 107)⟩,⟨Z1466,(R Z4994 u102 102),Z1466,Z1466⟩,⟨(R u43 Z2245 43),(R (R Z5593 u26 26) u90 90),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3143 109),(R Z6821 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3464,(R (R Z6972 u88 88) u92 92),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4468 u26 26) u90 90),(R Z7661 u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1636,(R Z5143 u78 78),Z1636,Z1636⟩,⟨(R u113 Z2511 113),Z5738,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z3680,(R Z7180 u16 16),Z194⟩,⟨(R u87 Z1072 87),(R (R (R Z4755 u26 26) u78 78) u90 90),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1885,Z5262,Z1885,Z1885⟩,⟨(R u49 Z2693 49),Z6066,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3888,(R (R Z7341 u16 16) u88 88),(R Z377 u16 16)⟩,⟨(R Z1227 u56 56),Z4886,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u120 Z2092 120),(R (R Z5434 u26 26) u90 90),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R (R Z2972 u26 26) u62 62),Z6616,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z596,(R Z4178 u78 78),(R Z7508 u88 88),Z596⟩,⟨Z1499,(R Z5031 u102 102),Z1499,Z1499⟩,⟨(R u107 Z2277 107),(R (R Z5614 u26 26) u90 90),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6852,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3524,(R Z6997 u92 92),(R u65 Z68 65)⟩,⟨(R Z958 u23 23),Z4536,Z7698,(R Z958 u23 23)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5165 u78 78) u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),Z5768,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z261,Z3733,Z7218,Z261⟩,⟨Z1107,Z4790,Z1107,Z1107⟩,⟨Z1949,Z5293,Z1949,Z1949⟩,⟨(R Z2757 u56 56),Z6296,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z404 u88 88),Z4004,Z7398,(R Z404 u88 88)⟩,⟨Z1365,(R (R Z4924 u26 26) u90 90),Z1365,Z1365⟩,⟨Z2178,(R Z5456 u102 102),Z2178,Z2178⟩,⟨(R u107 Z3031 107),(R Z6748 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u109 Z657 109),Z4236,(R Z7571 u88 88),(R u109 Z657 109)⟩,⟨Z1533,(R Z5061 u78 78),Z1533,Z1533⟩,⟨(R u109 Z2319 109),(R (R Z5638 u26 26) u90 90),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),(R Z6901 u16 16),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,Z7032,(R u65 Z130 65)⟩,⟨Z996,Z4612,Z7777,Z996⟩,⟨(R Z1782 u102 102),Z5198,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2591 49),Z5810,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3793,Z7261,(R (R Z299 u78 78) u102 102)⟩,⟨Z1139,Z4812,Z1139,Z1139⟩,⟨Z2003,(R (R Z5351 u26 26) u90 90),Z2003,Z2003⟩,⟨(R (R Z2812 u23 23) u56 56),Z6406,(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R Z484 u26 26),Z4064,(R Z7423 u88 88),(R Z484 u26 26)⟩,⟨(R Z1411 u92 92),Z4960,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2227 107),(R Z5487 u102 102),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3080,Z6784,Z3080,Z3080⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4318 u26 26) u90 90),Z7597,(R Z749 u16 16)⟩,⟨Z1584,(R Z5087 u78 78),Z1584,Z1584⟩,⟨(R u109 Z2356 109),Z5674,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3372,(R Z6923 u16 16),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,Z6950,(R u65 Z23 65)⟩,⟨Z823,(R (R Z4431 u26 26) u90 90),(R (R Z7647 u88 88) u92 92),Z823⟩,⟨(R u87 Z1615 87),(R (R (R Z5126 u26 26) u78 78) u90 90),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2490 49),Z5716,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z179,Z3641,Z7139,Z179⟩,⟨(R Z1038 u88 88),(R Z4733 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1862,(R (R (R Z5239 u26 26) u90 90) u102 102),Z1862,Z1862⟩,⟨(R u120 Z2665 120),(R Z5992 u92 92),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z353,Z3859,(R Z7324 u16 16),Z353⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z4860 u102 102),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2053,(R Z5396 u102 102),Z2053,Z2053⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z6476 u88 88),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4142 u78 78),Z7457,(R u107 Z554 107)⟩,⟨Z1471,Z5003,Z1471,Z1471⟩,⟨(R u43 Z2249 43),(R (R Z5599 u26 26) u90 90),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3151 109),(R Z6826 u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R Z6976 u88 88),(R u1 Z40 1)⟩,⟨(R Z905 u26 26),(R Z4484 u102 102),(R Z7667 u88 88),(R Z905 u26 26)⟩,⟨(R Z1646 u16 16),(R (R Z5149 u78 78) u102 102),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2518 113),Z5746,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3688,(R Z7185 u16 16),(R u65 Z221 65)⟩,⟨Z1095,(R Z4759 u78 78),Z1095,Z1095⟩,⟨Z1889,(R Z5269 u102 102),Z1889,Z1889⟩,⟨(R u113 Z2712 113),Z6072,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z381,Z3962,(R (R Z7354 u16 16) u92 92),Z381⟩,⟨(R Z1279 u26 26),(R Z4905 u78 78),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2097 u102 102),(R (R Z5438 u26 26) u90 90),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u126 Z2984 126),(R Z6719 u88 88),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z614 u92 92),Z4196,Z7531,(R Z614 u92 92)⟩,⟨Z1504,Z5037,Z1504,Z1504⟩,⟨(R u45 Z2300 45),(R (R Z5620 u26 26) u90 90),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3216 64),Z6861,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨Z87,Z3548,Z7003,Z87⟩,⟨(R u87 Z968 87),Z4552,(R Z7734 u92 92),(R u87 Z968 87)⟩,⟨Z1744,(R (R Z5171 u78 78) u102 102),Z1744,Z1744⟩,⟨(R u113 Z2552 113),Z5778,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z266,Z3756,(R Z7229 u88 88),Z266⟩,⟨Z1111,Z4794,Z1111,Z1111⟩,⟨Z1956,Z5300,Z1956,Z1956⟩,⟨(R u126 (R u120 Z2762 120) 126),(R Z6312 u92 92),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4016,Z7403,(R u1 Z414 1)⟩,⟨Z1384,Z4936,Z1384,Z1384⟩,⟨Z2204,Z5461,Z2204,Z2204⟩,⟨(R u107 Z3041 107),Z6753,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z664 109),Z4250,(R Z7575 u88 88),(R u109 Z664 109)⟩,⟨Z1547,(R Z5067 u78 78),Z1547,Z1547⟩,⟨(R u109 Z2324 109),(R (R Z5646 u26 26) u90 90),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3318,(R Z6907 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z152,Z3596,(R (R Z7056 u16 16) u88 88),Z152⟩,⟨Z1000,(R Z4628 u102 102),Z7783,Z1000⟩,⟨(R u107 Z1815 107),Z5207,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),(R Z5829 u102 102),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z307,Z3800,Z7279,Z307⟩,⟨(R Z1143 u88 88),(R (R Z4829 u26 26) u90 90),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2015,Z5363,Z2015,Z2015⟩,⟨(R u120 Z2818 120),Z6416,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4080,(R Z7428 u88 88),(R (R Z506 u78 78) u90 90)⟩,⟨Z1420,(R (R Z4979 u26 26) u90 90),Z1420,Z1420⟩,⟨(R u107 Z2233 107),Z5494,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z6794 u88 88),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z758,(R Z4340 u102 102),Z7601,Z758⟩,⟨Z1599,(R Z5093 u78 78),Z1599,Z1599⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5681 u102 102),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3382,(R Z6927 u16 16),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3452,Z6962,(R u65 Z27 65)⟩,⟨(R Z827 u78 78),(R (R (R Z4440 u26 26) u90 90) u102 102),(R Z7652 u88 88),(R Z827 u78 78)⟩,⟨Z1621,(R Z5131 u78 78),Z1621,Z1621⟩,⟨(R u49 Z2497 49),Z5722,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z186,Z3654,Z7152,Z186⟩,⟨Z1042,Z4741,Z1042,Z1042⟩,⟨Z1873,(R (R Z5244 u26 26) u90 90),Z1873,Z1873⟩,⟨(R u120 Z2671 120),(R Z6040 u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z359,Z3866,(R Z7330 u16 16),Z359⟩,⟨Z1213,(R Z4868 u102 102),Z1213,Z1213⟩,⟨Z2060,Z5402,Z2060,Z2060⟩,⟨(R u113 Z2928 113),(R Z6488 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z568,(R Z4156 u78 78),Z7464,Z568⟩,⟨Z1489,Z5012,Z1489,Z1489⟩,⟨(R u107 Z2269 107),(R (R Z5603 u26 26) u90 90),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3201 126),(R Z6839 u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,(R Z6980 u88 88),(R u1 Z44 1)⟩,⟨(R Z930 u90 90),Z4502,(R Z7673 u88 88),(R Z930 u90 90)⟩,⟨(R (R Z1675 u88 88) u128 128),(R Z5154 u78 78),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u49 Z2524 49),Z5755,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3712,(R Z7192 u92 92),(R u65 Z231 65)⟩,⟨Z1099,(R Z4767 u78 78),Z1099,Z1099⟩,⟨(R u45 Z1904 45),Z5280,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2719 113),Z6118,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z388,Z3984,(R (R Z7360 u16 16) u92 92),Z388⟩,⟨(R Z1302 u90 90),(R Z4912 u78 78),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5445,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2999,Z6723,Z2999,Z2999⟩⟩,⟨⟨Z618,Z4208,Z7535,Z618⟩,⟨Z1515,Z5044,Z1515,Z1515⟩,⟨(R u45 Z2309 45),(R (R (R Z5626 u26 26) u90 90) u102 102),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3258 u128 128),Z6870,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3560,Z7007,(R u1 Z101 1)⟩,⟨Z986,Z4568,(R Z7738 u92 92),Z986⟩,⟨Z1755,(R Z5177 u78 78),Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R Z5795 u102 102),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z273,Z3761,(R Z7235 u88 88),Z273⟩,⟨Z1115,Z4801,Z1115,Z1115⟩,⟨Z1964,(R (R Z5314 u26 26) u90 90),Z1964,Z1964⟩,⟨(R u126 (R u120 Z2775 120) 126),Z6320,(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4038,(R Z7413 u92 92),(R u65 Z440 65)⟩,⟨Z1398,Z4946,Z1398,Z1398⟩,⟨(R u43 Z2212 43),Z5475,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3052,(R (R Z6767 u16 16) u88 88),Z3052,Z3052⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4264 u26 26) u90 90),Z7580,(R Z693 u16 16)⟩,⟨(R (R Z1566 u78 78) u90 90),(R (R (R Z5075 u26 26) u78 78) u90 90),(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R u109 Z2328 109),Z5657,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3325,Z6911,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z161,Z3613,(R Z7070 u88 88),Z161⟩,⟨Z1004,(R Z4648 u102 102),Z7792,Z1004⟩,⟨Z1833,Z5212,Z1833,Z1833⟩,⟨(R u113 Z2617 113),Z5842,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3817,(R Z7298 u16 16),(R Z323 u23 23)⟩,⟨(R u87 Z1185 87),(R (R Z4833 u26 26) u90 90),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2021,(R Z5374 u102 102),Z2021,Z2021⟩,⟨(R u120 (R u87 Z2822 87) 120),Z6426,(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4098,(R Z7432 u88 88),(R (R Z511 u78 78) u90 90)⟩,⟨Z1430,(R (R (R Z4983 u26 26) u90 90) u102 102),Z1430,Z1430⟩,⟨(R u107 Z2237 107),Z5502,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3105,Z6800,Z3105,Z3105⟩⟩,⟨⟨Z774,Z4348,Z7614,Z774⟩,⟨(R u87 Z1603 87),(R Z5097 u78 78),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5687,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3392,Z6933,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3403,Z6938,(R u1 Z8 1)⟩,⟨Z810,Z4366,(R Z7636 u88 88),Z810⟩,⟨Z1608,(R (R (R Z5117 u26 26) u78 78) u90 90),Z1608,Z1608⟩,⟨Z2476,Z5695,Z2476,Z2476⟩⟩,⟨⟨Z166,Z3618,Z7098,Z166⟩,⟨Z1009,Z4682,Z7844,Z1009⟩,⟨Z1847,Z5217,Z1847,Z1847⟩,⟨Z2652,Z5861,Z2652,Z2652⟩⟩,⟨⟨(R u87 Z334 87),Z3830,(R Z7307 u16 16),(R u87 Z334 87)⟩,⟨(R u87 Z1190 87),Z4848,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2044,Z5381,Z2044,Z2044⟩,⟨(R u120 Z2869 120),(R Z6450 u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u43 Z528 43),(R Z4122 u78 78),(R Z7445 u92 92),(R u43 Z528 43)⟩,⟨(R Z1435 u26 26),(R (R Z4990 u26 26) u90 90),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2242,(R (R (R Z5590 u26 26) u90 90) u102 102),Z2242,Z2242⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6812,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3460,Z6967,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4458 u26 26) u90 90),(R Z7657 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1630,(R Z5139 u78 78),Z1630,Z1630⟩,⟨(R u113 Z2507 113),(R Z5731 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z191,Z3674,(R Z7177 u16 16),Z191⟩,⟨(R Z1068 u23 23),(R Z4751 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1882,Z5255,Z1882,Z1882⟩,⟨Z2681,(R Z6061 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z369,Z3885,(R (R Z7337 u16 16) u88 88),Z369⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z4878 u102 102),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u120 Z2081 120),(R (R Z5431 u26 26) u90 90),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2946,(R Z6558 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z590 u16 16),(R Z4166 u78 78),(R Z7503 u88 88),(R Z590 u16 16)⟩,⟨Z1495,Z5024,Z1495,Z1495⟩,⟨(R u107 Z2274 107),(R (R Z5610 u26 26) u90 90),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R u126 Z3206 126) u128 128),Z6849,(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3517,(R Z6993 u92 92),(R u65 Z65 65)⟩,⟨Z936,Z4520,(R Z7683 u88 88),Z936⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5160 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2529 49),(R Z5763 u102 102),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z244,Z3721,Z7207,Z244⟩,⟨Z1104,(R (R Z4786 u26 26) u90 90),Z1104,Z1104⟩,⟨(R Z1939 u102 102),(R Z5289 u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2734,(R (R Z6253 u16 16) u92 92),Z2734,Z2734⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z3998 u26 26) u90 90),(R Z7373 u16 16),(R Z400 u88 88)⟩,⟨Z1361,(R Z4918 u78 78),Z1361,Z1361⟩,⟨Z2175,Z5451,Z2175,Z2175⟩,⟨(R u43 Z3018 43),(R Z6736 u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u45 Z631 45),Z4230,(R (R Z7568 u88 88) u92 92),(R u45 Z631 45)⟩,⟨Z1521,(R Z5057 u78 78),Z1521,Z1521⟩,⟨(R u109 Z2315 109),(R (R Z5633 u26 26) u90 90),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3271 64),(R Z6891 u92 92),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3583,Z7017,(R u65 Z118 65)⟩,⟨Z993,Z4596,Z7770,Z993⟩,⟨(R Z1779 u102 102),(R Z5186 u78 78),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2579 49),Z5804,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3767,(R Z7250 u92 92),(R Z296 u102 102)⟩,⟨Z1130,Z4807,Z1130,Z1130⟩,⟨Z1997,(R (R Z5346 u26 26) u90 90),Z1997,Z1997⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z6364 u92 92),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z472,(R Z4052 u78 78),Z7418,Z472⟩,⟨(R Z1408 u92 92),Z4957,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2224 43),(R Z5482 u102 102),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u64 Z3070 64),Z6780,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4296,(R Z7593 u92 92),(R Z746 u16 16)⟩,⟨Z1578,(R Z5082 u78 78),Z1578,Z1578⟩,⟨(R u45 Z2334 45),Z5666,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3353,(R (R Z6920 u16 16) u88 88),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,Z6942,(R u65 Z20 65)⟩,⟨Z820,(R (R Z4428 u26 26) u90 90),(R (R Z7644 u88 88) u92 92),Z820⟩,⟨(R u87 Z1612 87),(R (R (R Z5121 u26 26) u78 78) u90 90),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R Z2484 u128 128),Z5711,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z175,Z3635,(R Z7129 u92 92),Z175⟩,⟨Z1031,Z4706,Z1031,Z1031⟩,⟨Z1856,(R (R Z5236 u26 26) u90 90),Z1856,Z1856⟩,⟨(R u120 Z2660 120),(R Z5982 u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u87 Z343 87),Z3847,(R Z7321 u16 16),(R u87 Z343 87)⟩,⟨(R u87 Z1194 87),Z4856,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2049,Z5385,Z2049,Z2049⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6460 u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4138 u26 26) u78 78) u90 90),Z7454,(R u107 Z547 107)⟩,⟨Z1467,Z4997,Z1467,Z1467⟩,⟨(R u43 Z2246 43),(R (R Z5595 u26 26) u90 90),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3145 109),(R Z6823 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,(R Z6973 u88 88),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4472,(R Z7662 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u64 Z1638 64),(R Z5145 u78 78),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2513 113),Z5740,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3682,(R Z7181 u16 16),(R u1 Z195 1)⟩,⟨(R u87 Z1083 87),(R Z4756 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1886,Z5263,Z1886,Z1886⟩,⟨(R u49 Z2694 49),Z6068,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3890,(R Z7344 u16 16),(R Z378 u16 16)⟩,⟨Z1254,Z4895,Z1254,Z1254⟩,⟨Z2093,(R (R (R Z5435 u26 26) u90 90) u102 102),Z2093,Z2093⟩,⟨(R u126 Z2973 126),Z6713,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z602,(R Z4180 u78 78),(R Z7509 u88 88),Z602⟩,⟨Z1500,(R Z5033 u102 102),Z1500,Z1500⟩,⟨(R u107 Z2278 107),(R (R Z5616 u26 26) u90 90),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3211,Z6853,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,(R Z6999 u92 92),(R u65 Z69 65)⟩,⟨(R Z959 u23 23),Z4542,Z7701,(R Z959 u23 23)⟩,⟨Z1731,(R (R Z5166 u78 78) u102 102),Z1731,Z1731⟩,⟨(R u113 Z2549 113),Z5771,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z262,Z3735,Z7219,Z262⟩,⟨Z1108,(R Z4791 u102 102),Z1108,Z1108⟩,⟨Z1950,Z5295,Z1950,Z1950⟩,⟨(R (R Z2758 u56 56) u62 62),Z6300,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨(R Z405 u88 88),Z4008,(R Z7399 u88 88),(R Z405 u88 88)⟩,⟨Z1371,Z4931,Z1371,Z1371⟩,⟨Z2201,Z5457,Z2201,Z2201⟩,⟨(R u107 Z3033 107),Z6749,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4241,(R Z7572 u88 88),(R u109 Z659 109)⟩,⟨(R Z1540 u26 26),(R Z5063 u78 78),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u109 Z2320 109),(R (R Z5640 u26 26) u90 90),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R (R Z3288 u56 56) u62 62) 64),Z6902,(R u64 (R (R Z3288 u56 56) u62 62) 64),(R u64 (R (R Z3288 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨Z139,Z3591,(R Z7043 u92 92),Z139⟩,⟨Z997,Z4620,Z7778,Z997⟩,⟨Z1784,Z5199,Z1784,Z1784⟩,⟨(R u113 Z2602 113),Z5815,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,Z3794,Z7265,Z300⟩,⟨Z1140,(R (R Z4826 u26 26) u90 90),Z1140,Z1140⟩,⟨Z2006,Z5353,Z2006,Z2006⟩,⟨(R u120 Z2815 120),(R Z6410 u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4070 u26 26) u90 90),(R (R Z7424 u88 88) u92 92),(R Z485 u26 26)⟩,⟨Z1412,Z4961,Z1412,Z1412⟩,⟨(R u107 Z2228 107),Z5488,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3092,Z6785,Z3092,Z3092⟩⟩,⟨⟨Z750,(R (R Z4320 u26 26) u90 90),Z7598,Z750⟩,⟨Z1585,(R (R (R Z5089 u26 26) u78 78) u90 90),Z1585,Z1585⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5675,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3373,(R Z6924 u16 16),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3436,Z6955,(R u65 Z24 65)⟩,⟨(R Z824 u78 78),(R (R Z4432 u26 26) u90 90),(R (R Z7648 u88 88) u92 92),(R Z824 u78 78)⟩,⟨(R u87 Z1616 87),(R Z5127 u78 78),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2491 49),(R Z5717 u102 102),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z182,Z3651,Z7140,Z182⟩,⟨(R Z1039 u92 92),Z4735,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1863,(R (R Z5240 u26 26) u90 90),Z1863,Z1863⟩,⟨(R u120 Z2666 120),Z5998,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z354,Z3860,(R Z7325 u16 16),Z354⟩,⟨(R (R u87 Z1198 87) u88 88),Z4863,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2054,Z5397,Z2054,Z2054⟩,⟨Z2893,(R Z6482 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z557 107),(R Z4144 u78 78),Z7458,(R u107 Z557 107)⟩,⟨Z1472,(R Z5004 u102 102),Z1472,Z1472⟩,⟨(R u43 Z2250 43),(R (R (R Z5600 u26 26) u90 90) u102 102),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 Z3189 126),Z6830,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,(R Z6977 u88 88),(R u1 Z41 1)⟩,⟨Z906,Z4490,(R Z7668 u88 88),Z906⟩,⟨Z1654,(R Z5150 u78 78),Z1654,Z1654⟩,⟨(R u113 Z2520 113),Z5751,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3707,(R Z7186 u16 16),(R u65 Z225 65)⟩,⟨Z1096,(R (R Z4760 u78 78) u102 102),Z1096,Z1096⟩,⟨Z1890,Z5271,Z1890,Z1890⟩,⟨(R u113 Z2713 113),Z6073,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z383,Z3976,(R (R Z7356 u16 16) u92 92),Z383⟩,⟨Z1292,(R Z4906 u78 78),Z1292,Z1292⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5440 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2986,Z6720,Z2986,Z2986⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4202 u26 26) u90 90),Z7532,(R Z615 u92 92)⟩,⟨Z1506,Z5039,Z1506,Z1506⟩,⟨(R u45 Z2301 45),(R (R Z5622 u26 26) u90 90),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3218 64),Z6863,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3550,Z7004,(R u1 Z89 1)⟩,⟨(R u87 Z969 87),Z4556,(R Z7735 u92 92),(R u87 Z969 87)⟩,⟨Z1745,(R Z5172 u78 78),Z1745,Z1745⟩,⟨(R u113 Z2553 113),Z5787,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z267,Z3758,(R Z7230 u88 88),Z267⟩,⟨Z1112,Z4796,Z1112,Z1112⟩,⟨Z1959,Z5302,Z1959,Z1959⟩,⟨(R u126 Z2769 126),Z6314,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4020 u102 102),Z7406,(R u1 Z423 1)⟩,⟨Z1385,(R (R Z4939 u26 26) u90 90),Z1385,Z1385⟩,⟨Z2205,Z5463,Z2205,Z2205⟩,⟨(R u107 Z3042 107),Z6756,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z665 u78 78),Z4252,(R Z7576 u88 88),(R Z665 u78 78)⟩,⟨(R u126 Z1549 126),(R Z5068 u78 78),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u109 Z2325 109),(R (R Z5651 u26 26) u90 90),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3320,Z6908,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z158,Z3598,(R Z7059 u16 16),Z158⟩,⟨Z1001,(R Z4632 u102 102),Z7785,Z1001⟩,⟨(R u107 Z1818 107),(R (R Z5209 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),(R Z5836 u102 102),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z309,Z3810,(R Z7294 u16 16),Z309⟩,⟨(R Z1144 u88 88),(R (R (R Z4830 u26 26) u90 90) u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2017,Z5368,Z2017,Z2017⟩,⟨(R u120 Z2819 120),Z6418,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z507 u78 78),Z4084,(R Z7429 u88 88),(R Z507 u78 78)⟩,⟨Z1421,(R (R Z4980 u26 26) u90 90),Z1421,Z1421⟩,⟨(R u107 Z2234 107),Z5496,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3102 u92 92),(R Z6796 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z764,Z4342,Z7602,Z764⟩,⟨(R u87 Z1600 87),(R (R Z5094 u78 78) u102 102),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5682 u102 102),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3385,(R Z6928 u16 16),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3454,Z6963,(R u65 Z28 65)⟩,⟨(R Z829 u78 78),(R (R Z4444 u26 26) u90 90),(R Z7653 u88 88),(R Z829 u78 78)⟩,⟨Z1625,(R Z5132 u78 78),Z1625,Z1625⟩,⟨(R u49 Z2499 49),Z5724,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z187,Z3656,(R Z7173 u16 16),Z187⟩,⟨Z1062,(R Z4743 u102 102),Z1062,Z1062⟩,⟨Z1875,(R (R Z5246 u26 26) u90 90),Z1875,Z1875⟩,⟨(R u120 Z2672 120),Z6044,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z360,Z3868,(R (R (R Z7333 u16 16) u88 88) u92 92),Z360⟩,⟨Z1215,Z4870,Z1215,Z1215⟩,⟨Z2062,Z5403,Z2062,Z2062⟩,⟨(R u113 Z2930 113),(R Z6537 u92 92),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z579,(R (R Z4158 u78 78) u102 102),Z7484,Z579⟩,⟨Z1490,(R Z5013 u102 102),Z1490,Z1490⟩,⟨(R u107 Z2270 107),(R (R Z5605 u26 26) u90 90),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3202 126),(R Z6840 u92 92),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,(R Z6982 u92 92),(R u1 Z45 1)⟩,⟨(R Z931 u90 90),Z4504,(R Z7675 u88 88),(R Z931 u90 90)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z5156 u78 78),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2525 49),Z5756,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3715,Z7193,(R u65 Z232 65)⟩,⟨Z1100,Z4769,Z1100,Z1100⟩,⟨(R u45 Z1905 45),Z5282,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2720 113),Z6182,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z390,Z3988,(R Z7362 u16 16),Z390⟩,⟨(R Z1304 u90 90),(R (R Z4913 u78 78) u102 102),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5446 u102 102),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3005 43),Z6724,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u45 Z622 45),Z4212,Z7536,(R u45 Z622 45)⟩,⟨Z1516,Z5046,Z1516,Z1516⟩,⟨(R u45 Z2310 45),(R (R (R Z5627 u26 26) u90 90) u102 102),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3260 u128 128),Z6871,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,Z7012,(R u1 Z104 1)⟩,⟨Z989,Z4572,(R Z7741 u92 92),Z989⟩,⟨Z1756,(R Z5178 u78 78),Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z5796,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z276,Z3762,Z7239,Z276⟩,⟨Z1126,Z4802,Z1126,Z1126⟩,⟨Z1965,(R (R Z5341 u26 26) u90 90),Z1965,Z1965⟩,⟨(R u126 Z2778 126),Z6332,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4039,Z7414,(R u65 Z449 65)⟩,⟨Z1399,Z4949,Z1399,Z1399⟩,⟨(R u43 Z2214 43),Z5476,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 Z3059 64),(R Z6770 u16 16),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4268,Z7584,(R Z694 u16 16)⟩,⟨Z1572,(R Z5078 u78 78),Z1572,Z1572⟩,⟨Z2329,Z5658,Z2329,Z2329⟩,⟨Z3327,Z6913,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z162,Z3614,Z7073,Z162⟩,⟨Z1005,Z4663,Z7810,Z1005⟩,⟨Z1837,Z5213,Z1837,Z1837⟩,⟨Z2628,Z5844,Z2628,Z2628⟩⟩,⟨⟨Z328,Z3818,(R Z7299 u16 16),Z328⟩,⟨(R u87 Z1186 87),(R (R Z4835 u26 26) u90 90),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2026,Z5375,Z2026,Z2026⟩,⟨(R u120 (R u87 Z2823 87) 120),Z6430,(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z512,Z4100,(R Z7434 u92 92),Z512⟩,⟨Z1431,(R (R Z4984 u26 26) u90 90),Z1431,Z1431⟩,⟨(R u107 Z2238 107),Z5507,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3119 45),Z6801,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z775,Z4350,Z7625,Z775⟩,⟨Z1604,(R Z5099 u78 78),Z1604,Z1604⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5688,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3393,(R Z6934 u88 88),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3412,Z6939,(R u1 Z9 1)⟩,⟨Z811,Z4368,(R Z7639 u88 88),Z811⟩,⟨(R u87 Z1609 87),(R (R (R Z5118 u26 26) u78 78) u90 90),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨Z2479,Z5697,Z2479,Z2479⟩⟩,⟨⟨Z167,Z3620,(R Z7109 u88 88),Z167⟩,⟨Z1018,Z4684,Z1018,Z1018⟩,⟨Z1849,Z5219,Z1849,Z1849⟩,⟨(R Z2653 u56 56),Z5953,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z335,Z3842,(R (R Z7308 u16 16) u88 88),Z335⟩,⟨(R u87 Z1191 87),Z4849,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2046,(R Z5382 u102 102),Z2046,Z2046⟩,⟨(R u120 Z2872 120),(R (R Z6454 u88 88) u92 92),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4124 u78 78),(R Z7449 u92 92),(R u43 Z531 43)⟩,⟨(R Z1437 u26 26),Z4991,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2243 43),(R (R Z5591 u26 26) u90 90),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z6819 u88 88) u92 92),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3462,Z6969,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4460 u26 26) u90 90),(R Z7658 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u64 Z1632 64),(R (R Z5140 u78 78) u102 102),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2508 113),Z5732,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z192,Z3675,(R (R Z7178 u16 16) u92 92),Z192⟩,⟨(R u87 Z1070 87),(R Z4752 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1883,Z5257,Z1883,Z1883⟩,⟨(R u49 Z2682 49),(R Z6062 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z372,Z3886,(R (R Z7338 u16 16) u88 88),Z372⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z4880 u102 102),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u120 Z2083 120),(R (R Z5432 u26 26) u90 90),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z6560 u92 92),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4168 u78 78),(R Z7504 u88 88),(R Z591 u16 16)⟩,⟨Z1497,Z5026,Z1497,Z1497⟩,⟨(R u107 Z2275 107),(R (R Z5611 u26 26) u90 90),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u126 Z3207 126) u128 128),Z6850,(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3519,(R Z6994 u92 92),(R u65 Z66 65)⟩,⟨Z956,(R Z4524 u102 102),(R Z7685 u88 88),Z956⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5162 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2530 49),(R Z5765 u102 102),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,Z3722,(R Z7215 u88 88),Z247⟩,⟨Z1105,Z4788,Z1105,Z1105⟩,⟨Z1944,(R Z5291 u102 102),Z1944,Z1944⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z6261 u16 16),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z3999 u26 26) u90 90),(R Z7377 u16 16),(R Z402 u88 88)⟩,⟨Z1362,(R Z4920 u78 78),Z1362,Z1362⟩,⟨Z2176,Z5453,Z2176,Z2176⟩,⟨(R u43 Z3019 43),Z6739,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u45 Z633 45),Z4232,(R Z7569 u88 88),(R u45 Z633 45)⟩,⟨Z1522,(R Z5058 u78 78),Z1522,Z1522⟩,⟨(R u109 Z2316 109),(R (R Z5635 u26 26) u90 90),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3274 64),Z6892,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3585,Z7018,(R u65 Z126 65)⟩,⟨Z994,Z4600,Z7773,Z994⟩,⟨(R Z1780 u102 102),(R Z5191 u78 78),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2587 49),Z5806,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3773,(R Z7253 u92 92),(R (R Z297 u78 78) u102 102)⟩,⟨Z1131,Z4808,Z1131,Z1131⟩,⟨Z1999,(R (R Z5347 u26 26) u90 90),Z1999,Z1999⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z6402 u88 88),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z477,Z4056,Z7419,Z477⟩,⟨(R Z1409 u92 92),(R Z4958 u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2225 43),(R Z5483 u102 102),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3071 64),(R Z6781 u88 88),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4302,(R Z7594 u92 92),(R Z747 u16 16)⟩,⟨Z1579,(R Z5083 u78 78),Z1579,Z1579⟩,⟨(R u45 Z2336 45),(R Z5672 u102 102),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3357,(R Z6921 u16 16),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,Z6944,(R u65 Z21 65)⟩,⟨Z821,(R (R Z4429 u26 26) u90 90),(R (R Z7645 u88 88) u92 92),Z821⟩,⟨(R u87 Z1613 87),(R (R (R Z5122 u26 26) u78 78) u90 90),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R Z2485 u128 128),Z5712,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z176,Z3637,Z7137,Z176⟩,⟨(R (R Z1036 u88 88) u92 92),Z4708,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1858,(R (R Z5237 u26 26) u90 90),Z1858,Z1858⟩,⟨(R u120 Z2661 120),(R Z5983 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u87 Z346 87),Z3849,(R (R Z7322 u16 16) u92 92),(R u87 Z346 87)⟩,⟨(R (R u87 Z1195 87) u88 88),Z4858,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2050,Z5389,Z2050,Z2050⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z6462 u88 88),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4139 u26 26) u78 78) u90 90),Z7455,(R u107 Z548 107)⟩,⟨Z1468,Z4999,Z1468,Z1468⟩,⟨(R u43 Z2247 43),(R (R Z5597 u26 26) u90 90),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3147 109),(R Z6824 u88 88),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3467,(R Z6974 u88 88),(R u1 Z38 1)⟩,⟨Z883,Z4476,(R Z7663 u88 88),Z883⟩,⟨(R u64 Z1640 64),(R Z5147 u78 78),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2515 113),Z5742,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3683,(R Z7182 u16 16),(R u1 Z200 1)⟩,⟨(R u87 Z1084 87),(R Z4757 u78 78),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1887,Z5265,Z1887,Z1887⟩,⟨(R u49 Z2700 49),Z6069,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3892,(R Z7345 u16 16),(R Z379 u16 16)⟩,⟨(R Z1276 u26 26),Z4902,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u120 Z2094 120),(R (R Z5436 u26 26) u90 90),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u126 Z2978 126),(R Z6715 u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z609,(R Z4188 u78 78),(R Z7522 u92 92),Z609⟩,⟨Z1501,(R Z5035 u102 102),Z1501,Z1501⟩,⟨Z2294,(R (R (R Z5617 u26 26) u90 90) u102 102),Z2294,Z2294⟩,⟨(R u64 Z3213 64),Z6857,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3546,Z7001,(R u65 Z70 65)⟩,⟨Z960,Z4544,Z7708,Z960⟩,⟨Z1742,(R (R Z5167 u78 78) u102 102),Z1742,Z1742⟩,⟨(R u113 Z2550 113),Z5774,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z263,Z3737,(R Z7227 u88 88),Z263⟩,⟨Z1109,Z4792,Z1109,Z1109⟩,⟨Z1953,Z5297,Z1953,Z1953⟩,⟨(R Z2759 u62 62),(R Z6304 u88 88),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z406,Z4010,(R Z7401 u92 92),Z406⟩,⟨Z1375,Z4932,Z1375,Z1375⟩,⟨Z2202,Z5458,Z2202,Z2202⟩,⟨(R u107 Z3035 107),Z6751,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u109 Z660 109),Z4243,(R Z7573 u88 88),(R u109 Z660 109)⟩,⟨(R (R Z1541 u26 26) u62 62),(R Z5064 u78 78),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u109 Z2322 109),(R (R Z5642 u26 26) u90 90),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),Z6904,(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩⟩,⟨⟨⟨Z141,Z3593,Z7045,Z141⟩,⟨Z998,(R Z4624 u102 102),Z7779,Z998⟩,⟨(R u43 Z1789 43),Z5202,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),(R Z5820 u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z304,Z3795,Z7267,Z304⟩,⟨Z1141,(R (R Z4827 u26 26) u90 90),Z1141,Z1141⟩,⟨Z2008,Z5354,Z2008,Z2008⟩,⟨(R u120 Z2816 120),(R Z6412 u92 92),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z489,(R (R Z4072 u26 26) u90 90),(R Z7425 u88 88),Z489⟩,⟨Z1418,Z4963,Z1418,Z1418⟩,⟨(R u107 Z2229 107),Z5491,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3099 u128 128),Z6787,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z753,Z4322,Z7599,Z753⟩,⟨Z1588,(R Z5090 u78 78),Z1588,Z1588⟩,⟨(R u126 (R u109 Z2361 109) 126),Z5679,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3375,(R Z6925 u16 16),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3439,(R Z6959 u88 88),(R u65 Z25 65)⟩,⟨(R Z825 u78 78),(R (R Z4436 u26 26) u90 90),(R (R Z7649 u88 88) u92 92),(R Z825 u78 78)⟩,⟨Z1617,(R Z5129 u78 78),Z1617,Z1617⟩,⟨(R u49 Z2495 49),Z5719,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z184,Z3652,Z7141,Z184⟩,⟨(R (R Z1040 u88 88) u92 92),Z4736,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1869,(R (R Z5241 u26 26) u90 90),Z1869,Z1869⟩,⟨(R u120 Z2667 120),Z6034,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z356,Z3861,(R Z7327 u16 16),Z356⟩,⟨(R (R u87 Z1199 87) u88 88),Z4865,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2056,Z5398,Z2056,Z2056⟩,⟨(R u49 Z2902 49),(R Z6484 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z559,(R Z4148 u78 78),Z7459,Z559⟩,⟨Z1473,Z5006,Z1473,Z1473⟩,⟨(R u43 Z2251 43),(R (R Z5601 u26 26) u90 90),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 Z3191 126),Z6831,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3493,(R Z6978 u88 88),(R u1 Z42 1)⟩,⟨(R Z907 u26 26),Z4492,(R Z7669 u88 88),(R Z907 u26 26)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z5151 u78 78),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2521 113),(R Z5753 u102 102),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3708,Z7189,(R u65 Z226 65)⟩,⟨Z1097,(R Z4763 u78 78),Z1097,Z1097⟩,⟨(R u45 Z1892 45),Z5274,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),Z6085,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z384,(R Z3978 u78 78),(R (R Z7357 u16 16) u92 92),Z384⟩,⟨Z1293,(R (R (R Z4908 u26 26) u78 78) u90 90),Z1293,Z1293⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5442 u26 26) u90 90),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u126 Z2989 126),(R Z6721 u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4204 u26 26) u90 90),Z7533,(R Z616 u92 92)⟩,⟨Z1513,Z5041,Z1513,Z1513⟩,⟨(R u45 Z2306 45),(R (R Z5624 u26 26) u90 90),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3220 64),Z6864,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3553,Z7005,(R u1 Z91 1)⟩,⟨(R u87 Z979 87),(R Z4558 u102 102),(R Z7736 u92 92),(R u87 Z979 87)⟩,⟨Z1749,(R Z5173 u78 78),Z1749,Z1749⟩,⟨(R u113 Z2554 113),(R Z5791 u102 102),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z268,Z3759,(R Z7233 u88 88),Z268⟩,⟨Z1113,Z4798,Z1113,Z1113⟩,⟨Z1961,Z5306,Z1961,Z1961⟩,⟨(R u126 (R u120 Z2771 120) 126),Z6316,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z429,Z4032,(R Z7411 u88 88),Z429⟩,⟨Z1386,Z4940,Z1386,Z1386⟩,⟨Z2206,(R Z5473 u102 102),Z2206,Z2206⟩,⟨(R u107 Z3044 107),Z6758,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z688,(R (R Z4262 u26 26) u90 90),(R Z7578 u92 92),Z688⟩,⟨(R u126 Z1554 126),(R Z5070 u78 78),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u109 Z2326 109),Z5654,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3321,Z6909,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z159,Z3601,(R Z7062 u16 16),Z159⟩,⟨Z1002,(R Z4640 u102 102),Z7787,Z1002⟩,⟨(R u107 Z1827 107),Z5210,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2614 113),Z5838,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z315,Z3811,(R (R Z7295 u16 16) u88 88),Z315⟩,⟨(R Z1145 u88 88),(R (R Z4831 u26 26) u90 90),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2018,Z5370,Z2018,Z2018⟩,⟨(R u120 (R u87 Z2820 87) 120),Z6420,(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4088,(R Z7430 u88 88),(R (R Z508 u78 78) u90 90)⟩,⟨Z1422,(R (R Z4981 u26 26) u90 90),Z1422,Z1422⟩,⟨(R u107 Z2235 107),Z5498,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3103 u92 92) u128 128),Z6797,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z772,Z4344,Z7603,Z772⟩,⟨Z1601,(R Z5095 u78 78),Z1601,Z1601⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5684 u102 102),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3388,(R Z6929 u16 16),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3455,Z6964,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4448 u26 26) u90 90),(R Z7654 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1626,(R Z5133 u78 78),Z1626,Z1626⟩,⟨(R u49 Z2503 49),(R Z5725 u102 102),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z188,Z3660,(R Z7174 u16 16),Z188⟩,⟨(R Z1063 u23 23),Z4745,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1876,Z5249,Z1876,Z1876⟩,⟨(R u120 Z2673 120),Z6050,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z363,Z3875,(R (R Z7334 u16 16) u88 88),Z363⟩,⟨Z1218,Z4871,Z1218,Z1218⟩,⟨Z2064,Z5409,Z2064,Z2064⟩,⟨(R u113 Z2934 113),(R Z6538 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4160 u78 78) u102 102),(R Z7489 u88 88),(R Z586 u16 16)⟩,⟨Z1492,Z5015,Z1492,Z1492⟩,⟨(R u107 Z2271 107),(R (R Z5607 u26 26) u90 90),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3203 126),(R Z6842 u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,Z6983,(R u65 Z62 65)⟩,⟨Z932,Z4512,(R Z7676 u88 88),Z932⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R Z5157 u78 78) u102 102),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2526 49),Z5758,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,Z7195,(R u65 Z233 65)⟩,⟨Z1101,(R (R Z4771 u26 26) u90 90),Z1101,Z1101⟩,⟨(R u109 Z1930 109),Z5284,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2725 113),(R Z6236 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z392,Z3990,(R Z7364 u16 16),Z392⟩,⟨(R Z1305 u90 90),(R Z4914 u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5447,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3009 43),Z6725,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u45 Z625 45),Z4216,Z7537,(R u45 Z625 45)⟩,⟨Z1517,Z5048,Z1517,Z1517⟩,⟨(R u45 Z2311 45),(R (R (R Z5629 u26 26) u90 90) u102 102),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3261 u128 128),Z6872,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,Z7013,(R u65 Z115 65)⟩,⟨Z990,Z4580,(R Z7744 u92 92),Z990⟩,⟨Z1771,(R Z5180 u78 78),Z1771,Z1771⟩,⟨(R u113 Z2558 113),Z5799,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z285,Z3763,Z7240,Z285⟩,⟨Z1127,Z4804,Z1127,Z1127⟩,⟨Z1967,(R (R Z5342 u26 26) u90 90),Z1967,Z1967⟩,⟨Z2787,Z6350,Z2787,Z2787⟩⟩,⟨⟨Z459,Z4040,Z7415,Z459⟩,⟨Z1403,(R (R Z4953 u26 26) u90 90),Z1403,Z1403⟩,⟨(R u43 Z2216 43),Z5478,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u64 Z3063 64),(R Z6772 u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4276,(R Z7588 u92 92),(R Z695 u16 16)⟩,⟨Z1573,(R Z5079 u78 78),Z1573,Z1573⟩,⟨(R u45 Z2330 45),Z5660,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3328,Z6914,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z163,Z3615,Z7086,Z163⟩,⟨Z1006,Z4670,Z7813,Z1006⟩,⟨Z1838,(R Z5214 u102 102),Z1838,Z1838⟩,⟨Z2648,Z5851,Z2648,Z2648⟩⟩,⟨⟨(R u87 Z329 87),Z3820,(R Z7300 u16 16),(R u87 Z329 87)⟩,⟨(R u87 Z1187 87),(R (R Z4837 u26 26) u90 90),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2032,Z5376,Z2032,Z2032⟩,⟨(R u87 Z2828 87),Z6434,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u43 Z516 43),Z4104,Z7436,(R u43 Z516 43)⟩,⟨Z1432,(R (R Z4985 u26 26) u90 90),Z1432,Z1432⟩,⟨(R u107 Z2239 107),(R (R Z5587 u26 26) u90 90),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3121 45),(R Z6806 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z776,Z4352,(R (R Z7633 u88 88) u92 92),Z776⟩,⟨Z1605,(R Z5101 u78 78),Z1605,Z1605⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5690,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3394,Z6935,Z3394,Z3394⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38273 ok38273)
