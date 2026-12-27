import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s25735 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658067553) (lf 57349) (lf 57349)) (node (lf 127005875314855) (lf 900803493189877784) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503843527) (lf 1004392885984198664) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 1098976173398310960) (lf 16040911047) (lf 16040911047))) (node (node (lf 92919001391241) (lf 3227973) (lf 92919001391241) (lf 92919001391241)) (node (lf 8707709974640019669132) (lf 100067101294620) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644899552838074382) (lf 936823494652854280) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130307900154029) (lf 1099005860212703288) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175854089) (lf 3383707) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987297813) (lf 1135043453861691420) (lf 64324987297813) (lf 64324987297813)) (node (lf 729159) (lf 7674584206371291693076) (lf 729159) (lf 729159)) (lf 132507057856721)) (node (node (lf 10671579275) (lf 116561319559252) (lf 10671579275) (lf 10671579275)) (node (lf 16980091061) (lf 1116988373153349678) (lf 16980091061) (lf 16980091061)) (node (lf 8389402717) (lf 882795695508586532) (lf 8389402717) (lf 8389402717)) (lf 113643491687329514818043960))) (node (node (node (lf 872488965) (lf 3375389) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 1135001674298916888) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668971721) (lf 1044957720103157796) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789404873) (lf 1062963868517138480) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403045515) (lf 3473749) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122137102) (lf 1080959575597105180) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843434573) (lf 7674584201973245181964) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856700463) (lf 8707908152260916215888) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114358941221000) (lf 900827138058944536) (lf 114358941221000) (lf 114358941221000)) (node (lf 93696104730989123407757334) (lf 1134993975838244894) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023647) (lf 846758097833099284) (lf 2023647) (lf 2023647)) (lf 66528306159701)) (node (node (lf 8191210140077751713934) (lf 810727101253779472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325175) (lf 1135006070466150452) (lf 17114325175) (lf 17114325175)) (node (lf 2089183) (lf 91268055433254) (lf 2089183) (lf 2089183)) (lf 8523833451))) (node (node (node (lf 11074183301) (lf 3244331) (lf 11074183301) (lf 11074183301)) (node (lf 89464347826477860678582280) (lf 1116976278525444120) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8634004080183119200394) (lf 122607492923442) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052579048063144) (lf 855781794325708850) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 95117487743109) (lf 3260771) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583703081) (lf 1144014369366392860) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192721) (lf 1044912086343614476) (lf 62128917192721) (lf 62128917192721)) (lf 131407411798191)) (node (node (lf 117110136316053) (lf 13087014940) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639465) (lf 9298239969427482083368) (lf 3825639465) (lf 3825639465)) (node (lf 14564368585) (lf 7674593222366639472676) (lf 14564368585) (lf 14564368585)) (lf 136905641205941)) (node (node (lf 794649) (lf 9150296708473952649232) (lf 794649) (lf 794649)) (node (lf 466993) (lf 927853679867445324) (lf 466993) (lf 466993)) (node (lf 1990851) (lf 8560226090190170095654) (lf 1990851) (lf 1990851)) (lf 139104664527037))) (node (node (node (lf 13356032135) (lf 3522869) (lf 13356032135) (lf 13356032135)) (node (lf 11611234443) (lf 1144001175226662940) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 6051198663690790535176) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 1062952873400696888) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113809185431687) (lf 3252619) (lf 113809185431687) (lf 113809185431687)) (node (lf 31339638579237) (lf 113256140750876) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728707) (lf 9003056020057410568204) (lf 1728707) (lf 1728707)) (lf 70926084202545)) (node (node (lf 12282159251) (lf 1135014320159031342) (lf 12282159251) (lf 12282159251)) (node (lf 12819259563) (lf 138550008840288) (lf 12819259563) (lf 12819259563)) (node (lf 2056413) (lf 1098968476816900132) (lf 2056413) (lf 2056413)) (lf 16712130791)) (node (node (lf 125906229502117) (lf 8855355968876922372112) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377215173) (lf 1080980466318442580) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 93467078754346) (lf 16443613413) (lf 16443613413)) (lf 1148555360443547838)))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 1106053) (lf 1106053)) (node (lf 127005875298439) (lf 83569326391320) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 1044957718224109576) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 107756703383600) (lf 1908841) (lf 1908841))) (node (node (lf 6198790635083801870468) (lf 3408201) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 34637904994347) (lf 116559775957020) (lf 34637904994347) (lf 34637904994347)) (node (lf 131405532717255) (lf 1044909887320424456) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091597) (lf 130850474541112) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44533509398541) (lf 3506559) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702322573477) (lf 1080958479173025822) (lf 134702322573477) (lf 134702322573477)) (node (lf 581655) (lf 7231871355800711905300) (lf 581655) (lf 581655)) (lf 132507124990160)) (node (node (lf 1946329101) (lf 139646433230883) (lf 1946329101) (lf 1946329101)) (node (lf 1564735) (lf 9298276001523035996206) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 1044925282094219300) (lf 6241820701) (lf 6241820701)) (lf 136905641238745))) (node (node (node (lf 2483134469) (lf 3195173) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 6715425574329711493144) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560226109437932765320) (lf 122606553399332) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608430249) (lf 1062977062656868400) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624500363) (lf 3424599) (lf 13624500363) (lf 13624500363)) (node (lf 131404458746023) (lf 927840484519739420) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192783) (lf 747674507715854348) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332567834670) (lf 8781713142954398154832) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10403094675) (lf 1135014318682636312) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161190) (lf 783718700582027304) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023575) (lf 1098959680723943444) (lf 2023575) (lf 2023575)) (lf 66528306045013)) (node (node (lf 6509813789) (lf 927820693310242832) (lf 6509813789) (lf 6509813789)) (node (lf 105015642808479) (lf 1080963973644025910) (lf 105015642808479) (lf 105015642808479)) (node (lf 876645) (lf 846767993437749286) (lf 876645) (lf 876645)) (lf 2072827))) (node (node (node (lf 1105927) (lf 3440943) (lf 1105927) (lf 1105927)) (node (lf 128104447385737) (lf 94568603435036) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 122608297689144) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052578913616040) (lf 8560226096787239862322) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 774698310208405636) (lf 3211625) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 63225610018867) (lf 109957605818396) (lf 63225610018867) (lf 63225610018867)) (node (lf 114912858316945) (lf 8560090967907697573900) (lf 114912858316945) (lf 114912858316945)) (lf 9372026984762366017742)) (node (node (lf 7822230218758660702340) (lf 139651063988252) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825541145) (lf 1135002775152721966) (lf 3825541145) (lf 3825541145)) (node (lf 14564270233) (lf 6567806592340562624548) (lf 14564270233) (lf 14564270233)) (lf 139104664330421)) (node (node (lf 352291) (lf 6715398548333900709904) (lf 352291) (lf 352291)) (node (lf 565315) (lf 1117004865827766348) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 1062940780115361830) (lf 7852597349) (lf 7852597349)) (lf 1139548161054572732))) (node (node (node (lf 79791760605869320014209030) (lf 3506487) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15771984011) (lf 819747494782369820) (lf 15771984011) (lf 15771984011)) (node (lf 8707800064226900869260) (lf 7231790284410349322248) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930661) (lf 1071961172301299768) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 96217938911371) (lf 3449251) (lf 96217938911371) (lf 96217938911371)) (node (lf 29140480991253) (lf 1144027563506122780) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 1098955283483230220) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 70926084186161)) (node (node (lf 6715326495144419672198) (lf 1135014320695902262) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1126004373065187498) (lf 1144046258291196016) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056415) (lf 8781451909986754379812) (lf 2056415) (lf 2056415)) (lf 17114783975)) (node (node (lf 1026919682631049348) (lf 1080943082923098128) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412670172896167502018) (lf 9372026969911710318676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 882798994043469866) (lf 16443547813) (lf 16443547813)) (lf 70927023841401)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 1035927981128999046) (lf 1143997876691763224) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 99135164195684672269221896) (lf 1004396186398179364) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642281) (lf 134148203675696) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7379454317793767399556) (lf 3359055) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941189316623) (lf 138550008840220) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297862) (lf 1071931486695702536) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127590573) (lf 936853184688291902) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114908697059469) (lf 107212047613968) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322458773) (lf 900806793335734302) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827033) (lf 846758097833033748) (lf 1827033) (lf 1827033)) (lf 7852679219)) (node (node (lf 85837127663780156267462668) (lf 1144052856904466556) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228243487) (lf 9150404814656219037748) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 765703199876530214) (lf 16980353237) (lf 16980353237)) (lf 1121531563521933528))) (node (node (node (lf 4630814725) (lf 3162407) (lf 4630814725) (lf 4630814725)) (node (lf 31338833158153) (lf 9150404799263056248856) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 14965735472) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 129750962896944) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81000833945388945089052676) (lf 3408225) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1071961176664260774) (lf 1116991671687872540) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843418185) (lf 747674512547692556) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735783) (lf 8781713156148537688168) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46732801155093) (lf 107214061027356) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655861) (lf 9150395800859894513704) (lf 3825655861) (lf 3825655861)) (node (lf 5973385289) (lf 846758102396534804) (lf 5973385289) (lf 5973385289)) (lf 136905641320661)) (node (node (lf 6509813777) (lf 1116971880478375952) (lf 6509813777) (lf 6509813777)) (node (lf 1144019320927797406) (lf 918844281589432392) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1925349) (lf 1044926379994841126) (lf 1925349) (lf 1925349)) (lf 2056435))) (node (node (node (lf 9597689991) (lf 3178801) (lf 9597689991) (lf 9597689991)) (node (lf 127554691580040) (lf 900806791724777500) (lf 127554691580040) (lf 127554691580040)) (node (lf 130306155323595) (lf 14161018936) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040960235) (lf 1044932978675613746) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863667727) (lf 3244397) (lf 43433863667727) (lf 43433863667727)) (node (lf 133602945179827) (lf 1144024264971190300) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912724066449) (lf 936825693676175372) (lf 114912724066449) (lf 114912724066449)) (lf 9372026984762097385646)) (node (node (lf 3691192343) (lf 107213658783784) (lf 3691192343) (lf 3691192343)) (node (lf 12819341483) (lf 109962706288712) (lf 12819341483) (lf 12819341483)) (node (lf 1007709) (lf 9002776810074652622884) (lf 1007709) (lf 1007709)) (lf 9150688575524852891828)) (node (node (lf 10773348921001831055364) (lf 9371729694952907980816) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663171) (lf 954876377143345230) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 93467078688810) (lf 7315693637) (lf 7315693637)) (lf 2089087))) (node (node (node (lf 92919001325703) (lf 3375425) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304812884139) (lf 954855485616750620) (lf 130304812884139) (lf 130304812884139)) (node (lf 1695823) (lf 738665109437841416) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408012) (lf 1044942872669356088) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 113810124955783) (lf 3187075) (lf 113810124955783) (lf 113810124955783)) (node (lf 33538930286613) (lf 1144030862041055260) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704738771093) (lf 1071934784022183950) (lf 134704738771093) (lf 134704738771093)) (lf 70926083956785)) (node (node (lf 84122707067016) (lf 109964249792584) (lf 84122707067016) (lf 84122707067016)) (node (lf 1126004372394033306) (lf 810743596881182766) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1728667) (lf 936838887815708708) (lf 1728667) (lf 1728667)) (lf 2039929)) (node (node (lf 88858040197222780681601030) (lf 9298239956233342550032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 1144046255204073568) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 9003056036550084984874) (lf 7047274535) (lf 7047274535)) (lf 8658083961)))) (node (node (node (node (lf 1597579) (lf 3293453) (lf 1597579) (lf 1597579)) (node (lf 31338833174565) (lf 6715371531134182948888) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 116009483042852) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 104462195081264) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9597722763) (lf 3211601) (lf 9597722763) (lf 9597722763)) (node (lf 25841409253391) (lf 900815587817930780) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 666609713886167052) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855504637150434525356) (lf 1044942874280263748) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 936828446616682632) (lf 107212048171024) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1499191) (lf 927828391100006430) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 7231925398996240449556) (lf 1728711) (lf 1728711)) (lf 16577880243)) (node (node (lf 999886538786652302) (lf 711647907975233552) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216672815) (lf 927840485727911988) (lf 69823216672815) (lf 69823216672815)) (node (lf 778319) (lf 846767993437683750) (lf 778319) (lf 778319)) (lf 8523849851))) (node (node (node (lf 13221568645) (lf 3326247) (lf 13221568645) (lf 13221568645)) (node (lf 57728186064937) (lf 927825092565123096) (lf 57728186064937) (lf 57728186064937)) (node (lf 13758980235) (lf 116010422566962) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803241) (lf 1044932977064607794) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9887797112474236461060) (lf 3514795) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 3288719401) (lf 100062001020956) (lf 3288719401) (lf 3288719401)) (node (lf 62127843418129) (lf 76969572433932) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735727) (lf 1071986462277091436) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108257235091) (lf 113262784528412) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825655833) (lf 1080956277062631464) (lf 3825655833) (lf 3825655833)) (node (lf 8120967257) (lf 1062930884510711828) (lf 8120967257) (lf 8120967257)) (lf 139104933028069)) (node (node (lf 237585) (lf 7379409277394614468624) (lf 237585) (lf 237585)) (node (lf 516145) (lf 1117002666804510792) (lf 516145) (lf 516145)) (node (lf 1990887) (lf 8781496947082539794470) (lf 1990887) (lf 1990887)) (lf 114852675792889672658288700))) (node (node (node (lf 10134610055) (lf 3227955) (lf 10134610055) (lf 10134610055)) (node (lf 10994736874783047434250) (lf 86867861291036) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 130306155323589) (lf 130856850030702) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 1098976174204158002) (lf 16040943819) (lf 16040943819))) (node (node (lf 96216999387275) (lf 3441009) (lf 96216999387275) (lf 96216999387275)) (node (lf 16308953267) (lf 1117004865827602460) (lf 16308953267) (lf 16308953267)) (node (lf 1080978823360086160) (lf 855760903604781068) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 62129856946257)) (node (node (lf 10671562903) (lf 900827139535339566) (lf 10671562903) (lf 10671562903)) (node (lf 12685041819) (lf 1135020367338766414) (lf 12685041819) (lf 12685041819)) (node (lf 1007643) (lf 882795691481890852) (lf 1007643) (lf 1007643)) (lf 8121147447)) (node (node (lf 125905692598437) (lf 900799096754339856) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115941660810297348) (lf 1117005965339394126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 801734200750653482) (lf 15906709733) (lf 15906709733)) (lf 115457138711701987074490430))) (node (node (node (lf 110510650499205) (lf 3522881) (lf 110510650499205) (lf 110510650499205)) (node (lf 846771849111306380) (lf 1134999473395925020) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644900102929465414) (lf 747672308692598792) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873101) (lf 1098992666072973368) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7600842263877932630150) (lf 3416479) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864341) (lf 139646433230876) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406084) (lf 6567779561946705330196) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 111225898279994892218925104)) (node (node (lf 118757524684936) (lf 1080976073842098252) (lf 118757524684936) (lf 118757524684936)) (node (lf 8389107741) (lf 954858784957300782) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956932425629850) (lf 90168543871012) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 70926621024313)) (node (node (lf 100617059377319) (lf 94568200765464) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217785703672605851654) (lf 9298276037806919712880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 97860293378096) (lf 16577798375) (lf 16577798375)) (lf 70926889590897))))) (node (node (node (node (node (lf 90117) (lf 8658034801) (lf 90117) (lf 90117)) (node (lf 127004935774343) (lf 918817891967795224) (lf 127004935774343) (lf 127004935774343)) (node (lf 13893165191) (lf 1004393985495842824) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 97865125216304) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187435657) (lf 3293509) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062952877763625100) (lf 109962706092060) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 131405666967755) (lf 1044909887320358920) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091621) (lf 127551939608632) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44533509398543) (lf 3408255) (lf 44533509398543) (lf 44533509398543)) (node (lf 93091568025198314593337364) (lf 1144052852273938460) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 974937) (lf 9002749779680795328532) (lf 974937) (lf 974937)) (lf 1085498367919587536)) (node (node (lf 1302683) (lf 131954482479200) (lf 1302683) (lf 1302683)) (node (lf 16980091053) (lf 1135002771931267118) (lf 16980091053) (lf 16980091053)) (node (lf 6510321693) (lf 8560226089090658467876) (lf 6510321693) (lf 6510321693)) (lf 113643749955258445145505848))) (node (node (node (lf 2483101701) (lf 3440925) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128487) (lf 1144008873553674264) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035209) (lf 1071979317867429924) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404841) (lf 1071971067906097200) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476787339) (lf 3490133) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 1135002771930857500) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523155985) (lf 8560027917512914272268) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826438324271) (lf 8781695128555888640080) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3422724115) (lf 918841536568459288) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 1144001175227203614) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826967) (lf 855765297222058004) (lf 1826967) (lf 1826967)) (lf 68727329415221)) (node (node (lf 2080612377) (lf 819734300642738192) (lf 2080612377) (lf 2080612377)) (node (lf 12819226783) (lf 1144013269855109172) (lf 12819226783) (lf 12819226783)) (node (lf 1826975) (lf 801731996895559718) (lf 1826975) (lf 1826975)) (lf 17114833147))) (node (node (node (lf 13221666949) (lf 3309867) (lf 13221666949) (lf 13221666949)) (node (lf 92919941079177) (lf 1134990677303361560) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 116011093688376) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 8560172053591711318066) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112709673787525) (lf 3309923) (lf 112709673787525) (lf 112709673787525)) (node (lf 7583703057) (lf 918844280247222300) (lf 7583703057) (lf 7583703057)) (node (lf 101553901283135817486237712) (lf 76974404272140) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 140203773452495)) (node (node (lf 810731505810817156) (lf 131954482479132) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639449) (lf 9298275998224501112872) (lf 3825639449) (lf 3825639449)) (node (lf 16711885013) (lf 8560036937906308562980) (lf 16711885013) (lf 16711885013)) (lf 136905641074869)) (node (node (lf 794641) (lf 756683908678221840) (lf 794641) (lf 794641)) (node (lf 1056825) (lf 8855365009061525962828) (lf 1056825) (lf 1056825)) (node (lf 1089999768121016514) (lf 936839990548758566) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 139104664395965))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772000427) (lf 94569274605596) (lf 15772000427) (lf 15772000427)) (node (lf 130305886822541) (lf 6272559592575707807752) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 1098981670956531768) (lf 1941613) (lf 1941613))) (node (node (lf 96217938927759) (lf 3375481) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339638579221) (lf 1080977167783411740) (lf 31339638579221) (lf 31339638579221)) (node (lf 1990867) (lf 1044912087954685964) (lf 1990867) (lf 1990867)) (lf 62129856716849)) (node (node (lf 10671546503) (lf 107214464090164) (lf 10671546503) (lf 10671546503)) (node (lf 12819194011) (lf 139649520484448) (lf 12819194011) (lf 12819194011)) (node (lf 1810587) (lf 90168543805476) (lf 1810587) (lf 1810587)) (lf 16712130743)) (node (node (lf 810742502202318980) (lf 927820694518611984) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117111478853765) (lf 1117009263874277460) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 846770197024440362) (lf 15906676933) (lf 15906676933)) (lf 1148555359906676926)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 819750800968704134) (lf 1080947480969052184) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 57729796874309) (lf 1004392886386851854) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500754985) (lf 114354578456624) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7379454313395251101828) (lf 3424585) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941189349391) (lf 11543511068) (lf 26941189349391) (lf 26941189349391)) (node (lf 113813078204559) (lf 74775381082120) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091565) (lf 134149009473592) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3288473609) (lf 3539327) (lf 3288473609) (lf 3288473609)) (node (lf 134702322573461) (lf 783713203023888414) (lf 134702322573461) (lf 134702322573461)) (node (lf 974871) (lf 8707610881700160389140) (lf 974871) (lf 974871)) (lf 132507124957392)) (node (node (lf 4093878293) (lf 139651063988320) (lf 4093878293) (lf 4093878293)) (node (lf 4228309039) (lf 9372062977818008420398) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 9003083054849314373668) (lf 8389369933) (lf 8389369933)) (lf 1121531563521933528))) (node (node (node (lf 4630618117) (lf 3227941) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061861) (lf 810731502253277208) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262138234951729288) (lf 122606686961702) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803301) (lf 1071984262045827120) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7453250302387237781643) (lf 3490135) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 954862082686615580) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412305) (lf 6936723446222775697420) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203907735787) (lf 1062963869859545168) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013707411) (lf 107212987154460) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161174) (lf 9150368779262130241576) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002143725928598) (lf 81372450848788) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 66528305913909)) (node (node (lf 253977) (lf 954842291477118992) (lf 253977) (lf 253977)) (node (lf 140200551833775) (lf 1116992771199860790) (lf 140200551833775) (lf 140200551833775)) (node (lf 876647) (lf 855775192826708006) (lf 876647) (lf 876647)) (lf 17114816755))) (node (node (node (lf 1006706695) (lf 3457327) (lf 1006706695) (lf 1006706695)) (node (lf 92919873962120) (lf 783713199668314140) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928551661581) (lf 122609505796152) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 936846587618525234) (lf 1925227) (lf 1925227))) (node (node (lf 918813498284261508) (lf 3228009) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11289920813158069854242) (lf 1080973869248479260) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 132505178595529) (lf 9002812825677532119052) (lf 132505178595529) (lf 132505178595529)) (lf 9372026984762366017710)) (node (node (lf 954862087049461892) (lf 86867861331998) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8120639529) (lf 98967590010932) (lf 8120639529) (lf 8120639529)) (node (lf 16711884953) (lf 765702100364902436) (lf 16711884953) (lf 16711884953)) (lf 9298276040563618513108)) (node (node (lf 417827) (lf 783705506442493968) (lf 417827) (lf 417827)) (node (lf 581699) (lf 1135019264605683788) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 1071947979370119206) (lf 7047258181) (lf 7047258181)) (lf 1139548160517701820))) (node (node (node (lf 79791760605869320014209028) (lf 3522871) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1053937981860438154) (lf 900812289282998300) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8707854109071898132620) (lf 8707529810309797806088) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930637) (lf 1098982770468175928) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113810124955787) (lf 3473785) (lf 113810124955787) (lf 113810124955787)) (node (lf 64324987412517) (lf 116554675683356) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 78073915899918) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 62129722499121)) (node (node (lf 1253401) (lf 918844288233209928) (lf 1253401) (lf 1253401)) (node (lf 1126004373065187482) (lf 1135043457082949752) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1826971) (lf 9002812838871671652388) (lf 1826971) (lf 1826971)) (lf 17114783927)) (node (node (lf 1368103) (lf 1116971880478933008) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 9372081013107238862932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 8560226092389193351210) (lf 15369543845) (lf 15369543845)) (lf 70927023841393)))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 6198817661073102192664) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99135754527527676485861384) (lf 116009482977316) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 8590393392) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1138699) (lf 3457359) (lf 1138699) (lf 1138699)) (node (lf 61026184060967) (lf 139649520484380) (lf 61026184060967) (lf 61026184060967)) (node (lf 8191291231262545068174) (lf 639588116658765836) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307497500845) (lf 1062953974254895166) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114908697059465) (lf 878288798419763216) (lf 114908697059465) (lf 114908697059465)) (node (lf 846776247694688404) (lf 8855337962174994251806) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1777863) (lf 882786895388868628) (lf 1777863) (lf 1777863)) (lf 16577896691)) (node (node (lf 1302559) (lf 684626310076760080) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 900818887963639860) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 8560054953404329705510) (lf 16980353229) (lf 16980353229)) (lf 136905708339416))) (node (node (node (lf 9463472261) (lf 3211559) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999397) (lf 900803494800850968) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302231115) (lf 122608163455024) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899561) (lf 130850474541104) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9887797105876965343236) (lf 3440993) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071952929991475342) (lf 1135006070465789980) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535388905489) (lf 7231889365801174908940) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192058063) (lf 1062977063999078504) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46732801187861) (lf 107214597963804) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813353) (lf 819747497601056808) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120901717) (lf 855765301651292180) (lf 8120901717) (lf 8120901717)) (lf 136905641320629)) (node (node (lf 794655) (lf 1134986279256293392) (lf 794655) (lf 794655)) (node (lf 516157) (lf 8855355999663247949896) (lf 516157) (lf 516157)) (node (lf 1990885) (lf 1071947978161717286) (lf 1990885) (lf 1990885)) (lf 2056427))) (node (node (node (lf 10134560903) (lf 3211569) (lf 10134560903) (lf 10134560903)) (node (lf 127554691563656) (lf 918821190502694940) (lf 127554691563656) (lf 127554691563656)) (node (lf 114912724082829) (lf 14966325304) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846266603) (lf 1062947377185128498) (lf 16846266603) (lf 16846266603))) (node (node (lf 81604190059559036492267526) (lf 3309933) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170899) (lf 927853678659469340) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579089) (lf 1044912086343680012) (lf 132505178579089) (lf 132505178579089)) (lf 9372022478413690945710)) (node (node (lf 3691241495) (lf 13087637600) (lf 3691241495) (lf 3691241495)) (node (lf 12819341467) (lf 1135017068803883080) (lf 12819341467) (lf 12819341467)) (node (lf 1007699) (lf 765702105196740644) (lf 1007699) (lf 1007699)) (lf 9298262528114529304756)) (node (node (lf 10773348927598900822020) (lf 810727104206766096) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1613893) (lf 8855392031758801862734) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 801734195918815274) (lf 7315693605) (lf 7315693605)) (lf 115457138711704186634747998))) (node (node (node (lf 110511187370119) (lf 3408193) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915460010125) (lf 92365419511836) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523106831) (lf 8560027915313891016712) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429788191944845590604) (lf 107760730013752) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 113811198697607) (lf 3219847) (lf 113811198697607) (lf 113811198697607)) (node (lf 64325524332597) (lf 131948912312348) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510330671253) (lf 78073915965454) (lf 121510330671253) (lf 121510330671253)) (lf 111225898279995991999184944)) (node (node (lf 972861642219094152) (lf 1135017070347386952) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548349) (lf 819750796135940142) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 1044925280483213348) (lf 2056395) (lf 2056395)) (lf 70926621122665)) (node (node (lf 88859811120685952419553314) (lf 9298275985030361579536) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5302198343) (lf 1135043453861691488) (lf 5302198343) (lf 5302198343)) (node (lf 7449927719) (lf 1044928580629102634) (lf 7449927719) (lf 7449927719)) (lf 70927023743073)))) (node (node (node (node (lf 1597587) (lf 3326221) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 756688306724732952) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455598217) (lf 122606552809508) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205487591464) (lf 1098986069003108400) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10403029131) (lf 3375445) (lf 10403029131) (lf 10403029131)) (node (lf 61026049810471) (lf 927837185984806940) (lf 61026049810471) (lf 61026049810471)) (node (lf 1712209) (lf 666609719254876172) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1062957272789778500) (lf 1957999) (lf 1957999))) (node (node (lf 936828446616682632) (lf 107212584484888) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93694038668630720082395158) (lf 954849988864278558) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023635) (lf 7674647256766074994708) (lf 2023635) (lf 2023635)) (lf 16846315699)) (node (node (lf 999903581552459926) (lf 756683904920027152) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216672799) (lf 954862083492184116) (lf 69823216672799) (lf 69823216672799)) (node (lf 1040479) (lf 936839987327270950) (lf 1040479) (lf 1040479)) (lf 8389615731))) (node (node (node (lf 10000375941) (lf 3457321) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128457) (lf 954846690329395224) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772278987) (lf 1004417078058942514) (lf 15772278987) (lf 15772278987)) (node (lf 132506789159081) (lf 1071954575231483954) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 95117487743115) (lf 3162467) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288719377) (lf 1080963973643681820) (lf 3288719377) (lf 3288719377)) (node (lf 62128917192777) (lf 846753699786522636) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191861423) (lf 1099008060041363564) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 117110136283283) (lf 116561319460892) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120639543) (lf 1116985074618466344) (lf 8120639543) (lf 8120639543)) (node (lf 6510288921) (lf 1098959681529741332) (lf 6510288921) (lf 6510288921)) (lf 139104933028053)) (node (node (lf 6509797393) (lf 7526983229984559317008) (lf 6509797393) (lf 6509797393)) (node (lf 499769) (lf 1135017065582428232) (lf 499769) (lf 499769)) (node (lf 1892547) (lf 846767998001184806) (lf 1892547) (lf 1892547)) (lf 114852675792889672121417788))) (node (node (node (lf 11208351879) (lf 3277107) (lf 11208351879) (lf 11208351879)) (node (lf 1342130965958639626) (lf 1080950779503951900) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130306960662733) (lf 134154579607668) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943787) (lf 855787287454646328) (lf 16040943787) (lf 16040943787))) (node (node (lf 113809185431691) (lf 3457393) (lf 113809185431691) (lf 113809185431691)) (node (lf 16308920467) (lf 1135019264605519900) (lf 16308920467) (lf 16308920467)) (node (lf 1080978823225868432) (lf 8781532961585907662860) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 62129856946225)) (node (node (lf 10268893319) (lf 918841538044854318) (lf 10268893319) (lf 10268893319)) (node (lf 16845873331) (lf 116559776055380) (lf 16845873331) (lf 16845873331)) (node (lf 1827037) (lf 936838887815643172) (lf 1827037) (lf 1827037)) (lf 8523800631)) (node (node (lf 99517145063557) (lf 8855337954478412857360) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115943859833552900) (lf 1135020364117311566) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 882798990016839722) (lf 16443580645) (lf 16443580645)) (lf 115457101795695841518534718))) (node (node (node (lf 92919001325701) (lf 3547567) (lf 92919001325701) (lf 92919001325701)) (node (lf 1062952877763674276) (lf 1144006672784883740) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100948774286038799349235726) (lf 8560036922513145774088) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873069) (lf 114357799878712) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7600842271574514024582) (lf 3441021) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33538661720085) (lf 1117024657037197340) (lf 33538661720085) (lf 33538661720085)) (node (lf 8117540287063797563540) (lf 738671706507608084) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 132507192107241)) (node (node (lf 118757524668552) (lf 1135019269370642508) (lf 118757524668552) (lf 118757524668552)) (node (lf 68723570810909) (lf 8855392014166615818286) (lf 68723570810909) (lf 68723570810909)) (node (lf 1810525) (lf 9002857874867945439268) (lf 1810525) (lf 1810525)) (lf 113643749955258445950943320)) (node (node (lf 96218610196615) (lf 783709901133414424) (lf 96218610196615) (lf 96218610196615)) (node (lf 13893181639) (lf 9372063014101892137072) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 882803388063301680) (lf 15638257863) (lf 15638257863)) (lf 70926889590881))))) (node (node (node (node (node (lf 90119) (lf 8658034785) (lf 90119) (lf 90119)) (node (lf 100617059360903) (lf 927825091356753944) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503777927) (lf 122604673695752) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 103358120001584) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261177481) (lf 3342661) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433647) (lf 112161729380380) (lf 1433647) (lf 1433647)) (node (lf 114912858300559) (lf 74775381016584) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057823949) (lf 129750962896952) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1140957193) (lf 3441023) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025198314593222676) (lf 756691605259616286) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 729111) (lf 738671711339446292) (lf 729111) (lf 729111)) (lf 132507124990184)) (node (node (lf 1269907) (lf 136352529055840) (lf 1269907) (lf 1269907)) (node (lf 139100905971885) (lf 1144009971320225838) (lf 139100905971885) (lf 139100905971885)) (node (lf 6241820749) (lf 9002947946860493013028) (lf 6241820749) (lf 6241820749)) (lf 113643749955257345633878072))) (node (node (node (lf 4630585349) (lf 3359007) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174537) (lf 6715398552731947221016) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443769540) (lf 1098994318561935396) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915977) (lf 1098992666072973360) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624270987) (lf 3539285) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971407) (lf 1144009971319816220) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750412361) (lf 738667313292935180) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438291503) (lf 9003056057440805912656) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3422740499) (lf 107212585041944) (lf 3422740499) (lf 3422740499)) (node (lf 105015642742935) (lf 9298239963929923944478) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023623) (lf 882786895388934164) (lf 2023623) (lf 2023623)) (lf 68727597867093)) (node (node (lf 2080612369) (lf 900799095143366672) (lf 2080612369) (lf 2080612369)) (node (lf 17114325167) (lf 927841585239539766) (lf 17114325167) (lf 17114325167)) (node (lf 106390194929471084095537232) (lf 7674647266661679644710) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 16980599027))) (node (node (node (lf 13221798021) (lf 3326251) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402149) (lf 1143997876692320280) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162629) (lf 122608163455032) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150634525732254580904) (lf 9002893911361545863218) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112711552868493) (lf 3342691) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124826914795094032) (lf 927851479636181020) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 114912858317001) (lf 801717703244398604) (lf 114912858317001) (lf 114912858317001)) (lf 140203773452463)) (node (node (lf 954846693886673028) (lf 136352529055772) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8120639541) (lf 9372080988917983051816) (lf 8120639541) (lf 8120639541)) (node (lf 14564368537) (lf 747687706687225892) (lf 14564368537) (lf 14564368537)) (lf 139104664461525)) (node (node (lf 303139) (lf 9150341744470226436112) (lf 303139) (lf 303139)) (node (lf 1056817) (lf 954875277631717452) (lf 1056817) (lf 1056817)) (node (lf 1876069) (lf 8781695105466144456742) (lf 1876069) (lf 1876069)) (lf 1139548161054703836))) (node (node (node (lf 1122313) (lf 3424567) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 783718697226534940) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132676) (lf 666607514862911496) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930667) (lf 103362683437112) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 113810124972175) (lf 3408249) (lf 113810124972175) (lf 113810124972175)) (node (lf 64325255864371) (lf 1117005965339246620) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728659) (lf 1062926486464200716) (lf 1728659) (lf 1728659)) (lf 62129722695761)) (node (node (lf 12282224791) (lf 918841538581725238) (lf 12282224791) (lf 12282224791)) (node (lf 16845889707) (lf 1117024660526923888) (lf 16845889707) (lf 16845889707)) (node (lf 1827027) (lf 801730897383931940) (lf 1827027) (lf 1827027)) (lf 17114783987)) (node (node (lf 1026919682631073957) (lf 8855364976076177129488) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125908377247941) (lf 1135023662652194900) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 855777396279197738) (lf 15906676901) (lf 15906676901)) (lf 1148553160883421374)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 1035927981531660455) (lf 1116976278524887064) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57729259970569) (lf 122605479657492) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 127550328602672) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7379454317793297612932) (lf 3375437) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026184060971) (lf 131952938975260) (lf 61026184060971) (lf 61026184060971)) (node (lf 131405532717199) (lf 855758704581525512) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057627309) (lf 1071960073998024764) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5436219409) (lf 878285499884830736) (lf 5436219409) (lf 5436219409)) (node (lf 103915996881045) (lf 810734800788160542) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038938879508502) (lf 765693309103718420) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 132506990739664)) (node (node (lf 4093878285) (lf 1135043458626453624) (lf 4093878285) (lf 4093878285)) (node (lf 4228309023) (lf 9372080992216517935150) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 1071946879858491428) (lf 8389369885) (lf 8389369885)) (lf 136905708437736))) (node (node (node (lf 2483200005) (lf 3309861) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 9150395792063801491480) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769480) (lf 122606687027238) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789388489) (lf 127551939608624) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 131404458745999) (lf 98962489376796) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843434513) (lf 7231871351402665394188) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192090831) (lf 1071971069114302544) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7748434236364146507923) (lf 107213658325020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 9297942731852075089960) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777753) (lf 7010609506107596963860) (lf 1777753) (lf 1777753)) (lf 68727329169461)) (node (node (lf 6509813785) (lf 79171279880208) (lf 6509813785) (lf 6509813785)) (node (lf 140200551833759) (lf 1135007169977778230) (lf 140200551833759) (lf 140200551833759)) (node (lf 106994141370981130044981282) (lf 882796790993584166) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17114816747))) (node (node (node (lf 2617368583) (lf 3506479) (lf 2617368583) (lf 2617368583)) (node (lf 127554691580068) (lf 810734797835190300) (lf 127554691580068) (lf 127554691580068)) (node (lf 100344827939109294114947140) (lf 127558314950712) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 8781695112063214223410) (lf 7315742763) (lf 7315742763))) (node (node (lf 918828891447050372) (lf 3342697) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11289920812058490978322) (lf 1117002666804314140) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 114912858284177) (lf 801717708076236812) (lf 114912858284177) (lf 114912858284177)) (lf 8855513644349823500462)) (node (node (lf 954862087250813060) (lf 86867861594142) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8120639513) (lf 1135006073687605300) (lf 8120639513) (lf 8120639513)) (node (lf 761939) (lf 7674611236765148987428) (lf 761939) (lf 761939)) (lf 9298276040563618513076)) (node (node (lf 1351717) (lf 9150368766067990708240) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 1144026463994642508) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 1098969577134391334) (lf 7047258149) (lf 7047258149)) (lf 9335178535360133824700))) (node (node (node (lf 84122371432583) (lf 3244349) (lf 84122371432583) (lf 84122371432583)) (node (lf 103915460059301) (lf 918826688060915740) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854107422429315212) (lf 6125057697579801018376) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788193594314408036) (lf 104462195081272) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 113811198697611) (lf 3506553) (lf 113811198697611) (lf 113811198697611)) (node (lf 64324987412501) (lf 1080980466318344220) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632852) (lf 882783596854050830) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 70926084153393)) (node (node (lf 84122774184073) (lf 927851487487967304) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126004373065121946) (lf 1144050656337707128) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1728715) (lf 801730902215770148) (lf 1728715) (lf 1728715)) (lf 16577781943)) (node (node (lf 30239724216359) (lf 1134986279256850448) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670170696942895236) (lf 1117024657037197408) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 936842189572014122) (lf 1892455) (lf 1892455)) (lf 70927023841377)))) (node (node (node (node (lf 1597575) (lf 3178765) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 711652310450946072) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 122606552743972) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 855787287454646320) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 2885787659) (lf 3490127) (lf 2885787659) (lf 2885787659)) (node (lf 61026184060943) (lf 810743593928343580) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781650092566125297806) (lf 6051198665889813790732) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127393965) (lf 1098982771273924670) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114908697043081) (lf 79171279937552) (lf 114908697043081) (lf 114908697043081)) (node (lf 1098981675319574692) (lf 918821191845249054) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2023641) (lf 81372450783252) (lf 2023641) (lf 2023641)) (lf 16846332147)) (node (node (lf 86441664369572064459407374) (lf 5829855753602429288464) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341855) (lf 9150485879449511854132) (lf 8523341855) (lf 8523341855)) (node (lf 138553297895628) (lf 765703204708368422) (lf 138553297895628) (lf 138553297895628)) (lf 136905574121688))) (node (node (node (lf 10000343173) (lf 3227943) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 9150485864056349065240) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214411) (lf 127558314950704) (lf 13893214411) (lf 13893214411)) (node (lf 128108474212521) (lf 134149009473584) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9887797112474236461066) (lf 3473761) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1071961176664260750) (lf 1144013269854748700) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192781) (lf 8560054939110678544396) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 1071984263253835880) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 83417800140907063963435012) (lf 109964249595932) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136309) (lf 9150404808059149271080) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973385241) (lf 882786899415564308) (lf 5973385241) (lf 5973385241)) (lf 139104664576213)) (node (node (lf 237593) (lf 1143993478645252112) (lf 237593) (lf 237593)) (node (lf 4228325425) (lf 954873078608461896) (lf 4228325425) (lf 4228325425)) (node (lf 1876163) (lf 1098969576328593446) (lf 1876163) (lf 1876163)) (lf 2072701))) (node (node (node (lf 11208302727) (lf 3244337) (lf 11208302727) (lf 11208302727)) (node (lf 1342097980609806346) (lf 927828389891653660) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 130305886871749) (lf 116011228463166) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 9003083062545895768114) (lf 15906726091) (lf 15906726091))) (node (node (lf 81605370723237347941498886) (lf 3342701) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16308936883) (lf 954875276826345500) (lf 16308936883) (lf 16308936883)) (node (lf 132505178546321) (lf 1098955282677432332) (lf 132505178546321) (lf 132505178546321)) (lf 1974385)) (node (node (lf 3691175943) (lf 138551552737404) (lf 3691175943) (lf 3691175943)) (node (lf 16845889725) (lf 112161729544268) (lf 16845889725) (lf 16845889725)) (node (lf 1007691) (lf 801730896981262372) (lf 1007691) (lf 1007691)) (lf 9298276040562678857908)) (node (node (lf 99517413531813) (lf 819734303461523472) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412161093) (lf 9371900865823608832078) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 8560090984400371990570) (lf 7852564517) (lf 7852564517)) (lf 115457138711704186634616894))) (node (node (node (lf 84122371432581) (lf 3440961) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304812884133) (lf 1080956277062172700) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028331806735) (lf 738665114269679624) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429788193594314358860) (lf 1044949469739221048) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 113811198828687) (lf 3375485) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339638464533) (lf 136347495694364) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206549) (lf 846754803861651470) (lf 134705007206549) (lf 134705007206549)) (lf 111225898279995991998988336)) (node (node (lf 118757524684948) (lf 927853686511222860) (lf 118757524684948) (lf 118757524684948)) (node (lf 4094074909) (lf 7822347324439237607470) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 1071946878650089508) (lf 1663131) (lf 1663131)) (lf 70926621122617)) (node (node (lf 88859811084653856798556166) (lf 711652306021744664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6912860231) (lf 1144050653250650208) (lf 6912860231) (lf 6912860231)) (node (lf 6912794663) (lf 1062942979138617386) (lf 6912794663) (lf 6912794663)) (lf 8658083953)))) (node (node (node (node (lf 873778601320824964) (lf 3293455) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 57727112241189) (lf 9150341748868272947224) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906181) (lf 950373881590972452) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205353373736) (lf 107760730013744) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11476770955) (lf 3391829) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810447) (lf 954858784151683100) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523156041) (lf 738667307924226060) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574799) (lf 1071964472044535876) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114358941237388) (lf 878297595049787416) (lf 114358941237388) (lf 114358941237388)) (node (lf 93696104730989123407855654) (lf 1080950779504492574) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728663) (lf 9002812830075578630164) (lf 1728663) (lf 1728663)) (lf 9224480056519836713138)) (node (node (lf 999903581552459918) (lf 94567663894544) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292335) (lf 1080962874132398132) (lf 12819292335) (lf 12819292335)) (node (lf 778271) (lf 1044926379994775590) (lf 778271) (lf 778271)) (lf 8389615723))) (node (node (node (lf 11074117765) (lf 3162411) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999369) (lf 9150539907251877609496) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893197963) (lf 1098994319501459506) (lf 13893197963) (lf 13893197963)) (node (lf 136904835670185) (lf 1098976173398360114) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 112709673787531) (lf 3195235) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583703087) (lf 1116992771199516700) (lf 7583703087) (lf 7583703087)) (node (lf 53331750363153) (lf 855760899175481356) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773485263) (lf 1099009159552991342) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 99516071190661) (lf 6442737692) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772715033) (lf 1134999473396383784) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901705) (lf 747687701318516772) (lf 8120901705) (lf 8120901705)) (lf 139104933028021)) (node (node (lf 794653) (lf 711647912404434960) (lf 794653) (lf 794653)) (node (lf 499761) (lf 1144024264971386952) (lf 499761) (lf 499761)) (node (lf 1990891) (lf 855775197255942182) (lf 1990891) (lf 1990891)) (lf 114852675792886373586534460))) (node (node (node (lf 13355835527) (lf 3391797) (lf 13355835527) (lf 13355835527)) (node (lf 10994736874783047434250) (lf 1116979577059786780) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510062301325) (lf 134155384914036) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846250155) (lf 882808885621522488) (lf 16846250155) (lf 16846250155))) (node (node (lf 87420906365063) (lf 3482023) (lf 87420906365063) (lf 87420906365063)) (node (lf 1089971177462849682) (lf 1144026463994478620) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 696403) (lf 882782501369053196) (lf 696403) (lf 696403)) (lf 62129856913489)) (node (node (lf 12282175639) (lf 107214061436974) (lf 12282175639) (lf 12282175639)) (node (lf 12684976283) (lf 131952938975328) (lf 12684976283) (lf 12684976283)) (node (lf 1810643) (lf 1044925280483147812) (lf 1810643) (lf 1810643)) (lf 16712130803)) (node (node (lf 125906229469349) (lf 7600977371862391160848) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747322053) (lf 1144027563506270286) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 1044928579018096682) (lf 15638241477) (lf 15638241477)) (lf 140204310388927))) (node (node (node (lf 110511187370117) (lf 3178821) (lf 110511187370117) (lf 110511187370117)) (node (lf 1062944631225090188) (lf 95669054717980) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929465358) (lf 747672313524437000) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639757) (lf 1062977062656868408) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1187857) (lf 3506557) (lf 1187857) (lf 1187857)) (node (lf 64325524299813) (lf 1135039055815114780) (lf 64325524299813) (lf 64325524299813)) (node (lf 9003002018649834406036) (lf 6936714443421567451156) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507192107217)) (node (node (lf 1269787) (lf 1144026468625399884) (lf 1269787) (lf 1269787)) (node (lf 1423205656064065564) (lf 9371900848231422787630) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 6510321749) (lf 855774097744314404) (lf 6510321749) (lf 6510321749)) (lf 113643749955258445950943288)) (node (node (lf 127005338443943) (lf 810731499300290584) (lf 127005338443943) (lf 127005338443943)) (node (lf 15503794375) (lf 9372081028500401651824) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 936846584397054000) (lf 15638257831) (lf 15638257831)) (lf 8658067577))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8657969249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 954846689523630104) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486430125394151096454) (lf 122604673761288) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 104457765847088) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261243017) (lf 3342663) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941189349415) (lf 113261241024540) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967695) (lf 936823494652919816) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823917) (lf 1099009158747635768) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3288473613) (lf 3473791) (lf 3288473613) (lf 3288473613)) (node (lf 103915996995733) (lf 94568603975710) (lf 103915996995733) (lf 103915996995733)) (node (lf 974919) (lf 6936723450620822208532) (lf 974919) (lf 974919)) (lf 1085498367919587536)) (node (node (lf 1269899) (lf 138551552344160) (lf 1269899) (lf 1269899)) (node (lf 138551150149804) (lf 9298239972726016966702) (lf 138551150149804) (lf 138551150149804)) (node (lf 8389369941) (lf 936838891037130788) (lf 8389369941) (lf 8389369941)) (lf 136905775554793))) (node (node (node (lf 1409392645) (lf 3178789) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999399) (lf 783709904489005080) (lf 57728185999399) (lf 57728185999399)) (node (lf 7969930299079227113608) (lf 116009483632676) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835915945) (lf 114357799878704) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476885643) (lf 3359063) (lf 11476885643) (lf 11476885643)) (node (lf 105015105872015) (lf 819754091852234780) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434569) (lf 747674507178983436) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438094895) (lf 1044949471350030416) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10134659219) (lf 1080971123154092056) (lf 10134659219) (lf 10134659219)) (node (lf 855784546461073558) (lf 94569275064360) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1630359) (lf 936830091722686484) (lf 1630359) (lf 1630359)) (lf 68727597867061)) (node (node (lf 253981) (lf 918813493921284112) (lf 253981) (lf 253981)) (node (lf 17114325151) (lf 954863183003811894) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 8560090982201348735014) (lf 843877) (lf 843877)) (lf 16980599019))) (node (node (node (lf 7231862348606289805445) (lf 3359023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447402121) (lf 756691601501437980) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 116011227922488) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579047833768) (lf 882803392089980978) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 112711552835717) (lf 3178857) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 954873077803057180) (lf 1466419) (lf 1466419)) (node (lf 132505178595533) (lf 7674647252368028483596) (lf 132505178595533) (lf 132505178595533)) (lf 140203773255855)) (node (node (lf 954862087250813074) (lf 138551552344092) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 66524279119913) (lf 95669055127598) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711885001) (lf 765702099828031524) (lf 16711885001) (lf 16711885001)) (lf 139104664461493)) (node (node (lf 319523) (lf 94567664451600) (lf 319523) (lf 319523)) (node (lf 11806492702015303909424) (lf 1080976068271931468) (lf 11806492702015303909424) (lf 11806492702015303909424)) (node (lf 7315726437) (lf 1044926381605847078) (lf 7315726437) (lf 7315726437)) (lf 1139548161054703804))) (node (node (node (lf 40134926016521) (lf 3473719) (lf 40134926016521) (lf 40134926016521)) (node (lf 15772016811) (lf 810740295393411100) (lf 15772016811) (lf 15772016811)) (node (lf 8117504253868195217548) (lf 7010429355525432049672) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722712141) (lf 882809985133166648) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 113811198713999) (lf 3424633) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538661834773) (lf 1135020364117164060) (lf 33538661834773) (lf 33538661834773)) (node (lf 1744981) (lf 1071933685718958092) (lf 1744981) (lf 1744981)) (lf 62129722695729)) (node (node (lf 12282159239) (lf 107214598307894) (lf 12282159239) (lf 12282159239)) (node (lf 855787295240175770) (lf 1135039059036438640) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827019) (lf 7674647265562168016932) (lf 1827019) (lf 1827019)) (lf 16577880247)) (node (node (lf 1026919682362613892) (lf 954842292282884112) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117111747289221) (lf 1144030862041153620) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 8560172049193664806954) (lf 16443547845) (lf 16443547845)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 1035923583082487942) (lf 1134990677302804504) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 99135754527527676485877828) (lf 1004393987374891044) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642313) (lf 129749620293680) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7379454317793767399558) (lf 3391821) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 34637904994343) (lf 136350985551900) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405532684431) (lf 1044909888931430408) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127590605) (lf 882809989159747646) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 79724190736521) (lf 79169333723152) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460757) (lf 819742000042917918) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777875) (lf 81367618945044) (lf 1777875) (lf 1777875)) (lf 1990771)) (node (node (lf 6241624093) (lf 1144050657881211000) (lf 6241624093) (lf 6241624093)) (node (lf 8523341879) (lf 819754094670823476) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 1098968477622763556) (lf 14832804045) (lf 14832804045)) (lf 136905708437720))) (node (node (node (lf 4630683653) (lf 3326245) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128485) (lf 819738701508034584) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443753096) (lf 14160429104) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789388457) (lf 1071986461069115440) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9887580933094851559428) (lf 3375457) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 855780147877691534) (lf 1080962874132037660) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750395977) (lf 8560036924712169029644) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090799) (lf 1098992666878574672) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1220629) (lf 13087637532) (lf 1220629) (lf 1220629)) (node (lf 1107989974220062870) (lf 810740298346299432) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510288981) (lf 9002857866071852417044) (lf 6510288981) (lf 6510288981)) (lf 139104933028083)) (node (node (lf 253969) (lf 1080943082922541072) (lf 253969) (lf 253969)) (node (lf 140200551768223) (lf 1144014369366736950) (lf 140200551768223) (lf 140200551768223)) (node (lf 1892581) (lf 936839987327336486) (lf 1892581) (lf 1892581)) (lf 2089211))) (node (node (node (lf 4765048839) (lf 3522863) (lf 4765048839) (lf 4765048839)) (node (lf 1044928033423917192) (lf 819741997224149020) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344237589254090412032012) (lf 134154579509304) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960491) (lf 9003056040948131495986) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 3178861) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 1135017065582231580) (lf 12282405043) (lf 12282405043)) (node (lf 132505178595473) (lf 846753699786588172) (lf 132505178595473) (lf 132505178595473)) (lf 9372026984762365821102)) (node (node (lf 1237015) (lf 107212987695134) (lf 1237015) (lf 1237015)) (node (lf 12819341491) (lf 100067101638710) (lf 12819341491) (lf 12819341491)) (node (lf 761931) (lf 8560054952304818077732) (lf 761931) (lf 761931)) (lf 9298276040563618382004)) (node (node (lf 55528894308389) (lf 9297942718657935556624) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630403) (lf 9372081008709192351820) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1044928579018031146) (lf 7852630117) (lf 7852630117)) (lf 1139544861982818492))) (node (node (node (lf 92918464454791) (lf 3350935) (lf 92918464454791) (lf 92918464454791)) (node (lf 103915460059277) (lf 927833887449874460) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898083468) (lf 738665108900970504) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429734148749317144652) (lf 936856480001851448) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 96217938911367) (lf 3539321) (lf 96217938911367) (lf 96217938911367)) (node (lf 33538930286629) (lf 1135023662652096540) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726246480931749908) (lf 936826793187803150) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 62129454063665)) (node (node (lf 119307280490633) (lf 954873085252239432) (lf 119307280490633) (lf 119307280490633)) (node (lf 1126003272882405530) (lf 1144052855360962684) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 2056403) (lf 846766893926121508) (lf 2056403) (lf 2056403)) (lf 9372063017957968363702)) (node (node (lf 56628540203047) (lf 1143993478645809168) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172895966150788) (lf 1135039055815114848) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 8781695107665167712298) (lf 7449944167) (lf 7449944167)) (lf 8658083965)))) (node (node (node (node (lf 1204363) (lf 3244301) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 6641584554839210524696) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035271) (lf 950357388916310052) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820840) (lf 103362683437104) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 2885804043) (lf 3539279) (lf 2885804043) (lf 2885804043)) (node (lf 34637770743847) (lf 819750793317302300) (lf 34637770743847) (lf 34637770743847)) (node (lf 8781650092566125265038) (lf 6124985642184786214924) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007368016167116) (lf 936856483223175236) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 79724123619464) (lf 79171280199696) (lf 79724123619464) (lf 79724123619464)) (node (lf 1098981675319459988) (lf 8855355976573503766558) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1777815) (lf 801722101290909716) (lf 1777815) (lf 1777815)) (lf 16443662515)) (node (node (lf 105014032031887) (lf 684626314640162832) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638307647519) (lf 918833286473154612) (lf 34638307647519) (lf 34638307647519)) (node (lf 794719) (lf 91263223595046) (lf 794719) (lf 794719)) (lf 2056315))) (node (node (node (lf 11074084997) (lf 3309863) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061833) (lf 918817893310365720) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772262603) (lf 130856849883184) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803273) (lf 936846584397103154) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9887797112474035109892) (lf 3490145) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1071961176664227982) (lf 954863182198259740) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750395921) (lf 765688911057207308) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735759) (lf 1099005861018108008) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 99516071190675) (lf 112163272884252) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825655849) (lf 954855486422417448) (lf 3825655849) (lf 3825655849)) (node (lf 6510288969) (lf 936830094944108564) (lf 6510288969) (lf 6510288969)) (lf 139104664576181)) (node (node (lf 6509797401) (lf 6198817656675055681552) (lf 6509797401) (lf 6509797401)) (node (lf 516153) (lf 1080973869248675912) (lf 516153) (lf 516153)) (node (lf 1925351) (lf 91268055498790) (lf 1925351) (lf 1925351)) (lf 114852675792889672658419772))) (node (node (node (lf 13355786375) (lf 3162419) (lf 13355786375) (lf 13355786375)) (node (lf 1342130966160039970) (lf 954849988058529820) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 112713566560397) (lf 122608700883012) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846282987) (lf 1071954576439885874) (lf 16846282987) (lf 16846282987))) (node (node (lf 87420906365067) (lf 3342703) (lf 87420906365067) (lf 87420906365067)) (node (lf 12282388627) (lf 112156629106716) (lf 12282388627) (lf 12282388627)) (node (lf 1080978823360118984) (lf 76974404337676) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 62129856946281)) (node (node (lf 10268893331) (lf 878301994572759086) (lf 10268893331) (lf 10268893331)) (node (lf 12685041835) (lf 113261241172046) (lf 12685041835) (lf 12685041835)) (node (lf 614427) (lf 90163711967268) (lf 614427) (lf 614427)) (lf 8523817079)) (node (node (lf 95119098552453) (lf 7527172381168909221904) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681079912863791333380) (lf 1080977167783559246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 9002812842170206535722) (lf 6778560549) (lf 6778560549)) (lf 115457138711704186097745982))) (node (node (node (lf 92918464454789) (lf 3473729) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304812884109) (lf 1116985074618007580) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028197523471) (lf 747672308155727880) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091627) (lf 1062963868517138488) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 6420178585566483398790) (lf 3391869) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64325255864357) (lf 138546787385372) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 1062927585975828494) (lf 134704470204565) (lf 134704470204565)) (lf 111225898279995991730552880)) (node (node (lf 972861642219094152) (lf 112163273048140) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389107765) (lf 927837187193028654) (lf 8389107765) (lf 8389107765)) (node (lf 2056347) (lf 1098968476816965668) (lf 2056347) (lf 2056347)) (lf 66528306077753)) (node (node (lf 88859811120682653817520134) (lf 756688302966538264) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302181895) (lf 1144052852273938528) (lf 5302181895) (lf 5302181895)) (node (lf 16040927463) (lf 1098971776157646890) (lf 16040927463) (lf 16040927463)) (lf 8658083937)))) (node (node (node (node (lf 1089541) (lf 3178773) (lf 1089541) (lf 1089541)) (node (lf 31339370061863) (lf 94568201322520) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595131529) (lf 1004417077119418404) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803303) (lf 1044949469739221040) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624254603) (lf 3424597) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 95663954444316) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412365) (lf 6936714439023520940044) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574767) (lf 1098986069808808004) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 114358941237384) (lf 878301993096364056) (lf 114358941237384) (lf 114358941237384)) (node (lf 93696104730989123407855638) (lf 1116979577060327454) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827015) (lf 801722106122747924) (lf 1827015) (lf 1827015)) (lf 2007157)) (node (node (lf 999903581552427150) (lf 783705503086903312) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819292319) (lf 1116991671688233012) (lf 12819292319) (lf 12819292319)) (node (lf 1827023) (lf 1071947978161651750) (lf 1827023) (lf 1827023)) (lf 8523833459))) (node (node (node (lf 13221601413) (lf 3195179) (lf 13221601413) (lf 13221601413)) (node (lf 89464347826477860678582308) (lf 1080947480969609240) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15772246155) (lf 116010423156786) (lf 15772246155) (lf 15772246155)) (node (lf 9150666052579048063176) (lf 97865125265458) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 112711552835723) (lf 3228003) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288670225) (lf 1135007169977434140) (lf 3288670225) (lf 3288670225)) (node (lf 62127843385361) (lf 882782497342357516) (lf 62127843385361) (lf 62127843385361)) (lf 140203773485231)) (node (node (lf 117108257235077) (lf 6442999836) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524279136297) (lf 1144006672785342504) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901657) (lf 747687701855387684) (lf 8120901657) (lf 8120901657)) (lf 136905641205973)) (node (node (lf 204817) (lf 8855148803294062952464) (lf 204817) (lf 204817)) (node (lf 1056829) (lf 9372081006510169096264) (lf 1056829) (lf 1056829)) (node (lf 1925315) (lf 882796795020214310) (lf 1925315) (lf 1925315)) (lf 139105067245757))) (node (node (node (lf 11208417415) (lf 3506485) (lf 11208417415) (lf 11208417415)) (node (lf 11745468587) (lf 1134993975837704220) (lf 11745468587) (lf 11745468587)) (node (lf 130306960629957) (lf 630578723212591112) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 1044938474622779448) (lf 15772246187) (lf 15772246187))) (node (node (lf 96216999387271) (lf 3506545) (lf 96216999387271) (lf 96216999387271)) (node (lf 1482805) (lf 954876376337989660) (lf 1482805) (lf 1482805)) (node (lf 1745107) (lf 9002947933666353479692) (lf 1745107) (lf 1745107)) (lf 62129856913457)) (node (node (lf 10671546515) (lf 1080971124630487086) (lf 10671546515) (lf 10671546515)) (node (lf 16845873323) (lf 136350985551968) (lf 16845873323) (lf 16845873323)) (node (lf 1810635) (lf 1071946878650023972) (lf 1810635) (lf 1810635)) (lf 17114800375)) (node (node (lf 99517413499013) (lf 918813495263854608) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840344261) (lf 9372026966613175435342) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 1098971775351849002) (lf 15638241445) (lf 15638241445)) (lf 1148555360443678942))) (node (node (node (lf 110512261111941) (lf 3195205) (lf 110512261111941) (lf 110512261111941)) (node (lf 1062952877763674252) (lf 98967589650460) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644900102929432590) (lf 74770549178376) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639725) (lf 1071984262045827128) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 26939175854093) (lf 3359103) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325524299797) (lf 1144046255204073500) (lf 64325524299797) (lf 64325524299797)) (node (lf 9002984002601856041108) (lf 7231862348601457147924) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 132507192074449)) (node (node (lf 10671579283) (lf 113262784675918) (lf 10671579283) (lf 10671579283)) (node (lf 12685058221) (lf 1080959575597514798) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 7674728330355460833316) (lf 6510321741) (lf 6510321741)) (lf 113643749955258445950812216)) (node (node (lf 100616656707719) (lf 819738698689249304) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490512007) (lf 9372081032898448162936) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 1044932977064558640) (lf 16577847527) (lf 16577847527)) (lf 8658067569))))))
set_option maxRecDepth 524288 in
private def p25735 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x366227ec4df0b2213f27fcc1590b4606640bc817501ae3fe2368cd9d047a1b427fdc6830cee3ec27fcc1371fad3fde0de8b629feb07b41904ff38b3606e40de81b5160e271c50f85a303063de40ac8f5d03322d3c1c483a3019e03945a38b57057207b435387d91fe30a84483884b91ba212a7f7c4df09f923de3bf8329865223da77dcf7d10e521fe3d783a103063fac1b6887f1df53fb67ec877e9fd7168c0b2818303413fa62c887cc9fcf10d42bc4fe5827200727f1c15d064e0cac28a8fd7040a05dc09e801c865323e44724327864e14a41944fe182ba3f7e2a281749fbb137439284ec9ea70e847a94fdb810622c27ecc61b11c93f5e03a806d00393f56395877e9ef3168c7bc4fd38eae3dda7c1c7991f05218e48088628d7f1afc7e74f299e52218a7e8cf8911c5229e48088a70a193f3e3b287690b8521e643d88789f9b241c449c8dd11253f2e393877e824b0c74190812505993f262d183a71d8913f60a084fc9f8f14f430787829f8b14dc25d85a49f87039476d4fc189c615e27dfc09f00393ef626784969f771d8c3c74fb98c56170c33b87a70f8911a626e852f0b4a13ac24d83d308d13ede2c884fc9f6b0c7c7d9c8e910c93ec63b0875d0b853d967b288fe9f5f1eb43d585c29f5b138c3d5871c9e0b137c7824fab8b421ebc1d387e69f5303942494fa789be163c27e4fa589be13f27d1c3dd09f13e8626f84f8916f22e445b4f9f8b420ebc35c87e49f3b058c048c3ff0a55023e047800901213dc63158f709f371afc36285c29f2b1d7c2d0872f0e721e8c7ca4f99859e0d9a7cbc2cf06d53e563ef8f938d561ac42e14f918a9605d27c7c54b1edd3e360c080d7033121ae43d886a9f17151c31b87929f13240447f4f6186f23d827c3c76302ca3e16167832a964f166c3ad838f0fa9298e5318b269f07166c3ad839b0fa93e0613385c29eff1d6c1c78f769efb23e447b489d91f6227c27644138826222644e88f911113dee2a58f74913f23a444f4f79873e05947624f778b361e643f78f610faa23dc47c890294c706f45314f7582b205d27b9c5f70fbd3dc63af85a10c3e170c3d686ab0fbd3dbe0ae81749edb137c39f8f6b8cae170a7b4c72f0e72170a7b3c8b7117223b27b2c90110e13d8e0ae876b06553d863f78f5f8f321ee27aec1591d893d6e21f85789eb31d0c7abc5430f1d074601881d09eab163c1ee84fa8c0f181c302852a9ea71ebc7a8c76b0fc117262e487730c2d1e5630387949e9f00ec0664f4d84be0e1a3e7c7cf104d3d2e2f384f70ea93d262ec86409e8f176c3204f458bfa016c1094f438a5205da12cc097053209627a0c7631e7f151c31e87909e7b0f2422583da9e7720f44134883915a220a79cc831104d3cde0958f358076050a799c5f90b853cc61ff801c9e5f15042954f2d8bb6190a795c04309ee052a3cac0610421196602186588f1b1e3428a8794919723844654c87830e061400e4c81990e0f04640425583920952794c90111c53c9e420880b1ded20262de86ca800f202400344638bde1b7c30b43ef879a118c1f7485780820c340f4445f88be11542bc47cf91e2215a3e3c7c70ac21f3a792c107015d3c8e1e683ee9e4301842954f1f8bee190a78ec03d04e6078a462c64d0392025422588c491ab016c10748c59df20962419c5ad106623cc45e480f901e2352418c8f1106120d604a844b1df2096a339c0450bd6079a2e7c5cf079200ac22583db0e5a19ca405c80b106918062d6880f1189123e1e7805d091e18042034f1b8c9a095a78cc6970ca7194c32a85789e2f20c447888509e2b170c00e82090b8600743b68f1382ce0cba788c5e90e2e07a400682dc9e1f1c5c3a64f0d812a095242dc833107f23cc41f480d901a216a785c83d10293c261e680450bd60faa783c3cd008a17ac1f64f058a8613fa41ec8f110793c0e28b832e88df11bc2af84689e0319cc05b8eff91a6206645688189dfb205c440c8e1110120ae470882a90fb205443e80b702660f6a45fc80b117e16b277dc0a30cb609aa77cc66f107a23c44674ef78392013414c81f4904b24044124ef58bba18fa779c5e30f892e5638b83090ea128d651a834317293bc605485789ddf1c5c2ed874a9ddb02942bc4eeb8c061944369464991ce23a443a46478c9216bc323441d8b3e3b5220ac41d082a14aa774c65b0d9939f63ee86ce8cbb19741354e0f9c1e1bbc3758e7c9c1f38343728e0e9dcf1ecc3d885c29dcb060400e442f87fa0ffc1094429885e144c2144659879a13dc2f383ee8caf196432b85789dc715240bb48b18a9205e230ec8b10c3723e444e45a78c3a169c30d4ee1830202aa227c433089d3b7e21e84989023204444a4edd87460e7c5b94edb8b3e0fec21a84c509253b6612f82b49daf1ea412f838306d93b561fd84969da71ebc3f148998f521f3243fc5a10ed61ebc3f382a506d91b4663b8c7f044e320a367c6d10b6e1b3a0bdc54b02f105c60bd851702e10da643f88f311310d9e1b4857706cd3b46326866c9d9f057c0bf81a09d9b076431a824c85570aac1094ecb8bb618fa764c67d0d1e170a763c67f0d22170a762c18303352e462928515010e10aa4e0c9c1163e06bc4f549c18366070c4e04a31972228c41988a2c97230d0c19c8b90813f026c04f85789d8704ac16e4ec1838a074275fc03b0195) (q (ReplayFast.packedGroup 6 0x1234220508f87f6124a846c43908cd422e1f9847aa113185c454c8a91191421e21b85788b2f059c2cb461d8c3a13a2842cfcd08f1420e23f8fcd0fad22262c283d5111213aa46fc81111bd42060af801ca0ff1d5c83ec7990fa941ee0c18198a0f302ac00e50778bce0faa83acfd909d11d5621a84908e9f1d542d9874ea0e70fcc219847aa0e3057c096506f8b9a20ac760506d83f20cba789c1ff1e25412e3d187dea077414c3ef5021886611e27dec60904a53ee616783269f3b010c1f54f6d81ca3d8621a84929e7b1a7c1cc87d89e3707e41934f0d8ec61e426b7c035007213ea480c16700af015c29548f987ca3e82446c3fb084d165e0b0801c889b1284335844d08f2224444644698b2e11a2479c61f1f7123c63988f6c90fb0f2443e48e98a8a412a1f0c4df07c120d62e8883491cf152c81f48dd8a9240ea46bc2c1204122563ad889485ff0bfc6b748cd8b3e3ef20e8c5d703a1230e2c68f609183168c7ce4259838e096245cc5d11e7921ee0e48f0c8597072478d41f1838e07c20e5c1cb05950b360e582cc83eb071c0fa41f3838e07ca12dc1c904b5095e0e4825684bb072412e43d787920f5a1ecc3c907b10f6e1e483da83a707140e9447b8b3211ea276c4dd09d913a626e84e889df137427745a58b2e16923eac59b0fa906562ce81948faf166c3eb47d38b361f4a3edc59b0fb512062cc848088ff166423f44798b3211e223ec59908f9218643d8860910f22e444348a991e622a2414c8f3105120ee46e883a8a1b23a4286488f91d2239a437c8f9111d217647c885c908f240442343f990de0fe245ec86f11ad22b643788cc910b21bc442481d915a2072409c8ad102522ee47888ba800f23c400345ad918216b245dc8bb0b5922ae46185ac915322f42d6450d91521432443c8ab0a190fe644383f883ef17c40e381f69f8b165c7e24fa38a82163c7d1503182b2066a3ecc59b0fb1401e2c890069ee716847b950278a96409a817c54920613c46265902e90cb1e8c4324b958bd22e52184c3091e213b4e2d08ed29dbf167c76f43e9879a0fa21f6c3cd07d91c76271871c825b139409644fb89be13ea27fc4df09fd11061e88440a0d7026c75f43eb879a0faa249c59f0925101e1e78406892b167c24a44918b3e124224bc59f092d12662cf84988fcf16843f347df8b421f7a3f1c5a10fc541a60ae817a833f168c0cf41998b4606620cdc5a303351f862d087e08fcb16843f24feb873e3faa833c7a320053eb63b28fac9d9f168c767506582ae05ca831c78f0f1a3fcc3ae8fb88343168c0d050618026052282fc5470c6e1e2a82ec0e320b7060c1d1819d8b46067282ccfd10efd415e2688426a0ab16e4320500789be1d148034f738ed23dca829c7450e6a3e4a828c6771f9d413e29481749adf0be41808d6ea09b1e3c3c987311ee1412e0ba817902723f5a7c6c5a31f1941261e98426a08f10642955045873e0594195437b8e5a0dea44ec08302b222c21bdc4dd0b1a0dec44e5043914623f2820c15d02ed22763dc8133113940fe3af878f0f261ccc7b848899112103a3c0cfd90f0140f606b80dd003940ee26a808302e6149c21650398eae1fa43cc858d06f61c9c47b87b89fc305047f046498c920f1a1e1c3c31c0940de0f68d98a06b3d941e347a78f4e1e942e1488b91d2222a806d00d0f1940ce34190329ff71cf47fd50338cee170a818c159010605ca817c6bb09f140060d39000a05b07b46cb48ff8f06238c470c9010b3623fc3ea485991c22162815c76320531cf43c750278ec61e4a812c73d0f19408e0ac85a301c6047c0cc806d00ea05fc7724fa98b460fec2668fa8867f0cfc3ac87829ea31a840f68d9e89fb151427e4ed58b460eb47a844f98b4613e234cc0c3003913e607a8ed489d7137427543e189f23e8c1f08698a043200c3088e2c91b31be447388e911b13ede2a18fb6a03f1e4c2fd852aa03b1d7c3c7484f834e213a7b1c3a11ec5405e3d490169fc70b3c1ce8b57030a061c7f144fd8e9213f280dc0832033135408f5017874a2192807c4d50e15403637d87c69ea716847a9500b847a31d27fec4dd025e13b27cbc5490106048408f8099019a00fc01d84271ebb149c0b948a39172228a448c90111212d5e3d483811f2d22561cc8ff4909f213c800487f8f163eb47b848658b42402a427c87f070240340de8ffd0b463d740ac81bd14c60d041cf8b4f07462d1c0f682b9074e2d8c3ad859b0712060c2d181b90332271c06780e516ae1a9c150884d1092213c45c88e910f62254432890b201e1f6c284855509013ede26f8fb6a02b14142818320a027137429981330e5616242764fa389be3e8a7aac4df1ea940460de8ffca01f0e241d1832103da2d1a806c1bd1695402e35c87e291b7237446d50098a2e14a43c750058b261a243e24ff38ec2187c3c5487f9fe621fc8004f63859e3d8a43fc5a10f520e9c0c1836d10fe06f48028ec50a523eac152819ca00b298c5a78337200a2d1a803c3e109f1401615c838b1c0d400e2d0875f0fc121fe3b5887f1f553fde1d385a11eb93fce7fb8ff3200306f45834ffb8f8e3fec3c74fb78e763eda7f9cff3037a3ff47ffc5a31eb93b162d18ec49fe70e7c1d181bd1fe63ff60da8a1e9fe705645318b4f168e07b415c875b0306168c0dc8ff30332271c1df80dd0416) (ReplayFast.packedGroup 6 0x46ae4fb81a9143546a604b82549af7041c8d2450b8a163134618822f183530d62a5879285e30bc417a8d7a8a17142c61a82331829142e115823918410c766bb8e81045e384218dc31d0a160c6a8d3c22f046a31fa046c5470a9602320b4c16d02d102c601583d71dfa02c2011c0231d81469604a883e9e2f00a4760441b88363c2241fc64f051a0b1441f825c854b013478b426b854a09aa78bc5f105220b1478b81f4a3470254143825ca3431a9c3eb447b87e6129423d43258a521f7c3f0860305520c941094d278e2e0b72680cd011a4e35c41748e36819700cc08780ca9a372a440db8a209a03340468d82f51acd340617082e31a01467e32886969a6f34dc6c382f51cf54676029816d2025466e2a185910e763e828ccc6b3080212428cbc58f086a131c34283e508c941fe3f4907ea143164c8504039883e177401c83ec91bb020c46e81730c5a149c7918426a32b17642f0878aa32714dc25285a4814304a4050801ca323133c383518f80b645a28c6c9071212224c45b84790a0216928c5c54500ea04fc0b9510d8a6e12ec4704e778c661e421f5c0390bba107c1f54dab9cee382c3738e749a3b07b41cc8daa98ef31dc6b98d43044a31ca63bcc77043208c463d4c779912086c6d84c6f8bc6179c3e34c6d98de08bc111823b18d931be6378235043a31da637cd1d18dd404e01a808c9de70024009814483bb07743a3831490c31cac4304e3da21a1902452c5910e8a3bcc7d04861a02604cc4528861060935ae1758d3a9acb39b41708d7c9a3b08a469e4d17802e052a67ccd171a3a35ac17c8cf89a3b0bdc17a8d1c9a2f38f468b83011ac91e063958780a31300ec0a542ab8c060aaa8c3c5f90edd4616021801ca3071f8c3f287691f5d46062bf85a48197026406548a9915218628b1c60922c545fe020804509f545a610987690c061f9a829c4c722d140ee829903b0e11197632e836aa2fb1c5c8bdc5e10e9945de7d091771f4945e67d28fa1025645de02181428ac315842b1836ca2eb097c13d489789aa18ec216486b90d6225a8b9c52702c6124c8b8c43d00393d562a08f54a10b00ec01f84faa0a31a9c1f98433210a1f6a81ed15b207940ee3d19051207540f681e8ee5a2b6067c0ce81631dc945be7e787e4a2db036406f801ca2d7026407c51698d6e10d438584910c4618bc29290fe8d7f1f8435f87e2a2cf021408f5165830606728b1c5170a4e10aa8b0c4d10851457e20180e1092545762de8750a28702148a1515b82fe057c0cd51598d860f5a8abc4d5024141c60bf9070a2ab1dfc19487bca2a7097c13f51518b261a543e5514f8066032a8a6c43308f9452e34587ca86cf097c1b3508182c642025eac7590eae2b025becbd50d422df2476c8ed0f051e06299878109d9452634587c6a28f1eb43f351459d5e392c1758d86a28718ec26a8428a2831a2c1414169824e05a2830c00920c144fe020913d8bd207a2210c539084144ee345827aa273033c0ca513780863c8a7e8c0e7023d14fe3ec8fd10f051086299853f1475105e21084170a5517ee2fd85f90a5544d62be84ec947b28f429d8be2a21b176c886513383920742470c8e10b4944c60728198a25f14cc896c72b0b0a42b2895c3d509d5410e8218f5ea2531c9c893c79920b21f527b3c77f1ece1692892c7570eb22eba891c86b1215448629987250b0e42b27dac75b1f6a241241fc83f10a5447e043815d116144763a387c6a237203c33748e191c222ba0a6c5930d1211920a3c14d001a051a88cc7250efd445e2a38637084944562fe8212a227134c08d511185b20b3c3a9510f8d3e1f62886c5d90f8d1976051865c917717bc45d437b8f320dea885c1eb04a144267c987dea20f0f442bc51058d6e1242881c5f71f5d3c4e0fc8f13064e0b5c00e51018bee176c2e150ff9f5e1f7a5abc18316ad43f63ab877e8c6b18a431a85c2a1f707ec12550f98bc222ae32885c2910722ac44183d6a1ef1ebc1b550f59dfa0f5a879c63d0f2522161168e128d87221441746bd8d861af42e150f19f4a3e843e2813f21df178c1f54181830203ac0cc4fd9880e14aa3bdcfd90ef523b644388eca1db176c76590eb8b721d32874c5e707d111b621c846ca1cf1c543a650e58d121a0c1f550e381320322870c3350efd437e1fd8490a1bb05740bc50db9f1a23a23d3cec90f4e1f1286cc08702e1435e0418170a0a31a0c82850d58eba1c727a1c5151e85434e34484d30e19434631c9024a19f0fcc81050cd8a9618e43c950cb81c20072864c6390f1903be0d080e981d203bc00e42ab80b60aaa863c615067d43163d483810f99430e205840d190143060408170a17f1e8c85ec75f0fbd42ee0408178a173198c3e250b785b21c727aec5131eb941f63ad907ca16b18cc2e150b38bd63c8a777c3131dde0c5a858c52902f122d644988b4854705640bc41db8546099412581db003942be1e9871f1f410eb61d6819a88270f542c2841309d542b67f684eca15700fc1f55093a126241a854c5290335429e0b2876b075a0caa852c3a721471ebc3f0409180b20242850c7a70af13ff638f8ffca13f1a7c3eb509d886e170a84dcec9086e1192168c76705a21c7284cc5550fa5425e132836c80ff01fc1f18426a12b170c21d86ad0921424e449847ca1231e643ab87d2a0934124274448d8cae))) (q (q (ReplayFast.packedGroup 6 0x497e219849f0d4e49768c687d8a303127c8c0525b81b6432a92cc0e7023907a612f81e8a4af19cc21452558bd2079a894c7572251494e2cf83fb1e5d41d630a858507aa41d2928c1ff003903ce079801ca49f0f4c8a1524d8cf6170a781c5151e05492e3cc88e0a4930fec8f650e18eb24382923c0550115187625783d50c3a16928a3d19f228e1a5a8aec5b122b9276e25789da9e2b099c1328f1487c315041f052458a2a145c8f5524386ee1c9c92083290ef91ee61bb87270f713bee1e38efb0f6d4536350914c91b323643c152418e4e19ac3db4fb9873a3ee291fc6230c5e3eba91ec1d5049548ee1e784e10a5548e62d084df0b221e8c04f5237925606cc4a052358176030400e50658a8a04e483250758a6641d28e4d1c7239148ce71687011c61482e06f8205241548c67398e850896335a917c2d3245b055c096504f8a2a413a8efc0df07fe477a906c4cf1fa1396e0ae920d02f1385670a83bb0782385a70ace13077a39921d9c3b307760edc1e08e1487670ecc70383bd1cb50ece1dc83b31c09482e1ff8062a3ef020c90591f69e4710b421385dd1e4548ae028803301153f562998fd4a25b12e425a84a113c524ee49d801c926724cc00e504982824302035c5330e5644b43bf812f11ca05cc30d8527209101a6034800100d51df63be85030f0948a634e87d91f9a453283ad0750f0942ee0ae90baa2c714cc39284e90f0a0f4c8b1506d87561dac0ae906ca44f056c03981729fdb14f42c283d50e563fb2912c3a31d89459e3ab83951eed416639285330eae0e548b3907f07764162847c4cd211d22963d187e10d7e145445252238ed61d9416e51678eae16143928f769067162c1ea92168deb039c36384968ccf128437a460d89aa459a23cc4330d3a1f644828907111e3ecc44988db08f21bdc37a85090a020fd41fb86110c1a199c18f83210efe1c4441981f48b37166c7c488a72443154c3ea521f8aea06628f4c5852255383e0df81c1135926564ca81af0366265a4cac99514290a9611182a49b57383c6d544138a62104a444c5311111469e11991a69e7b1d6c79e4a3d82be0662178c2f905e10fe62108a3c80ff150403f43cb87960fe2730c5a11cc131de2be8c768bcf179c8f451e58f324792192c05f064905a60298168875b05941d64b57873e2d5a0e8c1c503a122e601588b8a43b1c642de85b90d9a1c6c3f3513f862244fa803c541200d486e16a8fac8fab1d5c3ea5171892e12542019170a4331da43b28faf1f261f8a797c4df1e5d485e3928fed9fda13a290ac4a507e611e2246c579014a123247bc75711ee3d7a226c4330b161132909c1830b461ea42c98578a42305640bc8f8d1fad11ee219847a931b2004402898c9cc313841e7854b0ebe14aa667ce61199e112c72e520f8e7a1f1a906c5150659482e2dd85b50c8a480432052099fb605e4903c0810c8547fe26891fea40b05b42954ea38f32160429c875711c13a867508e1f0db63a8a901ccf91a520b84681520189aa47fa8fbc3cd079e15242154975835224421b1c3630af125b63b591f6829b131c0a6496b92d6127c257896c92d725d4252896a829b0f341e8814ca3ff0f341e780830a92109a8fec4cf23f9263e40287f7131d23762a488dca3fb0f441e79104a22f0f341e79116a3eb201c8fa502b8a9640aa8fdc54309f547e62a584e1079e1d8c8fbc15d0a5547d62e18803130a1fd44c5875f0b4213841e791f30a9614ac0ac91e0a3e724940da8940a3c347844a051f186fe47be0ea8314a3db036c21e849298ef14bc2d24c6d98da31da8f5c1f9073a0cba8f4c4f707d9479e1bf825f03c209e28f2c7ef164d42d61d290a28f7b189c85a47b78f6e15443de426b8146196c13546af960e287c0d18a8a87df00fc2f183ee88471ad435785c2883f159c2ad8423083e119a8f1c009001603ea4b0c9610b8526564ca81bb13e947860d3894ea3bf07ec03151dd859e0ec28edcf650fb147660d38b22a36706d40de8a14985b30b42d190011e7329240d98a8a983717f410642cd8e220b325b7cb610fee2dba0f8cf3903e1301e12391d8847b08f460d8c07046a3132622c1ab14912ff65fe87f717dd21b62118642839721b442c81ca986715a42b386af0cc130b61bf8c2d077a46ca616cc3307823112615c05500a20aca607cc0f1862305410c8c2a981f476c607822b1859476e10f8217183523162e888c4a3b317f48ebc05504214746326825c980b180c1064c0380b6082a600cc011856301410d8c149803300c10b82211801300e601822d181d308658581a7153d302640087ef170908f6604823d04623082604cc09046630028e2c5fd2389142e28591d123b2475c61851d18a16085460a8c1b043e08dc60791d11801476610a8217045608b461691d1180d475e10c8231042a142c61591d11809475602a820ea3a7015410551d180aa473e2fe820e925b24b47eb899aa39b097c13c51cb837a06e44de51c994b2070c4cc51c7835e069c0d989aca38346f48e051c5841e00542e151c384120cb28e0ca47237f06f458251bd834e06cc5395079840a41e28ddc0550c06083a8dcc8070fea1ffc5fb51b7900a1ff45fb51b58c9e09728d7c4f7226d0a7e026829f235d46ce1dd8c30a36317dc2cf85a10ca21bec36451af8be607d28d6c6810b85284e58281b71425) (ReplayFast.packedGroup 6 0x3d54575858722c504d61a5893f127a1d5c54592a9093613542668af315c20b0423c40939fc23dbc575852d223100be29e88d8800f4aec96581ab0366069c03582df0b3a064c8e49237157224f449f8af90eb20cec1c6815310662bac26e85330b0e1c948909217252204bc01788e32182218c4538a7306420c7c02781ed02462a7c09a922f216a207c7a1800701263f5a419c1a7036620cc56b8153071a0cec3ac8193239201ac82481411eaa29cc56490c711c6218c19081ed254d20ce0a9838d06761d640d38193239206cc4338aeb0a661c94419912125222b2409788e321b2020c4318a731e860c8485a81ed153d219e8aa8153071a0cec3ac81a7032648dc8e481b300d641242a2814114e62a2c3d7922f2252219c43188db11c6431c5648083244e3d0c91a90b315e61f7c33586110d361bca894c321063e07b41639129153d45562c5833b0eb2069c0c991c903660ef49678aeb0a661c944199121242e4554564812f07a619ac2a4808315e63d7426a8426a59f069c0c991c9036601ac824814114e60ae4953d2a7153d431e29e90c6a59b134c09052cba57606cc0d38af91ec601aa917c185245d4b2606c8116a58f02040bc92c584a6092c0ad9114a58701ec960c13d02e14afe26491eca57b01b491a811c87cb04bc1f28aeaa567134c2374561874a15821d5c76b07561f82956c0cf01a2047c2678ae08ac30dfc2b0516789a604728b0c435099211aa538caed058229c2894c3a506fe0d9a867c3e31ade42148bf80469fbb0ae453a4e6b893a433a035c06b22cd0f962c38fdc80d74a9495d834500d61c9c0d381b307ca42bc7358905111e1df430491c70a7a14cc5758ad715920f74041916087cb06cc0d383e515f13a460d992ac9cd70d141ca912887cb459c0d981a715ee0f948e3440f8a3215e21f2c40f1d22134c1f28e6b06ee1c9c1a281b3034e2bac55c85330b0e1d6490b915507a6198c54580c508dd3a460d981a700d62b5a1f2d1c700d6069c0d98ad7081e064c4a08a8b09a6163c34680c508d604742378121086e10e421a805107ca03ec7e790b4881f0d1420787270ee21532207d1c700d6069c0d98ad71cd64aec2a283770e4e0d140d981a70b3a2ae45798759071a054c2078e91252a1df47e391bd0c122b2404083dd08513a4647288ef1efa21e43db92b9078e2a7c37583a51d21103e2c78345093613242688ae1081e2b222a6c74f1d15103e29e860f07e6103c47688fb0aa615343dc4e6b8e4e0d143b892b30e9e39aa959c34503664aca95dc1ab0366069c50452b987220af41e352b7818a048295ac67304f94a866438578a48702640904f678b0214e47b348df8dee237c23f406b80d6459e0d381b3155901ae952858b0e4e0ddc8b3806b034e06cc57c409189aa1c32035c1b3254a0d1403584df0326069c0d591c9246e28242a292b315721d641c6924315e64a84564808320ca02442948fda81231684545901b2166024491a52a182a60e343ac83770e4e0d142c5859d0a7a4a4447188e511de20944318f7d10f20c843dc83c703d615642a98195114e033c14883f3153e4a841d282b6a4870ddc39383450b1619ac92092430c1e3bec8aa88f515920af436f86ef0a0222440418a9f20423f4457052b3834e06ac5048545032647241d0876b217642d48de8a9f07220ae470352b184be09f2957ca65057e267a952c1b325494a9e82790b4a0b3123c295440f8c1e14f4447840f0a0e3f1a035c1b3254e01ac3b8874f034e2bdc556834520b21c940d3853315f22b2441987591cd62ae2035c06b034e4ab60d58a0880d701ac953c1a715d501ae95281a7155a069c0c992a706ee0d1439285850a6615248e48ab901061d64035915509aa4aae3358af2a54f41640d392a6a553020c91a8120a54f3d4c57c52a5834e2bda2b0c25f0ac128a619d8345069a28a294ac347252949061bb924083b71ebc1d287e503b60db2951c15b07fd4a8695086b70d722dda950cbd70d8e2dfa94fc34b06762cca94ec76b07421f9294dc15d171d39ae1d08e6b07723842791c3fb099a3c8a94cc15d010e3b8a94bc7470e6e170a94ac6110ef94a4e32f8440a15f0e5483f4f31879e3cc21e5c3cb10713ee62c2860f2256222430d850711ca3f1a3c2c1f91f71103e447888b0f0a42bc20752918eb20cec3bf528f8bb218fa946c395071a2eba945d28b16fe0b04594528b85720af459c406380c600728eec36f23ba0db23a2c7450d061f328a5c4cd0839100e30784b10ded07fe3d1914a80df1284068914c80c7165c0ff806f01c2100c0315289810a10b2943c121090e045a875c03d24a9398e2d790ea85f7398c17d8d76a50b180c12852838c0e0842935c5af24d54a062dd85c10ede48ea93fc24b1e8a094a8abc533215942ce0419156808b0114859527d8dfa1f7a637cc6f07d149ee34f86110a7d49e602081e69fa313347e85277810a094293ac1d5062d49ce3b687671d8d236625888d8a4e31c4c3a685af0edd3cbe105820d00be181a1ffc3ff1e5d43ee03790faa4df01bc0ff824a90af3e243ea45eb8bd6215a7eec5331fb912162428578a4db178c32a86968bcb17940f3526b8b6e1a5a928c5170a2a494419652698b6216f43a65267a4c645ea102c205065d49967098e890dbe3a0a288c5110af1498e2d985bd0d2d4986299853d1769)) (q (ReplayFast.packedGroup 6 0x238c56b88251f12134c3ea811f0ab244e2037c7a9010214f420484df0b22151483283cb07e62b842cf84cf103e047c84280e100dd0f2e2c887570f52166c47187830efe182438f8fa11f4a010c87287cd07060f2c19081eb0bd6093a1e5c75710d23ecc4438905244105ae3ab90bb218215140978aad02d62baa1cbc0930366013c0348e9102322be41ca87570f52020429e859d032613f4575838109ba0ecc91b81cb15720ec40a9920d15c20fcc44388ed10d21824885832083970344961808121760b3c3c29251030e4774051809d022d04663d481b3010214f42ce81931ea6405c08c9237155a2ae454f81530eb24ab41cb8aeb09ba3f547f688e315ae229c82981ca872f0e5c269903b20090e5e2a285910a7a102456b90f10e3e40ec870849b099e238c570889120e50df628a90b083970fcc570419589f641dc7d24069a37a069c034417d873a3b62034c04f08121dc403486470366235c579406982fa0d2c02786150a7a167403481cb03662be4892829f0f0615642a988e3104a3e243ec869b1572054c476819507e20fcc06788cd15c1072e0d9928c80d3024c0be834b009e185495d853d032606cc57c8757072a0a7c3c1879f11de21e491b8397078e0dcc3da8a8b0d16072c0348ad709a603142378673050501a634587a9155a01a43e6815d0812110c7f68aeb09be15148c587450e6a495483b828304f613ec05d826302723f5c2e1801d0eda10141048c010a55072e18c82df059e0df40e58df8872f0ae454f8a8b073a0e0c1d9429f8eae23fa0bec1a7012606cc027834b02fa185429e8f53202e2ae454f8759067e3ca41cb417da42e185420487710c8e3832034c5910b262bac56b872b20e9016e1a2834b069a285a027c1a725764a940d9806903b64a6c02d911f224a4a3410a80930b3a064c57c8aad1572054c0be8aeb09ba14cc7ea88e3104a218c7c488a706421f543ec804f0bea15640ca847707960a7a0bed11f0106164483290cf02fa0ec4736417d9282020c0be801d01b2045c91a8a8a83b7024c08cc3811c29016e0d3805a80df0074643809f0af2029408c405b810601bc0b8812f2536024c0c98af9155a1d5c1ca805b15d614cc0b5c72b1faa42b4471855110ad016e57c8aad14e64a6c3b891f70a921ea426f90070b22433c0f3816b153e0ae40ed805b15720ec468e8c491e5d076e57c875715e61a7c30887d9120a241c44788db252a1bcc38f90b880b713542a4808302ba05cc2c890cf20ca137c3d490b32036026400e8f3100b6109c2168c0107ba13dc20a8f9724e60e0c3e6416b8b22433c041906509be2be43ab893f127a4a6c3b891f70f520a140b58ab91fb6148c0ad801d190e036404f857920324a9c08c843d08722bcc24d8ae108f22b5a0b5d20b073a321c76b8a8a80df1524041809309fa437494f806f034e020c2a490dd224a167457c8a7315d62ae454f84dd0a66054c44a886910c63ecc44388e3120a0fc419f8f3d0c1211ca037c0830a924374946809309fa069c06880830a924374892877123ee2be45398aeb157214cc0a9806f15e6184419f88e3104a3e243ea87d90ab21a6c34e819515c2033c8a5406f8106135480c806f0242036406f86991f2d034609b922e80df020c80c80df09aa04847f492a9018204dc46e4069834e06cc95d92a50106024c2ce91211572054c3ac838d067601bc55680d100d22a7c0b58aeb07de3f5457988e311de218c43c831f25722a2c1738fe9225e2b5a0b5c9410106164483290cf1fb6056c2c884df0b421ea4643801d0af248e4052811680d3085419d87591282020c0b580fd050a0e947e88ae102fa076c57584dd0a663f544718863114e0c841fa83f703ea20dc40980691919076e041859120ca433c964801c82fb020c8ef40d18126448455c833b071a16842a48a731fb614740688a9f1e5e07b46db40d1a02e0e9490b8e0680df448455c833b071a1d644a085a10a92020c27e838115d61374299817d237a436496183ef026e3f6c579851d0a52056c643801d03b62a7c37b8ae101a233cc0a987a9014a028c2bc836f0b260b1c56b831f10d601ba37bcf2301b63b6a0bec33b0eb2054c2ce817d153e0e5c4348863110e238c1f8833f0c121844239c42d09aa2bca0bec33b071a1d640a987a90b3a405c1d28af30c220cfc47688e311d6209443188db063e0b1c1b5817d0aea0654067908f15c211cc23b86f6a59f097c15743ef89aa450c31d812107de1c32965c33b068a2a9a964d2392591433e2a4813f219d477e0ad91dea54f42cc90b529b86760d1494d8fdaa54b069c0d98ac8a5131cd485b521795e60b0453946f78c220b0437b46f587f61bd2905c16724153fa626892b68e931d247f451638f4640128aac68d050544a62cf8435232e4664773857922be321a208c3f3093a1042890c15d1fb544661d28ed2a15f038491a5049856a016c1084ff5a0ca00721cbc153072e3fd27dcc5e30bc23e827b0c72721c1237e1f980d10d42237a46cc5250a2a18ec944486789923d82419d23504f1207e040812087cb0f9c233413589623ee2049c007254901ae2999118800f471c00390af1206186c0d581b3034e01ac0c992371412024c0a083e4812742bc4828fb3111e240c30d83950eae4304539834b01262ae40a98895218e2b242a48083244e05cc0ab813515ae) (ReplayFast.packedGroup 6 0x141c3e9510d8ec60caa856cf8f20d200d40a5509f8b5e17f43a9879098ab31547978dbca10f1e6484f4ffb8d4e10cc8c691a09f4b152c7fd4c8d8306323276ac68b1f490eb676a857707593e1628384809daf421c2e14c8d87463b5a050c0a119193dc63b18f849e4f018410749e79ee21eac85e49ab93ce06f44d54d079c1e22ba039c15b00e622c23e5c7a907061f2a342c6850b8506566b78194818f17643c640bf817e031c00e48838792220a65dcf2704b132ae3af87e487db17741f64bdf97ae1fdc5ef4c9f90022d725fdd0ad17f5326604a864d04b52e26346846e8f2b1e54108805f0a5526364c689870ffa2612378c6f110021ff45c046f1971220145c146e9a0f60ec2370c6e10de21ba475440c98192026c0cc40078ffa001a64bd1c72396472264acc95193e06240c58cab042e32ea64acc97192a063467e4c97992e063468882171a0d325e64c8217192d327e0c4818b193d035606a881d108520e641c8845221707d4002825ca2131fbc3184f318a923cc400e8073084d43c68788b3aa20f01448b5510582fe0662878c1bd14ed42360ad80dd03313d5604185490b1e0f747aa84d1219e109c09c8f31017a4232872c4a12451265e0de81b9132d43860dc81bd13a52ed60de8bb4a1b3436417a82e91c7d436669582e11a3d086e10d822d1b41432e1858ec2a173176c3c3874ca16f004c00b80f8a1631b7c3738eb897f72fec3fa880717e92fee5f687f717f542b63f88803100a2fc23a8c00b0ea1426e9358f488ea3028c3a84f678ff63d9a11ecf2f041a17f411e4f678e4e3d9a84bc253049a423e02a821290b7298c15c8b4684d70e9c0c190a31da614a413581a08bcb095442d81f283c7179413f81e2814302840cd507783da36f2050c17902ea014401a80a0a0eb00dc839c5df03cd41b60f68b2ea0a7139426f814aa0a338b43bb8e34a07740ec71686dd1c4d40ee37186df1d4d0c461889278a033002c07c4ff9a2d2463c7f7c16303413fb62a28fee987f18b461f4fe981c63faa707c8911f12383a263c7610eba170c7b484c69fcf1adc85f4fd58a961e3a7e8c22f1e2d0a46026829103e93f366ab8d73044634fa67dccfb05da35da518c6071fb128a65148a309f971d6c1904fc188461c127dfc38322a53e961c2920e9e531d6c3fb88e09e4734ec74582f51b1d3c5609481429e27137c27187529db30e4c8874e9182b241ea707c47f08fa141c84c4d298a4e0662690c7d91f9a1202646c159033d31263d787de9803003400482dd0b72084243ec5d1089621f217ecd211a520bf467d4bff9ff205fc9084beb8ebe43325dfc5031eed28f67ca9162942f1fdc4008bea8f7720043dd478590021e1247cc73f0a8623e249fc4a1229924f60da8e0e91ff14bc89a44fb830a13ea21ec52f0879236626a88d891df1d9c85b48ed8a72498222ac45524d9237e29891e891bb043c91548a18a92489a444c17f1479221e1ce8f1288d315f4234487d805621f2435c7f3221921a624e905090af057c8b94835839220d2412c6250f15204e38b8752884b18ac3c843fd8c4a0ff421247cd8c6e1e323ddc7f7177d1e163fb8bfe8ef70e943f247558bd21d4a3a8c27f0bca09e23a2c7610f251bde24d846e8deb18943c946358bc21d4a318c7990f7518b627284e305b902ae13280aa867b0cf444a46298a863e9a2fac6310f21131e315878c881f167c21a84c7081e1d522f5c4cd0de9179e26692488b3b18b42ce4327873a07e48b6824b064e094415782d90bbe3c522cec6210b85166e27091068b0b16d42e0875089f70b5c91644e981ce13762648479886a125223bc6950f9911ce39590e0887b15f4274442d868a3f2a20ac207056110162cf8fe688070f9c27d40f38082092a076c0ed01e50fde21a84c521bd0fd61d286be87df170c7738fc08797133c8824397880223321c8d16d022d0d9e3bd84ec869b18541f9812f11110d1e28e815b1f7d0c36200852a860f18541a3878285cf15fc92f41db9f5a3e4a09acc87212e007206dc611067d03361c292748127027c066406f810a3fa2034c59309a202147d183dd0e6a10a4314909b0c69018e90c87e0805f069c017404f86760d34517402f80d2013c049806f1d2206cc0178af300c60d1457c8757072a3f1c47188631f121f64545869b0d3a1a7c5708a9f01ce097c0be82b3157207ac0a9832080c706cc0ed8aac805f020429e8af30c1e018c556834501b62ae40a98759071a3f1c47188ef10c621e418f82c715160e0c0e58a9f057a4ae4173830715ae04d40178aea860f0314090849b0992237c570402f8b22183c3d1802f0cc61f2a0e5c3a507060d9a06dcaad068a41b454f8391057a0e8470340638c1e250429e859d09fa4304961813715d604bc26e80631572054c3ac833b11da04d41f883f315ae2b84264843523da432c24940638c1e250429e90bb20da144c54f81cb057a237c5708063060e036c56b8edf0b0a44ac34d88a111b6100a183d2bf00c5072e4a0849b094e2b848f6806282d748d408b41198086179a037c0690126064c037833b068a3a4404090c103662ab491b8ab902321ea41c081ca82331e8c70a830d061e0c1c91b8ab904a63eb43b5862f221101be0348093009e14f42ce81931d2202040d9811915f21d5c1ca839702d648dc5568ab902a601bc5758fd51fda)))) (q (q (ReplayFast.packedGroup 6 0x2d863a18b60927306f449c459b8b46060c2cd4b618a8a2d826bbccf924060b8c1748d76a07f092483a50238ec6168c0b2923aa03323541975005848e05e23c2d1b70f0a2fd27efccd50ef233827cac68724993e0632691a29edb052c00490189def05047ef4ca7994e32e410c8c9c9dc71fa48934db591d22de20e3c1c70be6180262ac68d0e1123ce1158da08fab092c88a82528f2f0564930433386662a4a2a7d05d14f911f60f5927686670ccc1c7839315023fa453e433386662a2c7bc8a810532417453e8f3d0d3e241c44981c113f23a4406780e5150e12a423f847d0a0215542a78f28881f12a434e8c76866736d45488a8b151a49d477b8f8d125e0ccc4748a88866723cc53f8333151e2a4c2c9872b0afa24bc269902314fa1d5c29c8299068a0e4c8b1877f025e238c8178f8915061f643ea90990d361e5c5438183081d23ce5498333151e1d5c77b84d3125e07044fc84fd20462a2453e857d125e0a645ff8fdb0a262a0c84c8f6d150d0cce77b84d30d1224bc2c983330e7a40143d288f321a50cce7bc8a7f1dc6298c549892f0b460a64540833324ea152c8118a7d073207b462a86e9180636da77bc15924e93b8e31c870c9b6b2a2c5428db5152607044fc81590eb60a6482e907b1d8a29f4072838905ce2a1a72ec39905cd36d67bc8a809b4706642ba8fa89a37241c4498e6a8bcb17c42f24b9184323832168c73705a12db63678e32849f01141274b61828213fa5aed0ad05ae4432548ca91037a2d825acc14124310fa687483e90bba1e325aac08702f52d46250866b0f32442434e910f11e92d3e44e8a48969305649124b098f3221a63ad839910d128c68bf913c906f0c942bbcf2114610a662bb81bd053115de14c85770fee2a4a14ccb6d169e15dc5b18953169220dc14c8b090fea2d6c5ae8b91219a43448648639098e2d2c33b833115160dd40d38b070306346c2c987c316aa2d646378b5107aa397268dc5210a36195c3824b91a1522d225b6c57716c62d2441b82990fea409c5ae863921512dae6da8d3f05d6368a473c58711cd2da638b90ca96cf056c0bc4b658ec2187c3c94b538ec21d745a94b598a522e4404386591dc52d4e38690f90e150cf60a8833c969b31fc63c821718e12d262bb8b6c965b3e0415a4837965a15dc3fb8836961315dc14c919b079a2c243fb880714422da2584c5770532466c1e68b6314421fd45ae4a2381323afa510c5910a861cec831495581063f6c039817102ae46122bbc57714462014403895516ca28848338b08944306cc5114955944625545118577144206f44978f9494431d7c51185770f1a3f5431c81c124f125564028ef68aef288c2bb8b6716d62d343af8f8b16a625543c68fd5223e279c31c8a210d6e1ae4531834916b22d2415c929a969b15dc5118b6b0ebe2d9c7c58b5312aa346c3c4911f13ce18e481f86b70d72298c5a68b5916920ae41a0929b894a382a68dc57714462dac3af8c351a35440e35586609447288c50f8a8b1fee40022bbc8010aed3e7e2a187928aef15dc5964b6f9b6208bc6cb48e78a6213b22bbc7b516ce2dbc2a585771002254c5f588e71696298c5a38f53169e15bc0f68333180b0ae46cb46af8ebe32ac88187e08aef20042bb87b512a62d9c35c8b6f0ebe279c61a457790021ed45b386af0d720ebc7cf85770fc515be2d08c051e5e15bc85e528d8552301293cc84f13f149d60e089f8a153213c54547e5899e496c8b845778aee42a2302c20d180a18143f24c9f841a30143b4904a8c8b16e43224781826616243c04b67993e2d844038b66993f1ffc64f4ef7837a2a3a5b7c8010ffa2d7a5b5cb61100a2daa5b6cb6f10021fbc5b14b2d943e288e0da8a8a906f0704511429985322db44028b6285331fc43fb8b5e809b0a640268ef701a6207441b4475965a2004594429d8bba42aa06ac097053a11d406a825c859b15147d0412382460b32939c78b0ec61d7416e526d8b7a1d4a930c08102f5497e34587caa3d705748f552578bae0f64361c6c303a14926401802e9137226c46f5083a10214aa683c6a7210531de6838c769f0b15547c2487f8ebe21fa90ac75b2131449e3928757224d0b463d282d0a133464c35388af11223e2484c9214a473164c34a87caa45f164426f8fb70e76466c3e2804308be43ba44dc89b112239aa915c75f214548a6071903d210a35bc08b5227830615e2910c75f214948663a18628a42f0e8c0cf520f8a962ffa5d4c07b02ed2aee55d81bd1751482e398873f1f3547de0408176a3eb1fdc1c982e69ff715fc24f8ffaa3d3055c7c843118bd20c428efc1830f5e0e9c1b6510b8be6193c14d910a84b320c441e8ef70b5609628e5cc911d6a103474e51bd8fe21d5c3ec518f894a1fdc756453f87261a9c3f887570a7d419e1d390668e07279c38151739d1a378c14d8dbaa2d30ebc07a87e70ae615dc24c85270341458e1a287570fe2453639591569fa7161c3928fd2800f1ed400351398ec6152c813878f0bb6204a89ac087116104de0ab81371f2144be0ac8198a257029407c496d8b4225b202bc15b00ad12163968b42868f055c1a34197832e12127c3c39f1f0d0bfe827879285fb17dc32891f485f70bf417f82faa23b1a0c88e50df8d5a437a890c4d50c6e495c63650f38a9643ca88fc6ff13cd443e4488f892042) (q (ReplayFast.packedGroup 6 0x256e81a907c92b315dc197495786ae0caa148c2230521138627184e12201250e30182a90425216612191d48b3722f4354412390b2048a013c0270b3502ce78580b291570a348da42918be20a4208ac11504f914462fb84e309c21764455450f8076414a261c7c112850c2e26f84e5006a0c2c0a543d78a1e14421b4c3d706d2130a0f0c1e1062925161bc8f7692871784789493d86922cc23c2c5af0b621b2a07bc4bd09822eca00cc015003203da177c2ef069e33e2245c48b097212d44ec448b93ae13045d843658a4a1f7424842fb8b3e1464245857885e31e143fb87f10fde2fca177c2fb05de0bc467e82f71a5d0bce0ae832c85df0bec17882ef05e6340a1b1c36506c524ee3b38f32828b04ac0a2493992720aec1618b7e9273272c15e89e8926f24f44cb8a090386264a499c18321ed24c635e90be925725740de893087eb1ebc1fa475181321d420f8c03103e1249e2c6913c92471eb488146ed8062495a0a6c14d147918763fa8ed88baf1bb4858457f8afe18721edc5d707b5048e1768122924310ec86f491f8fd2424248ec7132171230e3d888c2815302a494948f98b1e23e2489d1fd001d05360a6800e921b42ec96343678a660d9a183c53d060d10b63fe842c8ff31fe492047b98ffa1ee241ac64d106923be062915488e714cc2394897810a225a461c76725110f6e01883da916b1d842fe8c34916716bc2dc87610c4e229e7cf87528fa700cc871474b8f6223ba0f8c5d722b20742002c005000607c476046d18516025c8e845d38442087c5a642e985d20bb46c744038b1e100a114c2290ba6356c1118d828ba7087410b8e1e845337046cd822f1a81089611282290da208e411b8c7a8453089463c8d97047636c2112c225045208841118c888453089463f82291c19089610f8227044a320a2e0c5d30b823f3410f82271ab9174e2e98b6f045608cc6ce45d39a7e34f411c8d428b83085c10e8b908b7f16c493645bb893e2792011c5d3004516d66b18d570ef235722cdc1891e49166653381ed154d160e58d8b210e4a2c7a2bdd2bb236627d40e08a588aa716cc82a452d8ffe0e4c843450d8d8e45a223dc14b003a056c474400f801e064c0d3923682a300bc64b400f801e47cc2a9850d02b2003c2d181510ee224e41e884e113161d5c3f88f7916923ffc4b3928112ba0e2419d852d0a8a15242d286a7130225c448391271126261c735847a8aa73fdc286400f8a1a003c2a885a302a21dc46bb81590a8a3de4940401b8b22166a007c57b0aa2154c0a887711272003c2df85c1003600642dd85b5002a16643a590e9037a251c49d87250b060a1435386d31d79160e28b85828b4b1a9c1c987d88b330f4427092130af61544874893702a21d5c49c91f50a2e06f42c1d225126115ee2a881510b461dc40de8f7925020564865455382a21dc44c78551a14a14a47e4450d925606f44a7450787263f4a035c7250ffa1d5c03588c28a070de47bf447f8d3a1fd43ec42e78b0e0ddc886415182a24784173847f222e06e467d447fa22e24340da891088f7484c4bb42e7927225140a8847b0fa216fc2dd80151ef241744b3895d0da6084c3538941036a24943cb82e712a111ee23d9221128911ee4c58151928a24cc0a8922121d10b9e19b81ed1b6505464a28583122624cc23f89390fee127c2bf84330a0e15443ad925d0eb6141c173849f0afe166434e847b0a7605442d288e1115e154c45383f320ba140a23dc50705ce15ec29b83f3093e15fc2cc85a511c222bc4598553112211ec28680cf029e3a440cf83a3123915ee2bd8b49124e42a4490457b923a257c90089588aa30b9c7bc905d12ad141e1c482e7093e15fc82e91651ffe2474067853b0b4a22bc4488e0f08f61a74281c94312b10b9e24f857f0d4e1f4c3cc850305ce42641c4839922ca033c7078c77115e25bc8c085470a76408c7ff891e8a07127c2bf85030a0e169445a902088ff24e42bd8f7920ba2594910895b12fa1a9c1cc875b0fee15443ec89071212224c45b85a50a0214ec23f8923019e3a422bdc939095225ac85489788aa315ec2a885810b3625ea215c083085525263af8c488fa715fc219918d221e1f4c45785030b49244e0e181bd1221160e4a281c30b0625244ba89129293160c00c80151ff641d24a1d0a912bd24d62c791fa8b07160c499c1b320c524a63af90b48b0724e41e884e1242648848b18f7920ba160c1e884e12426003c00d8019002a24a40de8943129224cc498838f0eb61e6484c8f29126a14ec8ff891a9253160c2df85c10b7616d44a3896912c225fc4948e6123fe264490a8972a2c71fdc4008990a27b0de48844945928a06f44c2511f818a1a547df5117803200547fdce91169203e24bdc98712f63fec4c8406b865201aa868c1b91355432e0e0891a9aef07048684cfba196246a49bc1bd126d2e2626980c517111876297861c9287129425489352152250a67ccd7719f20b941758cfaa0eb24340db89108b07160c4a0858d0b1241d24b7c3cd12de466c4b945838b02160a88ad0091f2144363968f7ea1f30cdc16083c6a0c706f449545838b0615f483150e9837a2522868c1bd123539860ac8e60a19706fc48850a989aa445a83ac3cd130e466c4c05063879a003c00d8019002a24ec8cd894692ff06dc4c3459b8f52166a49cc93912fd) (ReplayFast.packedGroup 6 0x5e40b8815702964624020829907060a020f7cff718420af40f7866906ea25a2334d22b0f5e069c7a9854b161a253c5878331217a1d7c2d0878f0f263994628872f0e723dcc3e183531ed50c0e494893317fe0c0a332c1a71dc90c0e3af8f5312fe1684794854b034e2df48004031826600c2164d06d171d07be77c854b0ebe16247fb81a712be2c34585894b026600c4587815d07424a7483490bb23760cba018c72d07160cc41e38efb10e221cc33586690cca218c42e861b06060c1427688e709de0b24018901503de220a5ffc54b1cc22ffa5becb0f16160dfc5be8b05066e07b46218f2f1b513cce0d38b0a9e530de44af4933926624da792c5470f1516f62de86cc926706f44994d2da46a479a26ec0e509b9348e00481d7197b01dc3ea49338af61d7c2d084e70f5e0e9c8338fab20ba24cc0c18ec5033a14742464933836a0eb45178a27071628fc15e83a7124a40f40618933031232f2499c1b5074e060c0ce80e51d8a145c1d68a2f144e0e2c8338a4306f2348c49990109a47139c0a38a2b0662348a499c75f1f560e9c1bf893323be34b47748b690bee1e42433c0e510cd3c8e301832e891b16542464b25964a3b9277cc37506f22e82592c80710022c92772cb210ffe2c72379c66b0de53b661c082d1252e40cc44c4181830203c400e49239f9e098c4914e5d8c9a3be41654b7596ea06f45f04b7596ea06f45f14b75837a43444018e5d16f20af40d38b1b036e3a447fb80e50d9e2dd47194e5d836e069c72e4ebd82b2485a72ec1bd1cb920ce12f80d106fe20ca72ecb49163538fe04082509c2303d476d41b7836e06d451d4e0f887619825cacb9511312fa6921811e97a701d49604b7d83aa24325bdcc790da52dd65be8b7b17a61a7c5ba4b7d96fa2fa25bdc6a70d3a2dea700c75b1cb920ce0ea90fb106537e6067893e8ea71e343ae87529b7b03940074d9b8b4647e49074d9583be45026a0cd410026083a6bbd139132900e6269868d171200e438646858106481a193c69f1c6503ce47985c0817b0c9c0799040815702f421c818701b202aa33cc6790d0935ce03d824a9ac343347f5839f203135062a58b65219a35026aac383035121f641e887c91df1a344778b89018a0d4495a45098fb614242aa848096bb0e745ae4d41841e4754004814b02ed23be5c4867311dd2d760ae8f7116b934f616b90ac9a5f134404192b69a5312a47074b95972a09ea68bc0e322261a6605e8698978b14a428b86390f212b56293819e836f06dc0de8a068d872b540de8bc486c73d9423f40a981520d8a359c35f06ba02a42bc405d80ba14642bc82fb22550f6e36183da8c5b168c16e862d0e36489a13cc27914c50e5e3598396807b00f48394a1d95f21fbc57b47dd943a1f7249ec0e518ee133c49e8d03823e00cc08e4a1986860cc450c4cfd85e20b8a50ec05b06860d0450e4b8b99fa20143fb8b8a99fb2e143f88b80919b03942678495119a28b62ba8d28927b039400e8857243e457a3eec05b127a28b21b7c56306dd1dbe3ee86898e261dba04ec09d1e9d19163448e3f1ada0bdc72c45b38b6619124bec29911e6298a344c97d1af20bac74546838d061a248cd8fb10086417c87741a3834629ca63bc3d118ed0a5e1428c1b19f637446d082971c3133ee67d8dbd0512365267dc287051e3792479ccfb110a301c4798e13042e36da479c21911e533ee6bc8d63046e087c63a8c071a8931fe4428d791ac608dc63a4885910a322c1158c84910b08c444243cf879e0f44248800e98f70fcc58841ad836e06b45234c798e1217dc38647a58b221e9439a87c881ab193c06a4c77879e31dc00744238d76003c2114c6f98de011a2c2c68b22e909162f481e7048a16148ae8b950b2e24ec1964c77899e124a60bc4d51f2d131e2a58b651ed2131c7ea4bb382de414c9024bb1802211ea5c8c0130012052a5c3c0e91dc91f4e2668f96819300cc3e980c885c743641718d04936f002c68b480985ca305a17ccf2310120bdc17c8d04901334ac1808d788ed31cbc39c86391f811b162a58fba8bcb1b143b4877a88ef17f48ea815d20d222c432341bb862240fc3c641b18b722022002c297000a17920d4c7a90b2611da0d2c1a5136e06ec58241a5836206940d489c28363266c0d88a72826b1ea41c0813496df163c2a18fa0969b2d3411882371ab92d36706822d1ae506ee0d881bb148d11b62c7846c80c71ebc0314b31a16e3db258fc38f1e5129363d78370932b15dc196497d85c20b946c7442b992e10ac2bd41bf932a06fc4be442b8a4a14542154315828e051418a4a3d94d20d2c55e4a03948206d457a49f5837a070c4ce49e593ca27d470082e11ac127d617b82e51aa927967088d5705d637e24cbc34113230ae41e343a982ca0ea4077498f8a36195c7d8497f8a9640a24bec995038206ac4de4933874e24ca4bdc0a301f125e656b81c1140525de327829b04b925d6397871c884310845bf87ff1705244e2c784048a6b150c29544219002201c5c343f987f21084297853514811eb63d587ad1f3645ba171cd7905c635b224cc201065d00661e7800f1226006435b849892e742ec64b45dd8bba176c7d04971836629324b7c1ed057236624b5c1bd12d3069c5864967949a06f45864965834e06f458f4961808241ca4afc1bd034e2c824aec1c31365))) (q (q (ReplayFast.packedGroup 6 0x3a4406780e50cfa0dd43478b33174a265c43888911f1211fc7c287d68d1f0e4c3fa82bd1e7a199481a467d8d3e2e3c1648ff11e79164e1de80cd072207940de8f79057a05645d781b920f627bc07287970d9e2f7459f8c031ea10ef60668031072207941de81bd0fea05645b883750b261d6c1c78331037241ec4e580e50f2e2ddc945903508fd164e76e8ffe877b06f45c24031837a03342a58391006207940dc81a7026e0ef433e8c9716161fd4616854b20560ec45878f3d1206186c34790c1025e164a347cb0f16160e4c5828337188e3cbc68e4593929e1cf42a580810b260df458a8f3f11bd19f60dc81370a96069c1de81591f22152c15180350fea04dc5ab8fff20f60e24067867d057a1a7c34789d512323cf40c0890713c6224c425893f0542277c0f6859313851a3e6de920e8cfb24ac90789ca8b270b5439e8593218a1a3c764867d1f62189c3c840cd819a15ea1ddc73906590336066839103ca06d40de8f79148a289c5158a2f139a0f443fa82bd1e7a0dd481a40cd872200c40f281b5037a29140da81bd144e1a7c15e83930fea24dc273838116ae28bc79e8905120e3ecc42587a7077640440668a1b03da2254150814f019e41ea3d3c7f5036a06f45138a2f1e7a242c43c8381072624dc27390f91436033480843158b261e9a066c73d03aa033418a8ef319792fde0dc8bfe87230e445fb8b4906052ffe4f48983241d0c0e0de830297fb02ac00e4bf7872228fe0da81bd147d2fc682e893692d706f45f84391837207941c887f5100e2fdc4b589ef23b2262c2a584e70e83056407181991f1a05fc7eb817323121d024b5c7f5100e25aa5fbc96b13de262c90791d892d706d452243bd93de262c9088b22872311ac1c88375169225ac23583911692152c06881bd034e325c1dd83bd031a40044a7837b19711b060ad806d02f10e4623584e716ba11ac5a48391192e079427381bd034e2c345878b2302661d6c1c783310d822c1487c887110e63e2430d847f0fb22c6434d80e709d2452c58a88df91be2c42360c94f010243040bd89b702b6055c00e91890082045c6b980e7054e0aac58c869d1cd10e462358b49192e00c416a873d08d603441c081e5169225d40de81a7129e2c3c1c88bf701ce152c04092c302f60df4293815b0f2200743de86c11dbd0e461c7875b129e2c6423f890b10f243e45828081258605ec1be839122da056c79f811f0d32135a4bac1bd23b10b563d4875d05aa25d25fbcb0f160a0b0419b8e0488df0e148f7446b926e41742bd43df83fe11bc23583df21392cae3b191ea92f707548f88ffd06251ce629586071e4d11e607a847880632cac01884e70a961d8c81386c50bb60574888832b065a0e7439c403196560794018897b177f06e40de89ec970f03d475e497b8a9625f42c48379037206f464b8fff169227bc4ea891916fa056437489cb0a0603447c881790e3e04f40288fd50f1a06044bd8e7d1e8a271c1bf917296fb274c17389d4965700c449b49c5a3b60f1a4cac1590a961d8c6cd8f8f215a2274272812b132926263c78f2d0f2500c60f281bd034e27140188f7902ba3e3c7ed812f0b1225f45908b2316221b141bc85310e3e25fa40ecf65132d034e40e80d286f702ec91a8fd716cd0c9e3f783790b121cb45df837a806327140d381bd12fa00c44af8bef17ee2eb45a48e910f2e2e0c0728c03167a1a7c36781ed1b9500c6018898916923a443cb80e52516003c3678a25064e2aec173920f173928965b982e7241e2dc24c4c3790a9616245878b1d23ca140c1c7890b0e3e21e4804817921f20204582403186f216245d7898916462fc44c58b490f2e483c5c2928b00622e8a4e2c9c514073de42bd49cd87260e3c51249c5837a06d44be8a2f148a290c1738a2b20220dfc70a497fa08613b21b6c25f0306038c1d192251d9e0abc1b682b502c634b43018ee692fb46e45fe88010fde2fc2498c3832291248e0dc89ea8e8305647c6819902fe3f5c08b467f870a45420ffc6932359006639b8385003207fc345911d0abe3e4c4918c4883cb079433f89648e6f1cdc90d467f9fee19fa317c5af0c5e425a399c73305760afc5954733939a0ae44e2467f83ca114a286cecf05b913861d784e122b6003c5c344e1875e143407a84e08c57412c33f8fce89c314a40cf445d874e060c1b84453837a280a0f7cd31078a34420f2c1ef03ca24c221ec589087a13bc0998b0c885f114c22e857883cb10bc3d790bd0d561adc3af85a109ce002c7c58c351faa003c2a5815d098e13846bb400b8f5e42f43af86b70d621aac9158beb0b42429461a86fb0c563f5400784c709c207940058c968153004c0ab8fd88017003c4778595015209fc1a983ef0882002c05d81e704f909fe13d90eb04fd07960f2897c885f152c3af8b651faa1d04399875f1292429449486ab0032170a127c42f049d25a65cc8b9311362e5a1e8ca2b066228ba00cc3d1003124ce50d8337145d24c63af90a50af5239e20b85768b7b16e42de48838d8e003c7cd4739a00a11da397cfaf217919a60dc89e88ccb0cdc1988b2e83df07bc4998ff7192d07be0de81ef12663fdc181c1a7163907be0de892912660c0c0f742fd8ae20662140c75f1fa907be0d38ff703de199427387af129e42f42a5875f0f1e1e4c39787391ee624c417e86851dd2) (ReplayFast.packedGroup 6 0x6f4018896500620dec5cf81e517ea131c1c9832717e60dd409982850b1206a45fd81b908a60f142378f7913d605643748bab1272033c5ec86a7087a0fcc0c880ad16be42cc91c8bb911362f221f9c6a70eb62084411884711223e2444f82a10fb607b42aa90f1090214041f984eb249e2ee221ec6a70eb6155c2ac87db1206241c30d889310961204150850107e607b42758bb9249e43c20d4c03106f62e7c0f28bf5098e0e4c1938bf306ea04cc14285890372114c2378f7913d605643748bab1272033c3ad868f17b22fb435385a51206241c485861b112621e44cb90f116be0e0c30983d309de13ac38f8501035210f42404613a2862e245dc8e6b1791131e0de80311702259401883a308df3ffc229437b837a0dea03bc939001e01da1bdc03106f6248a189c1d508de0c4c94b813d0c460074038825286f700c41bd89648857098c13085c3003a1db48e141e18e8e07821bdc37b0062131c5c0839308560de45f987a916be26141b981e516ae2eac3ad81b514823a4449c8077019e2f645fd8bed0cfe43945e444c788560de40188bf316be32344b2443d88662f22215c03112ca3de40de842b078a079401882f108a625940ac81b913d63e345d5898501a20e045a481831d222e2c846801d258643c46019036885700c40dc89eb12ca114c1bd8bab071e1d6c5a4893908562e043098bd8885705647c6898501a22d240c18b81211a0074961893f21e10dee01881e5037a2fd203bc0d1030605647c6908d246a365400e403186f6204438480770062069c2738769042a10ac69e854b16ca05743b1832b065a0e746a0442b8ed2213410a895f037a196c0de8b0d06ea04cc4a78589098e216c38f8677060a217c45184ed087a14c41e98b110c6e10ac7c546778cee0734800838304c609ea42dc2151262213a426c4e7109a06f45ae885a8ed3255c3b48763219a46fa3b4c95f037a325c58290c9219a14a42a58b650c72139c040825304a205dc020913f037a052c345894f00261da41094957a37e213459581bd10b72c343328326909b06f458680cb064d0dee408803100ee1c240d3837a8e7b037c8b6923503be47321bdc73d0b120dec0ae86c50e3e06f44af8c971f1e3f6c58883790fde04bc298897e86f71cf4068854b0b1206f44af8c970196253c58783790fde140c8f2871f1206242c7be88792212198c4268b05066e0f1c15c900116160dfc1bd9152909b02045e2817a9023069c0f28077102121261a88956902306f459147c78ec21d747ca470980ee15ea37bc37f12f519961c983951615032e1c78395161d01de01880770dee06e4065465b8cca2ccc1a08b8e8a130e4c1c78b7281971cf428480ca88770e4c1c789c8819705642a58b651692032c3b18d6081972d243d481590a96139c0de90e11ffe41ec0ba82a313aa24641ba8b31006a0cc4263843b20a616c433b86ad242644dc33089df01960d4466745098e7a3a4449c800f03750b265c78b9916e21f1c3ad86a705922134424884b10223ecc4838509064106ee3cb81590a9622740ba82a30376237408984c70cee1c2432d827d109d1f1e5cc8b710d4e0b24150473da04a1cf41c0900d0f8e1c041e78fa48def3de403b81590a9607942c4885b037206f45df8b491ffe41ec48c89d5139627bc1bc87990fde0e2406791e516fa240c48580d11f22186c7be8879054604bc09e892700a20604331916b13c61bdc4ec8087138624fe19b89908def14c41f9886909d6341c4ef83d30ded0afe15f82bb1651216e0c18077006207943cb8b491ffe24e4846820b0712003c42d8969037a24fc4b5895b17422cf45ed8b8302661a9c44d8bbb010644824adcef90f2e0c9c5128b2f0572256a4b5cb3f175e2e1419b81ed180925a60de8bcd127e2f2c1938b9690b701dc7ff83890f2e060c8468b49041624e401881e5037a24fc4778ef9070e216c4b4895b064e2cf45d6896f1705256e5978ba1171e0cdc3f7895a92d32cfc5d7896f170924fe007920e83df2ebc59f81ed170901de0188077036a06f449f8a2b06ea04cc2738147143e0e0c0f7493f9daa287a466cb7117321a9c4b447a78fae4684334c69b119a28e203bc077036a06f423bcf79145d05161c986a70b4a3e148d0407780ee07940da81bd148a290c1738a2a80ef00c40f2858909ce3e1c5f881b5126e06f45138a45145e290c1c983790a061fbc8f2871f121621e40a283c700ee24ca0a2c1bd126e06d415c8a1b00ef40441bf863903aa47c4129831700ee05121dec37915210e4612f837f03be09ea1b6c37f06d903367f5805d0a5500c60de80cd03ca0e4401883bd0606260c27384770b2619a223bcabb11be056423b8b9d12d61e9c0dc907b13d21e5c0728b3918061b3c5ef81ed0d4e367a49cc0e51d21237e49c879725151e9e198875b02b20dd41c981b920f627a43cb80e525162f5c1e386139eca169223bcbf706050ef60188a3e819b00c41c881bd16fd00c61c881e5019a00c41de87a712ea06f42a584e7034e325c58683750d1e2c3c3b1815d215a3e3c85d8fdb09ca04ac5828b11065a0d043098477189a1ce2347c3930fea0af434747a7877a0e440de8f328b2705642d1854b242226540bf9130877b00c406683bd0b2606f47bc83930fea0af433e81b921c227541ba868f9e7a0cc481a467d8d3e0e4c3fa82bd0f2e)) (q (ReplayFast.packedGroup 6 0x7bc915878b160a2c2c3628c1b05722c3c1a79036801706f40dc81b500162d240de81b903c6272c48c81bb04ca0f845df42659ef227540ac907b04ce274c1ba89190b46152c3cc80e9033a1c7c4e1863902f62d547c8879100f601444ec81390ec21d740c0842313c621a44ef41e39692152c26f85a30f2e05647c684c71e5e462c133818312724234007801d1d223ffc0ac918b02724194838810f06c20d3c0f18c9504f106ee0de81b9037648844f741bb9692099c26f81590b46152c3cb8f8d098e3cbc0dd41ef849e21fa0ddc15923163e340de81831fee3ffc8468b8513162e8c59f81ef003a0ae41ba81390a0641c2005c54b130226ac2aa920f0f2e2e9c5cd8b3706ea1d045bc800b17ce06745f28981241e06ec748419d87161fbc0ce41e980c206f40da80311476249423581e9036a06f42bd8477037a06d42bd8a2704ca29142c683790fde1e641c989370f4e240c7be8f5f0e3e249c331890b10f2150c49283190eb60b5418186390e0e1a6c8088309146e0c9c51c84330a0228cc3068897019e0fc4690432781ca41ec68188568613060c2a184df0b4623e42c78fa31f4e2dbc0628327131e010c08e908120b10c0e1a4899114350b5626984d5099e28dc5198869147109962a189250611093e3af84250e623e4c4a441e99442290a030c03100c1067640e91e480c3069c0de81b9036a067416a8363037a069c2a58c9703d242ec582830302ba3f6c1338b0d129e0dd40308b230fea093c5858665132e21c47c4852d12be0dbc800424f8ec60e741978207131107a60de81a704ce0d8c5868375192e0c0c58781e91646032c3fa875b0d1e2c2c1278b0521f221c47c491e50fb211fc4af869b16321cec7db919b0b22039c8a584e9027e43bc44c83832001093e0d38363037a2c3c0f48b2304ce2c3418183750d1e2c2c4a78c9724c24304040815702b604fc8b6816b200107a61b18303037a069c0f48b050582099c2d08b0d161e0cc426f854b049e2c2c797902c849f07a40de81a706c60ff4590875f0b42253c64b830309be152c3bd83a50bca1e5412782650a564004967916d091e020c832426582ae056c8b6801d04ca0aba127c6c71632253c905869b0a9604fc12784ff162a0f4c1f18c7b089907a61b181bd034e325c13383fd164a2c345878331060607a458582bd1c250d8e7bc83d104ce06f42ac826702b2498432d8f8d2316168c26f854b030641747ff89391d22423446f8f2f0a12033c16483750bba19f41b1875b1db917763e886cf001e2dfc21e8bd7003a1a9c09c922d069e36e21b1c50912721fd433e83c706c62dda2acc1bd037227544f489d306ea1a3c5a489ca87a305640de81b91fee262c86d89ee85ab2f8458d8981135615549078ba717360dd47fb8be70d1e41745bc419d837a06d42bd8a3b1ef228fc0de81b5145e067452283af05aa28aa1d7c57b037a06d41ba868f17e2289a16aca3f037a06d40ce8a450fea15ec2d189250e86060c5f882d5144e290c7ac82bd0a5a1a7c3c687610eba241c304867711b61bcc51b419d836a06f45178543124a24dc2bd8a3f033a289c15e838b075e0f441d38e06875f1d7c7ac419d81c60ebc0ce85632451140e1a78d988847321c33b427f8706097c13f436f8a86164439d87630f2217748cd83cd1f6e230c1c18d5511323e743128ec686131d7c82642678a961d0c0a08b5916c205c4827867e84a30e740ae832b05ae462c8b6850283f7150c26f80810c72094c12884250f2207ec0fe87310846156477385c304ce0c240eb8f9518661c1c8c8866109aa10fc054801c86130e1c184836f1461156600784cf079d140e197832b040e0b6428144258a861cfc212450388462cb224ec49d21150d261a48932880704fc20143b3990e00741308a4c83d31d7c3bd86c7001e17941d285a10a86137c040920b1e7e39dc05481e90c5213fc26b90ab0a060aac08d41e98102003c26f813f22da0ecc2bb824b03d20aba1d9c15b022e0ecc91a838680c3150c26f896d02ba1d7c2d083a1253a0cac1978f2305b201842fa87390102410409f8c870ab213d447845598a861d7c19784df0b4217d439c8e770d7a15622fac75f0b42150c26f86c72416220c2fa85768a073cfc784824a89df220c3bd449389de285c3f78be487530e8c07a8ad5092503a62c68502819b060c2d180cc80fb2e1c00785430ec605641cf832b05ae0cbc26f85a30a563fac0c18b87075203a42bb807d1eb91c26403880113e11a0e35b90bc8cff0fac3c840cd8ec6033233bc4df11f2163c7738ed681d304e409f80e88c27349c1b845598ec6150c26f8f4112b10b5600d838105a9155e8f6893c85ab1d0c0c184df0b461ea416a85912336117c44c45559302164c51d45018d4e346c8d0443989be3ee478c43e19f6e1cec2c884df0b46060c3d484390f921f141c186530d060f8216ac5a30b22060c26f8fb72336010c39d854305aa431487786531f723ec441285c289df285c5f344c7a3f223a2237c139245910f655d8b7f03da2ce21a4c33906922cca21cc5a303061ea4917419f8b1e038c05583a318ee067c7678163003a35bc68b43fd8a861cec80e43f389a20ff21f3c52b06f701841254327818a035c21c82611dc1093e1f3920b16dd071e0e3882e83cb003c8b641a98102225c8a1863b049d0646882893c8063) (ReplayFast.packedGroup 6 0x245c48a80d10a120b7c3ab87f102b20afc4e181ed20f6033c601903706f2063c0c589ed09fa26ac29991570e421ca40d4861d032e27a20d4c1ed0eae2414483888f1f66212c19f81250542182c40686a30b59065e4e389ed0d161b5448b8919122a1d5c3f88159237a169435186a513c622fc0c088d1027a19b468540e99ef206e401887570fe2056418180e912562dc44e584231f1a36d2074c0310606060c0dc87570fe205640db80e912a62d2c4e384231f1a0204846847d16b503a60db81b901d200c418181830eae1fc40ac800b05920af40d484231d8a41ec06781971f1a020449c908d001e11f45e88b750d4e169427489070d86224c18f843309022ed41f88549112d065e06783830f52060c3e881590b4627a44d5868b09be15142c8857900ba2264218852b0e6a461c20187070936065c4f186a7212616920d4c18302b2274c4b18b9d1f1a020449c908d09d22e6423e8b97063e06a45c942c9837203a40c181b700620c0c3f887d102b20ebc1ba818b13a6258c7c68081127242345cc847d0d4e2e6c5b684e9119a06a62a481a8836f06e4074803106061d5c3f88159109e0e0c83d80cf059206dc15c8751165e25444748423166d0b26074838300620c0c28483f906ea274c49c82c881d300c41898b7316e22e0c39380e886273be401883030a12060c3ab87f102b20c4c83d80cf028a23d41c289ed1742261c7c68081211a108c23e8be4870b0564018858d0f3201ac3dc8b9b13a6258c7c68081211a11f20a2c7f111223e240a2907f17b624e44f64313860614243ab87f102b239b473283511bc241ec6018db7050e0a6c4e24263870a03440ea913b04c2098c18983611ffd127617883871cc90b5616a8b49009d11f68c58ff487f34a7c70242d5809e06e40de81591fee41ec7bc8b63131627bc06e80d705aa03441bf9235003a04f496181df167e300c64a42d5837a3fdc0dc89ef02b241ec0188f79175e0cec06e898b16c6002c5d182d506ea0bc41e283af870638121b6c381247248d40ef8c6e864f200c3fe8bee86070d1419d8b8e85ab00c45d7833b224a05647c68ba308462f9c2a2918b1fca3dd215fc2bf036e272a141c875111e21cc7be887110c61c9c3dc8f610f6e1df43ce879b0a7a40542e385f1115106de15d82b91385013e80881bd009d053e34e8d28809f053c0188937009e492450a404f9ef224dc24e814f0062013c51783af1456249436a87570fe21f441b68a270c3a0af434f8905111e3f1c5198b6d099a0c9a0a7c031093a1fc400581bd126e15ec51f8f79124a41740c189cd009e289c16a87a907061a2c1818905111e3ecc0db874907f243f438f814f03aa44ec14180c1207a0d848f8414f944e28bc50d81ed057222546cb814f180606620dbca2f0062013c3ab87f114560dd42118e05036e0ae42c88a1b11321c7c3bf877d0a7a4054304847d14650c0e3ab87f1237a169433442d5a0ba289c7bc8a2f093a273449280310eae1fc43e88a430b1a0de43cc907f128a0b54481890b0e4e0c9c7be8879145628e4884830306fe1a9c33181d51d1a31e413d82630da5105e20b863e83f707ec73544e9818a4b3224ec1bd0af61544522447fa57a047a23bcf3b04b911761a5899088a70d2c15c903520fd113e94c857688570cec215444d87123ffa215c6492521109630d86f688471624099914c88230af430e839320690dbe2c5836e880717fc3b7406b80d600c21fec5331dc50f8e3d7845c813b09bc04e43d38b9a3f421e8c5450805002e3b8800a879f1ac435586b7001e170a1e6c5b9213d0e5e10a912086df1fbc5a8436b879a25521a3c3cf0e050a562918346832f167c0cb404d812e01320fdc29503f50d8e3b685250ece42521a4c1591ded0c7e3538d1b0b490b4e1699070861b1ebc1d28a4d1e9a0daa0f4c1f9110e35bc8bf824a83c704e427d4031837a06e400589eb001625940f480310016078c5f143098d5a098c70742798b3e1db418642658996248480385c284a342148bf827c83f710cc24e41e187020b3c0f084cf05a210ac92d91dd22e20e5c2b186ad1db101860a0854500c107a6005845283c726140ddc15921b505563d686be80c347dc0ea80812589002e03081a7037a00c40f4800b163606f40d38267161a0dd40dd8b23129e325c2a58a2116421e643f78155161619940f18b0f02ba3e3c85d918b02722c144cb88711f121f5c8d0869b0fca2c620f1c3750a9603a40ce871f160a18e4040837d0f2105560de81a7129e28845908c9702aa2c3c3b1842504a105560de81a704ce2c341ba81bb16460e3c1988319192e06e43da858d23ca03a44818905120e21bc7be888b1f66224c493866303c6400412f81550d76483407382b3180e46420aac94f04ce1c7c0fd875b0a962c640aa8139030a419409684ff0c52019404182c707a62c54588831f0a0a10420aacb19129e099c38f81fb2316097c18c8b0d09be152c8b6901b162209940f5831b1f960b1c175815506124a0c2bb827900da3d0a184c55b0ad215ac7d0837107a619cc477928d04fa302c6088b15184602b406a844e84f3099c58c894f231645b480d8b1104ca137c2a58bb12505099612f82af056623bc34d8e6b162907ee2a5852902ae056c91a92b10ce613fc0f7c13f084a079a0f1c1fb0a5249820ddc94f0a961d7c5f58929049e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d5c3f88b0d06ea108c58d8049160a01a458e82c1031e2c1a034c59100d22c1a024c03106961fc4590858d0f3240e439387b90a7a23d447d8b111f12223c48f92950efa1a6c58e86090372403c4de4045806201dc582834b004a0a144a7894d129600643ab87f1009e002c0658b0f0126036c1b9837916422c1c27e80d104be2c6c2998589192e1cf40228b1d0582184446b8dd119d6062c14f8e3d2352455c3d0879f0bda21143948600808b447c58a80d1129e1cf427e8b1b04be1a2c2c28fbf0722011405d92350092253c7eb80fd01aa126c26784d516322c441a6817081ab0d2c4a787f11e622c4486383d511c6376c6768e6f1f1203548de40db8062006406d834b0fe20e0473240db806201dc4a780190fe2013c0058b210b1a3dfc8f28c970e3e160c482890b1fda050444788790b1e431c87c8b11163a42cc0418c171142419491a409380ee2c3c00c8031160a0d2c3f88b0d06ea01845908b0707063992030c375006216343938f7e804b018403b80931642036c5868381004a013c16781dd0f520b4400c894f0fa203a404080d1059e42ec9618e5b24a208040c385c304d24772074c077192d036e012804f00c2006403b80310eae1fc41a28423163615144b94093804a013c0ae801900ee199401887570b1a0de47e98f7716361c9c77b8b0c80c301dc00c866516162c140308b2100620d2c02780250eae1fc40498b0d09fa2c6c29980db24f62c7206dcb2109fa2c6c299834b02ba1d5c3f88c9701b6241444787830c2a3f6c58840db960e2c8406887a902ba2c2c4a787570fe21f442d28b1917a60782049c077003219945858061164200c41a5804f004a05744a787570fe20dd4211899708222c6c4388875163a137c2a288c31f12223c2d2830716322c4413c826480c300c43f8837908a5009600c80770cca2c3c3e883b100620cec00c87f11cd900660d3806106ea0de41b981b900ee013c018894f164626f45908b0d160e13f47b1873716362c3c29985890eb20cec00c8b1d10060094040883303aa1f5491e82531616080c304838b057a3b1c3c18e0704f623941b08424804b00c4591837916420dd45868b0700322c744018b1b0a662c3c39b837300162c1416080db0c2223ac46d80250bca072c12f856102ea2e52012cb05006214cc591837916420dd45868b0700322c744018b0f01b623ac41d88e50c36238c431861105820cec3ac858912962c2c1c581ed03160c6c120823f09da13ac38880250baa074c3e781248033405c00c4061834e0182034c68b04fe03a2030c06100ee3d4c5914061834e01840dc8077009e2c8c4de8069012604d44a7814590662c1a09ac077160a00c4027806101262c8c0dc89bd00d22c3c19d894f00160e942f29017028a184409a4175929e198c76486f9162a12c42508b110bd62c6209ac38101a2397c32086471e8e177c0398317027a04d2049c06100ee2c8c0dc89bd00d22c340188b0f06761d644a783a5028a200c21188a5163501a60188077161e0cec0348b0b0702381415e8b1d00322c1a034c077161600c4587833b0eb22c3403482bd163a063458d83c5084501a603b8b0f02ea013c0408077161a00c419d875900d2200c58e818d163621843c081cd1f7901a6027808100ee2c34585838b00620cec3ac87a30b42253c21183c7163621c443a84df0b222244447818d163a3f1c5888069219e2c540c780930fa6045c6fc8b18831f0e0c70b418d8b22497c583417580ee2c3c585803106762c140f68c9f1b2d01860ba8061034e013c03b8f63164501860d38077164601840ba90b5006201dc587833b0eb214a4018807716421ff42c6804f0016413c77b812f1636160c8ab406182ea06340308f63009d01860ba81b9031e069c03b804f0062002c4de8b2116162c3c2c687fd05721d645838b0503aa020403082531636160c3048367025e0dfc777418f834e01dc5908077161e00c43fe833b1c2505d60dc818d034e00c43d7818f07560c0c03b804f129e2c344de8b21161e1ff43ac8423216a2c6c28a85290eca05d4761830d030e23a20c7cf530b4201dc02780310606069c4a78b0d137a2c845858b0f0b1a1ff43ac84231636063c15e82b9163a2c1c582808120ca13a458a8197163206a458890b311b24a8c91a41a98a7a10b4471889103f5065e267881f215e11fa0c7c75907161c9c3fe894d12960f1c215887110e6141429e88631efa2c441908f5503da2c543fc8282831b01dc8ec41459646405c58e4077837a01da074c3830d16226203bc04f16920b540278f7901d206e40ac818301a201dc4958b4713960dfc7c68e91211a051400e92351652300c09e81df192901de07480d103060564018818f1f1a24e4846800f028a4a7c03b4145a586007203bce91019e14240dc80310fe201dc4278a63028a0ef4438845c80ef063c7488c031272003c0c1908d02b23e3407480d100ee063427e801d1fae04f4817836c831b0de449c800f0306423401887f1175a2cf491a81ed031a32c203bc0e906fe063c7488c0300621d5c3f88411032e01dc21e8dba832f00c43f880e91d22033c28481b9028a21c422e8349167a01ac59b418f81d203440dc81590062271c48c89d50676063c83d92c3226a3bdc0c089d911da26ac4f1806b0a7e27b4307826313d1063e01881b913aa0cec07489c706fe) (q (ReplayFast.packedGroup 6 0x4dc0058b02826f00bc2808137169200bc1b9853f12fa04dc1db85050eae002c55184110676114a1dbc00b128e483c4ae413780160b7c017c559076e12043f68137038615241a583f9005e3de40058a5a876f04dc1db85490ab3280c09b45499f1e0c3c36243b789021fb409b83731406057400581b303863f842ac854907260edc21584b113563fa454e45599ef229722a4c5810386002c3cc87571fa621ac4d58fdb158d120609b853f001606cc7bc8a60826f14fc4be8597026e002c1bf8a8c826f002c2ac85a90f32002c1b981c1164e0e3c48581c3090221e487c85490a9604dc151858b06fe26722acc00b0ab211742408abd00d6293a240c799001616041b9875b164e21ac481890b1efa21e421690f9036647245298a47090201bc24c45598aee002c2ac85a986fe2a022acc799001616041b9875b164e0e3c43589031216070c7be88790ab2442429c833b163e1bac1e34597801614fc2c8c37f152516360e08a108b1705643cb8f8d12591566566889d136114fe00585590a7e16261bf800b0b0b06cc52445838382282a29fc53f0aee1d7c7bd830f1fa915de00581c10a9114fe29f800b06fe2a3a2b4c4df0a861ce229fc53f0ac3002c2acc37f151514fe29f855586fe2a4229fc7fb00161554035853e8aab07040058ff70a930dfc4fc453f86fe292229ec4d318a914d657a81b314b914967bc8c968a27039456a88668a13330c2848e30866f28f419b833b14ed14367f5850c885b1fac2164339867227f419889fe8a13112c70e433986720d0c553450782ba239c196450580162c02281c00b15cd14060058afc89fb002c52f44ed80162b047e98ab688ff45b423f44eb88ca09dc23344b18016295a24ec00b133112660058a508923002c4d240498bce0122245c00b259512060058a4888bb002c1ca838f149d0b0e00582c10586266a216c66b01d105d63cc875702ea10b2229cf79157d10f62c3897e8867002c54c800b15a22b345678507158d10c60038a488857161c392853311ed10960908c9686070c0c0fd442385e22634031430386060b42201c1a713d10dd6289852523290a0e141870906e90fe60058afa87e30a8c64b43d5821e441a1e7c03702410f0e2a187310f150d862ec8360824b1a7c09243bd878a0f0a1d7cb49192d0eae31c863701150e4600581fc86cb12441b2840121fd0d867e78360870b002c4d640c78bc2031a101c03504050de6348862a86eb1ffc4f64003800622aa1b6c78905e10dae33885a90ce90d9e1ee8ef486c348fc3ef434d8016267a1a5c00b135d0cfe01b925483eb1e1c3c4904703e90ca60ac81a0864b002c53a431f80162bca120c325048108fe18f823e864f002c54f43258ffe201c59e43218bbe3c7a18fc80710061ffc5f9431b897e122a18bc78d05e10c4e18988010fde2cfa168c7bb05a21fbc5de4313967a1fdc5a2430d98122e0c3fb8b8c860f137c29a430387aa124a16fc1c1141d0b562f8861685a31eec5dd41d39fba2a820a2c14503a500f637f803d207e046a164c7311ead0aee95782bb0572266a15fc1110e1902e605c88050ffa2bda14fc5f70bfe1e4a141c70913d109fe2d0824b0faa0c94790427b93a2273c3f689ca84d3168c84142658d6e003c35886ab0b420f3c7e78faf09c620da131c24d0c06425a120cb3910022d0211fc23f17da20045fc40b995ea200458040b5816a000c05c423f900a0c9a101d061011107f650e88010fee2c0a0fdc1fb179a1fbc5e541fb90021fdc5e741f98f1a42f43af87ab114d07d6045808f0a96015a0f0c7650fbd07660ec8b3b10022d0a0efc83d221507760ee89f3100a27b20eec7fd100227aa0ecc7fd100a2cf20e9c9af05762a820e6c64d197502de04a80b6839716a48d1418d80a206320dec64d050e446c41c41b9850e07d20dbc1b314b506d6542849f150d06a641e88aa8317062c07bc4b701ed069e2dd89e0832f0a1c2f88619115a20e20c7c02b0212111c87a80b8831b044c045418b831612d44ed40b18816111c2e580b08317278425d89d6830f3c2c057417586521ee20a8cfd31355051615e82c3133d0506092869d0d3e2a6a09ac4b113bd049657f8aa50d422ba2074c58b0c61036e57b92ab15ad035627a8652819708846a240bd8a161ce2049c12b231101de062916680d7064c0a8406986a60d64195406186d6109a027c9051f662252005c1b5001501363b684988093165c92940458cae2dea018c1d90c5d002e0de800a804b45f4171400b834e002a00cc2b91c25002e022804f0016009403b894f028a325a005c04f00ee00c4586834500321d5c3f88423163615140228025129e002c0fc81e3192e020405e400b801601dc0188b0d068a00643ab87f108462c6c1ba8045004a032c64b8049163a2c1c07e8591042a253c1c1825f223e1f2c3d28de3162a3b1c2f681fd1b7601348728cf501ce2c62024c025008a01dc00c8b0d0016325c0278031068a1d5c3f884231636253c58380810f5216442a283830b0a1a2c0eb8fbf052a05e2005c03100ee2c341a28375008a009400c87570fe21f440058b210b1a40e439380610a7a25145878b11071207e478d849d1d160b64766874c808b009403b894f006200640278b05069601140248069163601ac5908fe3192d01a602480451fc2013a024c03100ee2c141a580250032) (ReplayFast.packedGroup 6 0x358c70982f71c6916b61c38f790b5a16ec2bd926b0d8a057484d9135251d16ee9358f790bb200bc9338789192e15ec34290dc8b5b003c7bc81ff0bfa155c0ae857a8b53152c3c84599842a1704824820c8b2f164c66a82eb1989164e17082f7199516466138d631b1215e437784511b0d161e7ab8fd5028d16162a78ddf05c2375a2a7c2f705d6374a29cd15b069e41c229bc00f16ca3e52299c081103e1c04129444d801627f221dc4f50b2910c660e8c1f0af1100e6b38d8505ca35c20d3c431034e100c25184ab178d100e2018431a25a10c425484ad13bd10c689689dd09822f020d3cbd7034e12dc5e143fd8d1604f20bac5810a7205d21c1c38302790efe15e8393206a14b21dec5a30af10ba61748d6b1a090e2e0058aae866707044fe42d58b820cfc3c842cf80162a5214cc00b12e109ae036801102e106d62cc8a9481a3002c5564011801e004421d400f801648dc068800f0016070c0e089111272246a0a6c3bf077904f6005814d13f2311409e85931ef22a041c5854e829b3ce4226813d951604f454782cf0b2624bc0a68a91036a2a4c13581c1036627e4524920f0b220ddc53f82d505ce2a02135c593038206cc4fc8939149106d609e8a8f244216120a6c26b151a0a647f3814d03690a663da83fc84d70ccc2c2413d827a0ff409e8a910f520b3c14c81b314920ccc1d38183151a21947a98a7d1ff238641358cfa827b04f454984311fee49d209ec593125e07040d989f914922d240dd8a7d027a0b52199c593095212d425d8a87150a3f0c54142cf83820b3c54989f91fee1612167c593125e0a643e882cf036629240e089f90666483c7518a8e859f14cc53e82cf0eb62a042c981b31fd22922167c593038227e41678537150606cc5a742cf8fa20a6416783fd87fa164a299c533150216142c985870eae2a3c1bb92748b0f164c14c8587059e070429c89f906ee2a3a2c3c7d10666164a299ca7f0fa2164c3ad81c1066227e40d98a49066606747b38a630f2e2a3a1fec3330b090b3e2c0924a827b14cc2c3817514fe0a141c982cf027a0ff22c9c9f51515164654384ab094a06d44ce8f5515050b560058a888207040c2a44227844e0b522c5d0d7192d16260058ad68aef002c56945698992325a2b0cf79036d15660058a648aaf1db42aac32f069e0cb2219c4331c3e38a436c8e2a886710cc37286dd1c5d10ce2198e208a933a8437186eb1d61040e36f86ef1d5103fe2a480ff020633422a4ccef0212324a29fc0810a4909e62db8279088112161a0834514ed11b609a82b48187137c2c780c3254100166c78e951d6e37346fb85cd00090f76395848482c345dc8bc816106550c86062858f07b901e6190807920e508f607991d318fd03ee2a5817902ae05c4360802f0c7a243413a827303ae4a1c09081170296135c23680fa802b005421d41e58b1e0b320c5c23d0b8104d607381e481ef03dc0c589d9026a27a2297c00b1569147e0ab8d268a1f002c4d34505801627fa18dc8b5041903de07b831a89db0c8c39c431b86362edc2598bc6898f16e484b430f849a0c3c84b44c38c4e1d12240c7530f2511ee0388b66844b1e34112833f0b8111a63b085470de90fce6188c2f0e7108c66c48e830462323a19ec6a715c5086e2a580f10f1a1e3c81f837c83c712dc0f1421994e62be457b8ab9153e0cf4504407980f2045c09084cd23c5032e10c83f30436032a1f9cc850436358a1efcfcf2145082e106820b0b72004c16e4399873241da1cdc15307363ed47c1433d867a0e64891907c809f054c0278f82847b474c11e41ad895213044d441a38346284c52341a3a35606b40d1407f8ec615a41974049899a0fec03f804887bb0f747d183f309a21cc41ef41e389822c5a078c311067e05c2030c3fb0bce0182075c54b02b2168c7f58763073e078c07880eb065e00742b4813f1751114e0728da286ef05647c685a306ee47e42c9443b8012004c10e44338dae388a17ec5a318060bf479743e189be244a0c8c0e307460ad2048c6370121057e26781910a4e057c2ab419181ca3e340c842cf873e060c01783e11fd60b3c32e442b99ae1ddc674440f8fe6103a19cc00b067110463f4842a863703f418d43098f660c221f9c54707e50f0e3ae83c285931d7416443e1805e3e621c3c02f070d0f3601784c2875700bc2874381805e3c7210ec47b028503360b280cc800b0874002437f8f0e2d4a1bbc15d098d02a627280a8869300d45d9433b8a42263a19bc761203d0c3e3b083cc833b0ddc0ce401b80360f8202ec51f00b9099e4598e62830307ac2e9415180160cda017c381005d04f619d8a80805f00bc2aa40a182b20282068c00b128103260058ab8805f00bc2b040a580162982017c5890a7e00bc0058590805f00bc2088433014a3de41b981c316920d2421d8150814b3e1c2a580d102b20dfc00587990fda16040e18fff20f6099c7c882a31222268c1c489ab025e04f418780c900a21d6c8f2852f003a06041d588e11206242405289a90f22127c30d88b70eba1d844d3867908d110ce49b84118a7e0dcc2bb889d1ffe24e45a48f790712003c907834900161e642c084330a6e104458f84a515ca3f4c56f4411801613b455e4151801605444d8421998fa31d410c8c8a826f002c52c402f8ac204dc01783b7836613f209bc53f005e))) (q (q (ReplayFast.packedGroup 6 0xd641ad812b029600d41298c7f064a03b42dc8ec302ba155c301860724ca15742b685e481db25f41c38275008600bc02b87930e9e1914095814b006a094c1ad8359069e16ec037827104ee03b4271874b0f2a33ec0a881e481db003c13a802f0f261d3c322812b029600d412985bb136e051c5c8827104ee3b0c0ff815d0b2a0cbc107828503ca17942b686550a56110417d8489056901be01785a10a4225f43c9874f00b5010e02b80430a8601bc290879280df003c03780430a86015c1c3827504e209dc0178f9f0ec61d743b0875f1d8607fc4be854f0ae2196421d84391d0635e41a9822f08d1035610a818a80df003c021854300ae0e1c13a827104ee00bc3c683c3018e1e4c27b85210ec63ec43af8ec301aa25f42b8835303e211a2021c00f00ae0e1c13a827104ee00bc11f804324d6498c93386450b760d3c1ac8ec305ae3d4c0378651233e1e1436485e3050a07940b0813f059a03b42af9079055d07967418d791bc2335c1e980951e760952037c23f0c8a0b5c03781e524ca3a2c280872707f1079611f805b0c8a0b5c2dd84df005e058409f815d03e2079429f825283e308ac11c8d8883cb3d4c16b834f064a0b0c18c846d0a8e0bdc276800482c3050c01a82530fb901be0178545028600d41298c7f064a1f74932405b8bba314a021c00f047e015c1c3827504e209dc017858f00de07fc8bd86450b760d3c1ac835b1d860b5c3b681f104020824301804303ca116422a85e506cd010e7d1858f02860584809804307ae31fc228832506ce40ec02d91cb146907c601785571e0605748bc406f801e0e1c340869304ea09dc2dc87b100de07c43b28c4907ea1b320f8c38704ee09d411f86930d021ec403785b90b1e015c13886c9055607c438b84f70ae2179c233857506ce0edc81d859105c2395a1dbc34507f10d9e9328e831af2378466b8e891cf608bc08491a483e30aac2dc83870d0209dc13a823f0d261ec403786c90b1e110c02b8271005e1d2c322834f06b204ac2cc836708aa079427981431d0639cc0f8803521850d9e00787b10b720fbc2f28c52855716e41c3868104ee09d411f86930f6201bc364858f00ae09c4017845108b20aac3a5864503ca04ac316857a85571ec42dc84df0e261c5c27885e70af2003c2b8856b06a611a463f8599006a2404643406f801e163c017843507c20d4c1ac818503060f7c2a78f2b0ad2119a02bc00f070e09dc2ec80570bee19448cf85c300de1b2421a82ab0b1e0b241b38467098a4a3a155c00f00ae17dc328806f0d9225f401785d90b86467c1c38275028e0edc3a5864502561c640a58fd5006a154c947824b05563b6a1dbc00f00ae17dc328806f0d9200bc2ec85c30362051c5c3897d233e04bc1c3827504ee198c38f891d0e9e0edc20c91c080df003c02b85f7005e176432885c31dce467c3b2806f216a1f842de8353069e0f843a78fac80df003c02b85f7005e176432885c30eca01bc2c3427f86820cc45344145a362117c2fb85d90b7a1f54202864308b62232037c00f00ae17dc01785d90ca2170c3b28ee72362467c288838704ea09c438b87310f120f8c7a983f50fc2051c2de8353080a117c22d806f024b1a1464b406f84fe22343214057805e049448e8c4900ae049438b92630f6216e42ec838704ea09c413b802f12fa15c4275806f07460e7c0058145083e0b243c4814702b2482220fc91d09c616e42a98ecb0e9e02142a088c10fa901be017838704ee09d402b9263024a24744be84190e3e16e4097866323820edc765806f192d0ede1b982c90c7a0edc0058af715f22bac564853108790ede1db87b711fa228c47f81b3096110662dc85d9042a31fc3218f49083e10641648349028d13ae4be8571070e00bc1b885630aea061479584eb08d208544368c7e8ae3358c70982e11c0511a64be84691cda35e46f08cd71ce60a2404a82551e7644ca234c97d0a8e0b841da8e40824b015c93184430b720e1c13a802f08d20854092897d0a9e16ec1a7812b0e32161c94784091f46052c021857103e335e40f88e728ae325f42a382f703e23a7a2a3c97d08ef0ed46be41258f621d940928fac88d316e42ec86431e92151c1f3c75d0f1d04961a787e680af003c1c38275005e16b4761805703fe17e40928c490a9d04960078387005e07fc2fc85fd04ea09c41e6917b0c6a13d41338c4908d225f4479829706aa0d4c1f0812507464702092c3250762168c005857914ca29ec5398a6f14d61144092918e852f0ac414b855880af003c01785ad1d8617641c3827504e249ac773847706e215ac0c18ed30a9e45ec31a87870f1215ec09f8057190e4a8c3214057801e15ac2b8813f190e056c02b83e68a9f25f432244f3859a3e842a18a2888ef176434b864b005e16b4761838704ea09c413b83530bd616841d280d513ca17d4329859509e6153c2ff859305c20bdc1158dd71c8a39540e88095051a11da2ffc60b1ad217fc6a4460b85ca35442ff8d8a8a9f27942a78d4b0bfe35d22a7c9e50c160bac2a785ff1c75182e4f28ddf1d0e17fe14684210c8917d62fa8c19189e0bac61c45f58bea202461245f585c20bdc61e40d5805e0f3406a86348bd700bc4be864522f618d43c484f50872179e6298c2905c231022f2c5dd0af2316c17b8c268bbb30a417b8c5c8ba7361c17b8eae8b77) (ReplayFast.packedGroup 6 0x3d540818eac834306dc0a788af038216047e28a0109a2114c367830f1409053e3cc8f890fae14b41c481a1019e03940a78a9a879f25f41cc91310d9d0e660db81ff153d0c3e2548eac85a7103c44e8ac4836300e40db846900162bdc58181b10ac6163c57781c1141e05640cc80cf01ca103c28141b1a0ba0314234803912fa002c0db81b116062a8c34f81ff857a38ca0d8c6cf0362219c8b0840103fd0ad67f580c883ab04ec57084a7159104ee25d84a91589040e2548ade81bb10cc08186e70a9101de2db8437056900e603b81d501ba11f433982d3027600e426240dd89a603741eb80d7079e00720eac1d5061d0e2e3119284867b163457c430f88b6134c386903f09890bf66668c9b05da33a2118cd151c060bb471a420980ae06cc2c4400f8b1e465c267843522be46642cf82350462003c1f241ed8fee2bc20dbc41906960c7c00581b314b606dc57681bb0b0506de0058419067a0c7c0db81b314b611441a587f70382282c5a489391542227410441b788a210641a582fd03da0c7c00581c114160c3c0db433d8016158418f42fd80160e3c1c9839515762a847f48a5a83db0c7c00581c114160c7c00581ed0366296c7bc800b08320c7c0d98a5b15f60e2c22887f706962aec5a48aa1083e24144478473087107b620c831f08a21fdc1a5800b038206cc5058a5b0a9605643cb837714ea2aec5a48aa103a60bf420f81ed0732241c374884b1272033c19e82a0827b14dc09e40fb81f604f2276cd23027913ae697813c86430c8409e4031806204f205fc0bf027913a629e813c87f30fe409e4309861204f203bc07702791316274813c89134ac409e425184a204f20b5c16b02790f761ee813c83ff07fc09e437986f204f201cc039027911fe477813c822b045409e43a5874a04f223ecb89027911a691c813c88cf1f2c09e417d82fa04f2166c2cd027909d613a813c83af075c09e427784ee04f2139c273027909be137813c84e309c409e426d84da04f20eac1d50279117e33d813c88b71a3409e427d84fa04f222cc69102791156343813c84bf097c09e40bb817604f2060c0c102790316062813c88a3002c57f443d92fa488411f4205873a081221cc1bb15d9107e3ad800b0b4a24e457144198016070c57941df8b0a35246a882e51a95026e04d912e818720c40ef400f801e030a190c00f064103ae00780ea817f003c05f43df801e0f7a024c00f0091028600780a087f3003c23f4361801e0d821b2c00f06c90fd6007918284d3003c13443ef801e1cba1f0c00f08f90d8e007836283d3003c0f4416b801e05aa127c00f049d06ee00781ba87bb003c3e341ff801e07fa1bcc00f06f10f5e007869883b7003c0ed43b7801e3ec219dc00f067503be00780ee80c7003c0314155801e05521d9c00f12750dfe007837e843b003c10e43a5801e3e5218ac00f06290e8600786ae870f003c92d4367801e4202191c00f10fd0c3e007920e852b003c14a42ff801e0fd217dc00f13cd0bbe007859c85b7003c1f742cd801e48d2161c00f0f790ad600790a0855f003c64342ab801e3f5a14fc00f1ed1098600788f084ab003c7e74241801e3eba11ac00f1dcd08ce00785c2803b003c00e4231801e134c2c784df225108265658af315f62bfc571857d17aa4262100c15702f507c611881f1046608d464541f1a01635e20bcc15702f1062e2a5837d02e205e47ea81571e550586293851720ad051634a813c80df24c409e40598682286202bc00b14a5011e130813c804b003c291851d00b2321c776801c800b011c002854300dd001602b8005070e09d4017823f004901be00780570bc2011c398806f0ca20a7c2e1406f800a0e1c13a806f069e25244be82e280df32ac02384df000a0e1c13a897d05c60d641ad806f126a117c6298c2905ea3032037c97d00ae1784002838704ea49ac037814502c2162c13a82e306b240c20b0c4db01ee34da0a2c2e3005e0512037c97d05c600bc03781458af603b629c8f791a4d01be171802f05fe1a140bb815702ba349a02bc047000a0e1c13a82ef01da18a42a184ff0bc6467c769897d05f1011e02b818b1fee003c0c580570b4201bc01787af000a0e1c13a827702c20d3c1ac804301da1d7c3c887e70bb217dc2888651233e170c22f874b05b6325c00785f70ca217642e185110d0a05dc023815b17fa05120b0c18b00ae01bc002838704ea00bc67c83cd0bc218d42dc800f005e33e43a783871f2205c40ab815b192e01d434281610765062e2bd800f00de015c1c38271005e0e9c1f1804301da1d7c3c88fab0bb217dc32891470b8624dc1d3905d0a264872076c005070e09d411f82f8818f07044fb406f8a2a015c002838704ea00bc8518f53216a0d3c17782e30c6a1d3c2dc8789212e0834112824080af00141c38275005e25f417c82e3008717844094005870e09d401780570086051c002854b02de08fc3a7825318fe19141a78fff238100160218057070e09d4138802f00de03b44be8005018e1202002c02f0e9e19142dd834f02561c640a58ec3006a0c64191825318fe00141ee800b14e103b6017875f0ed61d9411f874f1d861912037c04300ae0e1c13a80ed00dd058601783a1074a0c3c0a8c0d5238103b60178793214608fc3a7834f0c8901be1c3827500ae010c037802f028e25f43c9874f0c8a)) (q (ReplayFast.packedGroup 6 0x33c01785b9116a1d340aa40ab805e001437e845508be0ff40a2806104e209d405580351856414c64b811302fa0acc0b4857b010205bc8eb9283116a0bc461440ab88aa325c26a8f9d07fa1c0413a84d5000e0e4424c8d811b12103463a4017815606d413b827500ae018400283fd0876115422f802f019e075401a857b192e0fe408e8017030a04e40738635088216e438a843105b630ec1708c4a83ab018413b8424836b09d402b8d01019d064637d81910c720d84178419183b20bec18940ab800a0ff402b8275019e0644055914505e20f7430f83a50f621c72055c0cf04ea015c002828504e209dc0da86d5015636146508d4d1ab6360c04a8107058a215442888cb107a451412e85ab0b9106d6067827500ae100c13a8057045200140c8845507fa06d41d28215046a1d2c86a91d705e222120dac0050d6a1c2a0c8c45508be3eb412a84ee815706d40c880ab1c4906d666f82eb198d06460148107058a21544158ec107a606420d8cde7235e37c207ac2e91ada03d472c41ad8bee17f415841ab84762d320d3ce951afa0c046994005819e0e0c00241918baa3a920c0ce371ae20bac73c4061a0b6038c030415585e2191207ac3011a3d03a66ad8e2505ee382a055c2eb1bf9015e0aa80f50b12060407a800700ae03a424d845b063e12fc256819101560fdc5884191801611e4570418181ea002c02b89ac81eb070c0aa80570a1e03d40058057035a015c22d834a81eb03a424d818101ea1254516849683030554003805701d206040d383f703c626ea0c0c155000e015c22d81c313750556003805701d2126c0aa8181096e064427c849c8323060424f84b70016015c4d441818016015c4d68155000e002c25c84a3063e2b847888a5882ab002c02b8155030212cc564418180ae0e140aac4b7095e124202bc00700ae03a41388191026d04ee385863705de0bc43d581e081f707ec17d870a80af03a402b80fb0275015e13880e90322126c13b8057093e49640058153800e295202bc45b00ad051612a877a827744640db40fb81f6033c36a800481f703a424d814506f2060425a84bb02aa002c073841d158503a60a9813b01d21aec07d849b04ee06dc26084bb24b212440d581af800e12720d5ce110a1d069e0d384c1097a2c4a0d3c9b9097626fa0a9c13b01d2126c2c48435000e0ea409b413b81d21aec24d813b063e12e413b800b24b226b209dc0e90d7603ec25a81b681d303ec068815303021a6c3318373036e1ad41c881a70b12002c57c8af715c203a43cc8007094623d409b89ad1f12038c09d87d6834f115411a8271034e127c25284ab005e033c005800715b62b7456189a714a605d41d18fe903062b648ad86130f99069e2bb84b70016001c4d4905d14a906061fe81b682a7054c0aac4b5095215da0a9c5890016128457040d188b605140a740ab81a212b405541358016075207dc6b9019e03ec36386b902aa0ab409a814f800a033a09ac49b04ee051408e81a681f7116400240db84ee046a068c007163102ae00389bc80af001c02b4061969224da027c00b0909001e00581b3000e053c57a4007800e3d4c00581b300c2001c95d8af9072a002c0678a730682013c0ae87630aaa02ac193839d1cd902ae067800b14e60d042a5828505720fca030c1b3000e4aec0ae800b035e49844d6404f9ea60e0c1c84007800e06cc064400783660184067833102a60e34005837315f20e0c0fe8af703563e0c1cd800705ce2824481890512160b1c8e38af515d621747be8fb310f23f2c1e381eb01560c7c06d8a73009e0c9c10b81eb01b6152c017826b01f601d41578181245a413c09a83f905aa1bfc0684181819e0dcc0978139060a04d41fc871f01a21bfc3c640fb86fa05c40f7818081b718e471f40ab8a96002c1b983bf085a0b04193858914e602ac1e890c108f602a609c801c80c30c64005802f03664aec8e3814f15ea152c0548083036229cc07d831f01b6018457040fb925215bc1cb40db801606cc1c692bb238e053c57a8383015203ec0d88a730d362bdc1b986d50ffe0b0487c887711b613ac06d86670b1106c63af90f281f7002c0d9814f12922bd2030c0830a96133403040a9801606cc0c992bb238e053c57a875f0f5e400c4948351050230d401787af217a152c3af85a10bee176c13580fb0d062fac37d80a901e20686166827c81f717dc2a5802f13121a140c580fa829f06cc005800707062bda068c2b306a20ada067c02f019e0342081c271082a0e92067c02f0016053c55881030326033a0a7c02f0532002c01783831566053c1b981a10a5e070c20881c1089a26840dd8aaa829f00bc2458f79020706cc08140cf8206002c017814f07062a9c55981a10a5e07041c791e513fa241c0ac81c3109641ec5a489a1019e039416787971552299c0da86a705720a820d0c00b005e0e9c7ff8332829f3de4081c02f12cd00e60058039036e040c34d84dd20ba050209dc38f0569040e82e8039036e11a44be8103154a2be415e813b099210d47d48ad10976389a09dc1b7154a0af45b6410383621e6401c81b708d225f40c181030a4e05640b288670d9e04ec2c081ff13f62a6c54b853b09522c7a09dc97d0731040e0db897d079e16040a788af1f8a068484681991f1a033c07286cf05a6040c09d8ac71d5a044c1f0410389a2) (ReplayFast.packedGroup 6 0x1bf493e8145029201646db8e731bc23a241e481d10c9e071a0a4c275049a0cb40b281a2828b07642ac8cfb028a0bcc1d84145801606ec15d413d8b9a231c46488311052074478b8ec101d232b465980010be206e207dc771000a1b5401786170bda0e94398814681d3074478b8cbe818700bc002806d079a02ac304801704ea170410a86090a16469c06d80fe815701b4002801704ea00bc05580c301d2085407d83cd0a16036c07f8b4d191208ac64140ff87fa00d48ea85b91cc6023409e40fb819e03fc18e82eb1c7103a605580c3019e03ec07f80e905d63a02074c0fb0156030c036800508aa116c1fe827104ee393c6648dff1baa175401480951d82209c41e88ab1c9a1bf40ed8e5101d20bc47ce83dd1e4903fe17082f71c9d03ee05580c300da001422d827104ee033c32c80fb05c233247218dff1baa03a404a81d10dfa209c0d48e4c81f738347388cd31bba074404a817d104e39d441e86fd115639fa074ce491992390c0be8dfe80c30ff41ee806081b70ff402f805504a6002430387390e260e92004c013001213c43a7854b0291030e002845508be0ff400b8275019e1bec2fe83a50186036c0c8857081b7138c2fe80cf042a083410783b302ce1d2c38a87df0a1615c41b683ba818700142fe83a50df61c0422a845f07fa005c13b80c3042a08ac10691d511aa0ecc06d874b0e2a1f7c44280ff057209ea061c00508be0ff413a80cf0322191400283fd08be0644380806d08b609dc067865900af051402b8e4a815701b4002845b08be0ff413a8277019e03a405580c301f6064409d8659028b05141708ccd02fa391a0a2ce7302fa335a09dc645019d03ee06180050df601b422d83fd002e09c413a8277019e085c1158b6b0cb236dc24d8dad1b2232a46d98447051a03ec37840c3800a1bec24d806d08aa116c22f83fd04ea033c0618145027619646fd82e11c1104ee06780d102763e7470d82eb1bf5051600286fb08aa116c1fe827504ee033c4f2849b005e24740a28ca7088e07ec07d90e70fbd05162b880ce8187001437d806d08b6117c1fe827104ea033c0c88dd11b4238cc06880c30cb2209c0e88e1c8157033c0558dff05c23832055c0cf0156369c1708db0815703a4036800508aa116c36a8271019e085c0a2810902fa061414382c510aa2144415883d015506166ea82eb036105f6084844703a220b400588190169051610b827104ee32d4143818481d30014138827702fa05146608caf042e03a40c2c18519c505f600280cf0e0205f40c78da505c236ba0c7c0050df61c04036845b08be0ff41388275019e085c0c891451d5a37b432c80c31d2e209c899417d819e37f41708e0a828b00141fe86d5002e09c433181451c3e36746e786fd24660254715829b0be6193c4bb830d108a1f442cd4145800a09c40be821701d205140c2c00507fa005c13a824d08e905f6002845507fa1b5400b82711b82364c37e80951b8a371c146864f11561bc4186884507de1f4445e85ed0d51051636a8ea71be61bf404a8107107e3ad2074c287052637ac37e8dee81cf102c0a2406d81d2039c910806c828b172c0c74103850e11d2073c00507fa039c07483dd08b609d40678f8b05c60c0c1f481fd092604cc6928cff05c23462073c00501ce03a4398814481d301b400283fd04e209d406783e319f901b6073800508aa0ff413a80cf005e01b4074917b21ce1c4c93e8cfc81d3001403683dd0e0230d42bd406d8af6039c1e6800504ee00bc07484fb192e057422d83fd024204748598f8f00da01d41c38e6322f61d3c20387130a8a06542ad852a81d303a4073800507fa005c13a802f02e2474c8e085c10df624744798c49072103a613b881f192d039e13a8cf9019d0196067802f00ca30fa068cd631c6a0bac70140ab83963c5a032cc2705d6316a030c71322f5005e068801680af0b8473d4017800a00bc00b817d000a033c13a805707fa00bc00b80650156117c22a810305e206d437e80e705f200d4095806104e20d3c2368c9680cb039c032800507fa015c13a80cf0c121c0437d81ad07d606d417d8637030a03ec16884930606104c6bf82f51cdd039e00b800508be0ff402b8275019e00bc0738701190205f407481b5032208dc1168d70835b033c13a8057000a1c04017801702fa06d437d83fd035a1c6c38c81d58fbe0bc20dac5d31cf506b6002801704e20e941a781ac830b0f747ab417d88aa0ff440987171e1e05162a1813c81cf005c002845508be0ff401780ab1e1e039c081c6b90289039e13a8253000a0ff4017801701560bc413a80cf0b760a141388277009e0792055c45507fa0f743c9878d0a86204a00bc0ab04ea033c00b82e281bf09543ef81f921cd005e00280170dfa115422f83fd00c2051406f40ab800a005c38086fd08aa117c1fe8275019e02ac0a2846b0ae20bc41ee8c3481bf0bc41ee857b05e21c0461a40ab80c202ac64b40d9846a0dc2055c0170156001437e845508be0ff40a287010daa0184142827104ea09dc07e84d51f3a15ec0be8113030a036463682c506262154428882b107a07446f4887b19b903660be80df01b200bc22a845f028a0ff413a82a701ce409c081815d0e960f843a741858af609d413b853281cf039c108417d88aa117c0a283fd04e209d413b817d0566045c04091d701cf)))) (q (q (ReplayFast.packedGroup 6 0x4324178808d01560b640ae804d074902ae01784c71d85023617c80ce80db15ec00b8003005e021402c800904ea3de48ad84c705b9016604280090006001422a83fd002e09d4017806300b201b4005808d04163ffc10c85c1018d02367bc805880db001422a808500c600241fe831680b3001422a808500c6005c02bd1c1019e002c00383411496029415c83931c0d0026001800500ae0e9438c800908b6117c1fe801704e201647c582c907d20214036830d03220c0c0468e671c120a246ed408d8682033a042c34f00050166001800500ae0e9400486fb0e020ff400b827104ea09dc178805880db000c13a800500ae0e9413b8271002e1c0437d8059819e1c5c17c812b0b760d3c1ac82d911e601640368c0704263d1408d8fef192d01b60178cfb049600d4005800702863ffc5254059841a0a5a02bc009000a000c22a83fd002e09c413a80cf005e16e42fe86230c3e18843a682f1069e0be42dd8ec30aae33ec8ce80cb0ab1002600286fb08aa117c0744003800a115422f80570012095400186fb0bfa09043ef4003801209d41388017000a0ff4001805908aa117c03680cf005e07e406f81df0c8a1bc41468d691aea0b946c5406d801209d41388017000a0ff4001805700b203ec0368455005e076c03183cd01b63d4c4a1400984ea09c400b800507fa000c02b805901f601b40178009010a1bec30183a509c6023406d8005005e015c00480850c060e9437d83fd04ee09d436a800300b21bf400b845f0da611c4036845b011a196405582f1078611541098363186a051a055cd89194a361c6c08109081600ac2e580aa811b033c18b8644801309d400b800507fa000c02b805900da115422f80cf005e085400481ab020600d402a91d301fe05540468f0c820731cc11c8c708013085401791c5239e306c271805f07661d2c00480bc810b00bc00280cf04ea09c408181df00c2000c036845f07fa02146a94103800601b4002845f07fa09d4067802f020635a46ba82e51b1601846c6808586260bc40c8879309e20212081c059000600141fe801704ea09dc146830d194a016400286d51af503ee2d0859f18223bac611828d061a30a2055c44706d1016600182751ac6000c13b8275193a3054609805700da001422d83fd002e033c01780590df61bf43018d5b13ca036c32c82131ab2111c7a981fa80b3000c036800508b609d40678d5713ca19646ac8341079209d41388d471abe193c0e4800508aa117c1fe86d5005e06446ae85b501be17bc2e583132112099c38783a480af015c00180050daa09c413a827700b235746a18ca31a9e0a1c083887b107a21442e082c480b3001422f84550df603a400186d504e209d413b8059015503a612a8c48815735e46a28ca51aa6358c6c68107043e469202cc00507fa0e4202bc05900ae00141ee82f31405016602b8609000600141fe8275005e170412681d91af201640ae87dc80b3001419685570ece0e9202bc609000600141fe8275019e170402b824d03b235e4005827e80af182413a85c1000600141fe801704e2033c02b854b049a01646a58d791aae040c69f4057800a0f743c94029838629ca001c00301561734138827504ee033c4f2859703be08bc0148f17012a20b440c805701fa030e00580ae80af09d40558277000a000c06789e50b2e015c1fe8645020e077202bc6090f19000e09e80c3005e0014030806d08b6196405585cd038a11541fe827104ee000c0748827105e22b402b917b21ce1c3c07d87df05e2374470e8e330c9e0f2445d40fb805e00141fe85cd04ee116c32c80e9105e22b402b874f09e2139c22a86d50dfa03ec37685a71c3a1de470440fb881209941788e1d0816389a02bc609000a117c36a80170ee2185c2f685ef028a03ec61b859f0da5000e09e80c300da001422d8659015617341fe86d504e209dc017814900ae17b473186030ee2185c46388c9107a20a478b8ec11966000c66d4057827a00bc0028061015618240368017074a015c3988085041e08348139060810b01b4002802f01090516002802f074a1cc403083cd002e09d42d08145010b43340a34057800a00bc1d28715029204f4061806100da116c32c83cd01561734304845508be0ff400b827104ea09dc067874f09e206140be8145031e1bf402b82f104ca10a40428087211e429c0df418f83aa3a720c2c69b0fbe0bc46f48cdd012a3c5c79d88aa8293030c017800500c202ac2e681c508aa0ff413880cf0792074441788ad02921a6c2f784630ee245ec873870f0fbe1804178864f1bb20b846f04149818604f4017800500c201b422d865908aa0ff413b80cf02921dc4873874f09ce13c437681850812063a0a4c0c303a220bc456813d005e0014030806d08b6196405585cd08aa0ff436a8277019e185c2d385ed08120e9438a81490e9e13c40c2818f8dfa09941788056830b033c3ef82f11cae0b84744417d8b42167c17886d318b1052600286d50c2e17b41d285a70812116c22f83fd002e1cc407d85a10b3e1b4c1818c5881f700140178061079a182400b8275028a433407d414581b6083a09ec0c3005e0014030806d08b6196405585cd0c1209c413b813d028a30d407d4145805e00141fe917b0e1e09d40558609049a030c0ec874f08aa439c030806d08b619642e6801704e209dc067857100ae) (q (ReplayFast.packedGroup 6 0x466c077808100f6037c829814b04fa04a432f83bd192d03be2a5878f0a960a8c00440eda45625f2075c09d0a8a11ea06cc2af01b103a600381368083010413e40db96122b22051c1c1067a27ec5028e010a0901fe05180f880fb127c252820909d6036a02ecfeb073e1d8c2a5818302b2168c26f830700fa01fc02e80eb09ea113a053c0a706d503260678373064e03243478af881b7001c24c40a9869e01be64b8fff126d018e098814280b735947204049800609f2008c383000b01bc00180cf005e018c17880050c8a0d5c008809304f9004603182f1019e0014322834f06b20d5c02d806f000600bc0088ec30092325c005916500da378473680cf0c8a04ac001802f0b7623cc13e80a305123cdc01d80ef013a2994038927e80931c6426f812b04fa3cdc05d82cd0a8a0aac0ad83ff0a560dec2d9401180c60bc40028525019e19141ab806f0256000c01780110341001603182f100de033c01785db1e963c4c873874f123a3c3c3a684f509e2179c0028049208a325c8228003013e15ec0ae809d065a03b49378738813b04fc0544049819e179c273806f000601242d98215013e15c403686d5000635e47428e7307b607442219231088a20a475f809d1cf6214c07e8de10dfe04440b582c48093033c204863b021223cc0744005819e018c178802f0bb63c3c2f3806f0e9e13c427a84e7123a49a473190e71e263d2c00190ed1e8e102410a80e9000a097c04f825101b628a409c92a3003900160db80cf0bce01bc001802f0d9605a48228c97009215c400284d1082e141c35981271e6a09f20b4c5e71452021c95187d481d335e43768e7280c701bc01780cf0b421ebc7a98f7302ce018c11f86450bb63d2c3a79269123a43b43a682ff09ea13c41ef80e9214a16f41a9925307f60b6c0b48483084d018e037802f0f5e059c00181810bb6018a0c0c06f0f5e059c06780b90c89059e017812b069e488c3f0406f819e059c17c83830172033c0b382f917f601bc17841678bb6000c017816703023c3a0b3c003019e0b8c0b3818105e1059e001816703031f0c233417d8102453a0b3c0cf05c6176c001802f047e018e48e8063214a0d441a9816704f905de2e8844b0cde029e77f80b48063002c018409f813e029c13e40bf82523c5423d80be82d70a2c1468cf082cf15ec017874f08de325c0aac26b0599054600384b0829301740cc4145805617442258f008287070457540f7819e136c07b81808173002c00380b92442297c4008a5881df0d9c07740a38146026413e40dd81ba06da053c0a71de1050644088b8827b004c2728127250504962a584c282370ca464b4029801600a44cd410986820d141988b348207394c1768d388203376468682ed1bed00c601889b481bf40fc3c94031870a002c01881c1132500c61c2800b036612740188f79134500c6005803113520e140678383136605d44d88581020206cc24e815906e647941c783311212242c45b88791692464c1e3849116aa0aea018c00b070a033c1c189b302ea26c42c081b3093a0dcc3e88b87069a040c4d18f7f033a1a3c38f899b036e18e401880df076e16a2081c38503663de424e410180161fdc4d640d38016243a025c28b0da2040402580d3108503fe043893681f703ec6708cd30eea338a07dc42b0ee63f7a066c6830ae61adc26783cb068e0dd406640778b6201da078c7ef077d01b61a2806c800b1b8400240ed82ce081206fc45f0611036e92281e881af088c0cb40cd86ca0fd205ec141036d02ae11a8f5b046502161c586d280db002c1988abc80d344bc64b406180160d141a18a0c80b30f044f2404d800a15c2012c02f0012152c0ae804d0ec6155486e8f8f004a00d41959053073a01b2026c311067e05da012c35b069e0b5c38b876302ba01a42aa88490012152c01790dd1f1e03c48568055006a13d4185873f003a01640128207009900962b3803500aa0d6c38b80090006083c11986611866049401240598af2181c21f82328087349c5b491e8801315ec0048c9724c214a461a40258a9600bc1c182af186a120427a833a801300242bd87870f1200bc0128b6902ba43741238554804b1e247c88f6f0a3d00262bd80092182325a004c0250f1215ec23d80090c7218f43138633005e046403081d700b2466c39884f512fa0b0c11a82af0085018601287890c720e0c4be892900c100962bd808507060092042c0cf005e05c481f82e2804b00bc3138633046a15ec3c48003004a13d42ca8059192e0184062848880b3075c81f814b024e05ea012cc9708f6000c93080812176055c0b582cd004a010424484ec8087168432b90bc802f25f4494842080131e1c017857b0aca146428e8f91069205ea002c0050dc61bac75c40059d561b6c75640038012000c02c802f017a00141fe917d0086150c00b827500c315ec4868c968013000c02c802f00c202f400283fd22fa010c2a183cd0012005c13a815080c302f40178005010a0ff4001805922fa1c5c1d280430a8601841e6801704ea02aa05ec0bd0006016401780ec818f14e469340bd800a0ff400180590e2e00bc042917d06b60e94021854300c20d641e6845b002e09d45b484f50156168c2868165019a15e406b8278815715ec026c15d065e0134036c0bd238101660028455010a0ff403180590012000c00b827500da) (ReplayFast.packedGroup 6 0xcf45f8897901ca00f405181b715ee2b8454f8ab90122036a011c0130032060c004888922ca06641a8852902c624dc16680030a8600bc08b811d01be0452007c0190a86004c00484430b1e006c1c88003007600e419080c5001e45840db813500463fac244803d805e0ce4005837301920b7c19e81c101e227ea011c1b701fa002c07180bd0d9e363475c8ce71d5a02d408988171c66324441582c10045003e001818309be168c0cf858f09a6003c02284e88077002449b4019819e002400c803d0686002c01d8131005e051c1e28d0e807b002c50487f7142100ee0f68aea803300640178009028e00ec19c8d2a80773de400940198026002c004803b140e00647bc83730026002c0048a09067a24dc067850505ce283c82e89fb0d1e06dc31c815f21a6028c4bc40198026002c004893713ee006482e89fa8033033c1a080188077018c067402594da29bc53c836f14f5004e2bd8009802600ec0128013005e010c004403b80260024017803b16d2031a01dc383007605642d180090026152c0178763204e44e42ed84df0bf608d402e855480770024009802f06ee010a00bc2bf04f900261c1801700761d7c61a802f0026176c1d0835318921ebc2d080091e26000c02680cd08fe093c3558595091a15e401e809f088101360178009043600ec3af8c350026176c00b87af1ee61a14004864300060e841a883531892168413e80c1002600bc45881710316049c0b0843b04c2052a01dc00900b600ec1a88fff00ad00ee01d8009005e086c024403b87060024026805b0636005c02c80130a9600bc875826f018202ec06282cd00760abc272815708de0cdc2df859500be176c06a91c105463a4449c83d480bf0abc06c82db076224e4220405b802e2d240268059002600242a5802f00060e0c8e0805b067e01d42448155055e055c0968391019e179c09e80f280b70024017821b002e000c02c854b091205e416640598a961b02026c01700260ddc012403f80b6033a01dc0cf0bce303c1894017875e152c00b8b650026002401d820d11aa3fac012403b8706004c004804d02e20c4401f800b03fa00ea026c3af009a3e440ac8c96809b152c00b8b65001247540178013067e05b402686371f1601cc112837f0996069483d800300fd0136017803520a605b42a5801716ca00248ea8013067e022c028907b009a07d411281a4809b303c0d2403f8ebe429464b403b819600a200bc54b07e20e0c017801300120cfc01d801712fa325c5a48f79047a00a201dc0cf00e20b8a00bc03502da004c004802f0b421d7c61a85db1e2607d2009c017002604ec1c1854b007640744be403b809a005e3c6802f0d8a152c00b83e71d85005e1c1834f002e03b4009808c802f18dc1ab86c50026000c2a5802f04fa005c01f829d07da115c7d380c508c204e43168c96802f00bc36280171e0a0b24761401786ae004c001827d005e033c04980170886031417c8383069e48ac018802f06ae004c001827d012618dc36a83590012033c18981fd05a2124c03381330076237408d403b98c2318c6328c6b18ce073c1448e5c802f00bc1c183570026000c13e80930c6e152c7f9834f24561b1400480170422475c02f8172802f033c00b81a71ffe00ea00bc0cf062607f424983030266344c684821719fd004e1c180030012152c067802f070219cc00b834f245601644be831303fa3fcc03b803101224acc009878d207e258427f8493060604cc6898c6904423422009c6c50012152c01782111802004c839927280ef03f403b801680b3005c02c80fd00ef0d3c7ff8c9680b3005c1a7922b005e1b1413680090ce60e040018fff007633647498e8f00ee379200bc02f0012005c4b0878c803f3a6c3738e98802f007c0048381019e005c02c80fd070601c621e8c96802f007c1c1826d005e002433983810a9601c400b897d087a0a0c142875f189201e43c540718006033c08082fd00e201ec64c8077108234d40918e4680f7040c06740778056025464c844b016501c604a8003019e3aec74f8d3b10fa326200fc26d005e00241c0854b019e3fcc026878d0bbe2584839823502020bf400f90d5012a08cc325825b1086206406180cf00b30bf40838230809b0e0c2a58323072100ee003845d0149002601d911500763dec004403b80760df4026803b0eba00bc3b18ec3024a033c040808700f601c4864878d0c66092418a805901ed01c63af85210a3600bc3c3873b0f860a7c3e0814b0252195c03b870509b60372026c03b0eba00bc3b18ec30ebe148428d8125009a01ec03882af01de1e1c0048b49212e1d542f484f5015603aa077c0cf21921e34124854e809b0df401dc0ef0076433407c814f0a961e3c017807b00e2037c157827d06a240c4004403b8a961e3c01d814300e205b4157804d01320664004404d828600bc2a5878f02da03e461a82470aaa010c01d8071055e037c3198125046a43340a78f1321e6033c0be80090b4642940cc843d04d210bc0db848f0099050e61a8633005e04942a5878f028608cc39882012311050e01d8c350c6600bc09280f9046a152c3c785bf09ea0a540bd40f9a1e6152c3c78119219a0494017919b0f860a7c3e087bf136e03e48c483ab00760a54094817b010205f4202843709b2119207cc54b0f1e1efc3e08125005e0a7c3e190f30232))) (q (q (ReplayFast.packedGroup 6 0x13c8ae8245010a1c12012c0cf00470184709401d819e01b4709800b019e01b400e8003004a009c0118e84804f033c036800119150096067806d000a3782011c0130706064c00c80fd003e0084067806d19e6008c66b4021812a00840c38c988047004c00c80e501c6000c000837304e60314088927f002207c4012870d0649007e04b804a803b033c0368013000a1ebc1f181671a55006e002802f231201040a5401380260e0c00f800b0a6a033c00d834501d2006400084fd02ea02947a98a4f0eb215ec7b39065093605c409f807d17d2047c0a980e10039007e0058535019e006c1a2802f09621cac1c1854c8037002c03585348033006c0008019020e041464240198032000462f810b1985006e0188551035d006649b8009005e006c00f8c9700de168c0ac85511ef22d240c1835500460eac1c1874f24e215142c7801880470024000802f02e61514013401f803624dc0048001005e0e0c3a78545192e05640c1912f144605ca00dc01f003602a41398937019e03d48358a2300d1007e1aa806e803709cc49b80cf192e168c0ac8ec50aa23de40c1834f006201942179145021a0342003c1710003001c49b80070046007c067816f0002006c3224001800e325c00080290132026a014c001004600bc0b7801f0012004400380331d7e00ac0bf80bf003a01542e080288057008c0178009225e014404e802787061d3a003c0010046007c01980cf005e043c06280bb043a04a409588890c8a15ec104871f010611bc003849902a215fc09b4023819e007c17180231af234ac01680031d0a384c00f8d79000a37841a78e6d00860a2400882cb1d062104117906e8047033c00f82e30046358c1a784768047033c17a8d15003e0b8c1a783b51a65007e139800180020014067802f196e335c00a8037207e330c67182390006339400f8cb10486495407d878d21e1007e3268239050e17c402c82568037325c1a780a0800300040568015800a0122000c0ad005e00dc81f80030002079c92a86730b5e00fc04a800b002a03f400d801f0c9a014c011401f81fa02547188eb31d3602c40158eab015e044c40a8cf7107a0a944558dc9004e3ae200dc01501fa002c01f8095006e00bc00081e70b8a16bc3399255000640fc00d801f1c623acc74d86ef00563aac0578113102e33dc40582911b92009e42c82a907723a4a00fc09500061934011801f08960112011c0cf1c6a38740a2872d00750056005803f012a00dc017800103ce17143399255000640fc06780151c623acc75d8e9b008e00ac07380af1d56205c40a8881004610241ec878d0e5626c2011d247031a372467b822304b10056005803f012a00bc0008673006e49540568003019e193400a8e350a1238740158145007a02da00ac03f0c9a00bc81f80370006000433981e70b8a002c04a85af24aa041c022844b003e005476888cf107a09747c0828523aa36fa00ac02f000219cc01b92551d3e40fc74c8c57015a000c00f81e70b8a00fc005810701a602542d780cf0e4e1c8c02b8027002a008c01889c109c21cca02bc1c9102e205445f883d0be209746df828510b101163268003016a205c40d8881101e19bc022801e808f041c7184045819e193437385cf1d6d00fe01b802f000219cc92a8003207e00140678df31bea374401f8df71bd21b9c023800b0089011e00281071ba1011605a80a7007b205c3968140800302b4002803d00020f046e8403f800a000c6fa84430892112c6f6841b1bd10006056803d04860854001802f207e033c02b805b1c5a368471885f10c9a00fc2e380470cde233c46888d3008a20c446588190c2e186419a840903ee04640008d15031202da02dc6d50486015c6d0802f207e38b42f88215000638c400d81cd0dca33ac7138113090e03fc26c40599082202c19881f280af02b4029c3c10079011e326844308923c2420d84091d4e370c06b8e26808b234446583c11c5a41441138da0807f00bc81f80cf048620d470e8e991b7e171c7c0884111960d14113403d800a00bc7098de1000609f47428037207e3a0c373803d03ce19cc2d78e73118a0a1c14291d51b6d00f674285c70dce193410a82431b6e17c406b81bd0812110c7849230802b000c0028d39193634d400a8d0c806b000c0028e8519ae378473980158c9a041c0bb40058706033c1368357007a0b8c017803506a2010c3a7801509e20d740cd8f790a52001200ac57b06a200fc022802f006a010c3a78047013a3de400a8c96808b0d5c13680cf007a0b8a01fc02f06a2010c01a874f0a8a398c0228689000b00f4017803506a2010c3a784df1cc6097c1ab826d019e001401f85710bce425c06a81090f2a15641478db6808b00bc01a835100861d3c2a284df04be09b48518ed30a52247413180d51f92470201ec03506a2010c17880451ea63b4c2ed83510086097c13682630079006e00d8eb51d661b6c716403b805622e477e80ae806b0d44021826d007600d47a9804d87060bc2022c423047d010e915800e806b00d4008803b0706097c1a8835f007a0bc413187e2807b0e0c12f835103b20bc430285c08077033c1ab8644806b003c1a8922a804700d4004802f0112023c101805307fe1d7c007401b8bae38c436b86e71c6500660a4852a801f004c7bc80230026006400d80030722003c0058009126e) (ReplayFast.packedGroup 3 0x1e006812f000d006e00b8012801b004c0068017a442003a006c00d0016000c00c80fd00020014067801b00c23a146458de1002209cc00ac02119ad00460098019032600146f080031d0a0004645801f19e6038c00a80110222094c00b802680370034009801d0016000c00c8001000a3fa40dd81710036222401280150022044412980170782009e6d581d2804b0064009889d003a06ec001800d000205c400d888900160eb4072827300723c1c09084d70daa0f0401a400d802600bc00e83ad02ca000c00c8001019e00947f48f8d113a06ec70981710036003409588891c0615c407282e504e600e471a812109ae)) (q (ReplayFast.packedGroup 2 0xc05c800080070134000c001001a04bc0b8800f0086001c1398003003203f40008005019e002c0308e85191600546f0400f80260e7c0038273001a000c00c80fd00020014017800f14523a146458de119ae0624010400f80260e9c00740078026005c00880cf000e008a008c00b0036033c00380610021) (ReplayFast.packedGroup 0 0x1029a3852000c001001215ec00b80018706))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25735 : (runProg 6 (evenMask 217) (s25735,get4 s25735 0) p25735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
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
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h32 h78 h81 h88 h92 h93 h112 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u29 := (R u93 Z1466 93)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25735 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z3280 32),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z971,(R Z4912 u78 78),Z971,Z971⟩,⟨(R u107 Z1827 107),Z5972,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),(R Z7641 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z184,Z3635,Z184,Z184⟩,⟨Z1146,(R (R Z5090 u22 22) u78 78),Z1146,Z1146⟩,⟨Z2022,(R Z6823 u88 88),Z2022,Z2022⟩,⟨Z2770,(R Z7761 u92 92),Z2770,Z2770⟩⟩,⟨⟨Z359,Z3881,Z359,Z359⟩,⟨Z1327,(R Z5190 u78 78),Z1327,Z1327⟩,⟨(R u43 Z2212 43),Z7196,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2878⟩,⟨⟨(R u109 Z659 109),(R Z4676 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1552 93),(R Z5578 u112 112),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u45 Z2332 45),(R Z7473 u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3076⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z995,(R Z4964 u22 22),Z995,Z995⟩,⟨Z1880,Z6332,Z1880,Z1880⟩,⟨Z2660,(R Z7674 u88 88),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z231 65),Z3712,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1173,(R Z5111 u78 78),Z1173,Z1173⟩,⟨Z2052,Z6940,Z2052,Z2052⟩,⟨Z2797,Z7833,Z2797,Z2797⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4088,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1385,(R Z5305 u112 112),Z1385,Z1385⟩,⟨(R u107 Z2236 107),(R Z7248 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2949⟩,⟨⟨Z776,(R Z4755 u78 78),Z776,Z776⟩,⟨(R u93 Z1611 93),(R Z5645 u112 112),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7511 u88 88) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3521,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1014,(R Z5048 u112 112),Z1014,Z1014⟩,⟨Z1939,(R Z6532 u128 128),Z1939,Z1939⟩,⟨Z2676,(R Z7711 u128 128),Z2676,Z2676⟩⟩,⟨⟨Z285,Z3771,Z285,Z285⟩,⟨(R u32 Z1219 32),(R Z5137 u78 78),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2069,(R Z6977 u88 88),Z2069,Z2069⟩,Z2829⟩,⟨⟨Z501,(R (R Z4172 u78 78) u112 112),Z501,Z501⟩,⟨(R u32 Z1424 32),Z5413,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u107 Z2270 107),Z7405,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2987⟩,⟨⟨(R u32 (R u16 Z796 16) 32),Z4781,(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R u32 (R u16 Z1642 16) 32),(R Z5818 u112 112),(R u32 (R u16 Z1642 16) 32),(R u32 (R u16 Z1642 16) 32)⟩,⟨(R u113 Z2518 113),Z7552,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3570,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),(R Z5072 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1987,Z6749,Z1987,Z1987⟩,⟨Z2731,(R Z7737 u92 92),Z2731,Z2731⟩⟩,⟨⟨Z333,Z3854,Z333,Z333⟩,⟨Z1309,(R (R Z5173 u78 78) u112 112),Z1309,Z1309⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7029,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2849⟩,⟨⟨(R u107 Z554 107),Z4416,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1503 93),(R (R Z5501 u22 22) u112 112),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2316 109),(R Z7432 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u107 Z3033 107)⟩,⟨⟨Z927,Z4879,Z927,Z927⟩,⟨Z1771,(R Z5853 u112 112),Z1771,Z1771⟩,⟨(R u113 Z2553 113),(R (R Z7596 u92 92) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z982,(R (R Z4916 u78 78) u112 112),Z982,Z982⟩,⟨Z1837,Z6012,Z1837,Z1837⟩,⟨Z2628,(R (R Z7645 u88 88) u92 92),Z2628,Z2628⟩⟩,⟨⟨Z188,Z3653,Z188,Z188⟩,⟨Z1150,(R (R Z5096 u22 22) u78 78),Z1150,Z1150⟩,⟨Z2034,(R Z6843 u92 92),Z2034,Z2034⟩,⟨Z2774,(R (R Z7767 u92 92) u128 128),Z2774,Z2774⟩⟩,⟨⟨Z369,Z3885,Z369,Z369⟩,⟨Z1342,(R Z5218 u22 22),Z1342,Z1342⟩,⟨(R u43 Z2223 43),Z7208,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z2890 u88 88) u128 128)⟩,⟨⟨(R u16 Z682 16),(R Z4705 u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1572,Z5584,Z1572,Z1572⟩,⟨(R u45 Z2336 45),(R Z7482 u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3092⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,Z4979,Z999,Z999⟩,⟨Z1886,(R Z6348 u128 128),Z1886,Z1886⟩,⟨Z2664,(R Z7678 u88 88),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z239 65),Z3719,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1192,(R Z5120 u78 78),Z1192,Z1192⟩,⟨Z2057,(R Z6949 u92 92),Z2057,Z2057⟩,⟨Z2809,Z7837,Z2809,Z2809⟩⟩,⟨⟨(R u65 Z437 65),Z4116,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1408 u92 92),(R Z5335 u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2240 107),(R Z7255 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2960⟩,⟨⟨(R u16 Z781 16),(R Z4761 u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1615,(R Z5698 u112 112),Z1615,Z1615⟩,⟨(R u49 Z2491 49),(R Z7522 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨Z88,Z3539,Z88,Z88⟩,⟨Z1031,(R (R Z5058 u22 22) u78 78),Z1031,Z1031⟩,⟨Z1959,(R Z6540 u92 92),Z1959,Z1959⟩,⟨Z2680,Z7718,Z2680,Z2680⟩⟩,⟨⟨(R Z294 u78 78),Z3794,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1258,(R (R Z5160 u78 78) u112 112),Z1258,Z1258⟩,⟨Z2079,Z6987,Z2079,Z2079⟩,Z2834⟩,⟨⟨Z509,(R Z4188 u78 78),Z509,Z509⟩,⟨(R u32 Z1430 32),(R Z5429 u22 22),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u107 Z2277 107),Z7412,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z2991⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4814,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5829 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2524 49),(R Z7563 u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨Z166,Z3578,Z166,Z166⟩,⟨(R u93 Z1088 93),(R Z5076 u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1992,Z6757,Z1992,Z1992⟩,⟨Z2745,(R Z7745 u92 92),Z2745,Z2745⟩⟩,⟨⟨Z340,Z3861,Z340,Z340⟩,⟨Z1315,(R Z5177 u78 78),Z1315,Z1315⟩,⟨Z2176,(R Z7036 u128 128),Z2176,Z2176⟩,Z2855⟩,⟨⟨Z559,Z4508,Z559,Z559⟩,⟨(R u93 Z1514 93),(R Z5505 u22 22),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2320 109),Z7441,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z934 u81 81),(R Z4894 u112 112),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1778,Z5859,Z1778,Z1778⟩,⟨(R u113 Z2557 113),(R Z7617 u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z986 u81 81),(R Z4920 u78 78),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1859,Z6300,Z1859,Z1859⟩,⟨Z2646,(R (R Z7650 u88 88) u92 92),Z2646,Z2646⟩⟩,⟨⟨Z193,Z3680,Z193,Z193⟩,⟨Z1154,(R (R Z5100 u22 22) u78 78),Z1154,Z1154⟩,⟨Z2043,(R Z6882 u128 128),Z2043,Z2043⟩,⟨Z2778,(R Z7807 u128 128),Z2778,Z2778⟩⟩,⟨⟨Z383,(R Z3980 u78 78),Z383,Z383⟩,⟨Z1353,(R Z5280 u112 112),Z1353,Z1353⟩,⟨(R u107 Z2227 107),(R Z7229 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u49 Z2902 49)⟩,⟨⟨Z696,Z4732,Z696,Z696⟩,⟨(R u32 Z1580 32),Z5595,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u109 Z2361 109),(R Z7491 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3102 u92 92)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1003,Z4999,Z1003,Z1003⟩,⟨Z1890,(R (R Z6456 u88 88) u92 92),Z1890,Z1890⟩,⟨Z2668,(R (R Z7684 u88 88) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z269,Z3759,Z269,Z269⟩,⟨(R Z1196 u88 88),(R Z5124 u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2061,(R Z6958 u128 128),Z2061,Z2061⟩,⟨Z2818,Z7843,Z2818,Z2818⟩⟩,⟨⟨Z475,(R Z4136 u78 78),Z475,Z475⟩,⟨(R u32 Z1414 32),Z5349,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u43 Z2244 43),(R Z7264 u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2975⟩,⟨⟨(R u16 Z786 16),(R Z4765 u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R Z1623 u96 96),(R Z5791 u112 112),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u113 Z2507 113),(R Z7526 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3545,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5064 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1972,(R (R Z6566 u92 92) u128 128),Z1972,Z1972⟩,⟨(R u113 Z2708 113),(R Z7726 u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z320,Z3813,Z320,Z320⟩,⟨Z1284,(R Z5164 u78 78),Z1284,Z1284⟩,⟨Z2088,(R Z6995 u92 92),Z2088,Z2088⟩,Z2838⟩,⟨⟨(R u43 Z522 43),(R Z4296 u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u93 Z1494 93),(R (R Z5476 u22 22) u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2300 45),Z7421,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2996⟩,⟨⟨(R Z906 u22 22),Z4825,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5838 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z7577 u88 88) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3211⟩⟩,⟨⟨⟨Z175,Z3614,Z175,Z175⟩,⟨Z1130,(R Z5082 u78 78),Z1130,Z1130⟩,⟨Z1996,(R Z6783 u92 92),Z1996,Z1996⟩,⟨(R Z2758 u22 22),(R Z7749 u92 92),(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨Z344,Z3866,Z344,Z344⟩,⟨Z1319,(R Z5182 u78 78),Z1319,Z1319⟩,⟨Z2197,(R Z7134 u92 92),Z2197,Z2197⟩,Z2860⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4604 u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1518 93),(R Z5516 u112 112),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2324 109),(R Z7447 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3052⟩,⟨⟨Z957,Z4899,Z957,Z957⟩,⟨Z1784,(R Z5865 u112 112),Z1784,Z1784⟩,⟨(R u49 Z2579 49),Z7625,(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R u32 Z3271 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3378,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z991,Z4940,Z991,Z991⟩,⟨Z1873,(R Z6310 u92 92),Z1873,Z1873⟩,⟨Z2651,(R (R Z7666 u88 88) u128 128),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z221 65),Z3690,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1160,(R Z5106 u78 78),Z1160,Z1160⟩,⟨Z2048,(R Z6905 u88 88),Z2048,Z2048⟩,⟨Z2783,(R Z7826 u128 128),Z2783,Z2783⟩⟩,⟨⟨(R Z401 u80 80),(R Z4032 u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1360,(R Z5293 u112 112),Z1360,Z1360⟩,⟨(R u107 Z2232 107),Z7241,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z772 u80 80),(R Z4751 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1590,(R Z5633 u112 112),Z1590,Z1590⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7503 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1007,(R Z5037 u112 112),Z1007,Z1007⟩,⟨(R u109 Z1925 109),(R Z6494 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2672,(R Z7692 u92 92),Z2672,Z2672⟩⟩,⟨⟨(R Z273 u22 22),Z3763,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u32 Z1206 32),(R (R Z5133 u78 78) u112 112),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2065,(R (R Z6972 u88 88) u92 92),Z2065,Z2065⟩,⟨Z2822,(R Z7850 u128 128),Z2822,Z2822⟩⟩,⟨⟨Z489,(R Z4164 u78 78),Z489,Z489⟩,⟨(R u32 Z1419 32),(R Z5408 u112 112),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u43 Z2248 43),(R Z7289 u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2983⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z4775,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨(R u32 (R u16 Z1633 16) 32),(R Z5808 u112 112),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R u113 Z2512 113),Z7536,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3181⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3557,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1065 u22 22),(R (R Z5068 u78 78) u112 112),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1981,(R Z6708 u128 128),Z1981,Z1981⟩,⟨(R u113 Z2719 113),(R Z7732 u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z329,Z3828,Z329,Z329⟩,⟨(R u93 Z1293 93),(R Z5169 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2100 u112 112),(R Z7015 u128 128),(R Z2100 u112 112),(R Z2100 u112 112)⟩,Z2843⟩,⟨⟨(R u107 Z545 107),Z4388,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1498 93),(R Z5492 u22 22),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2311 45),(R Z7427 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u43 Z3009 43)⟩,⟨⟨Z922,(R Z4871 u112 112),Z922,Z922⟩,⟨Z1755,(R Z5844 u112 112),Z1755,Z1755⟩,⟨(R u113 Z2549 113),(R Z7587 u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3236⟩⟩,⟨⟨⟨Z180,Z3619,Z180,Z180⟩,⟨(R Z1142 u88 88),(R Z5086 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2017,(R Z6796 u92 92),Z2017,Z2017⟩,⟨Z2763,(R Z7757 u92 92),Z2763,Z2763⟩⟩,⟨⟨Z349,Z3875,Z349,Z349⟩,⟨Z1323,(R (R Z5186 u78 78) u112 112),Z1323,Z1323⟩,⟨Z2202,Z7191,Z2202,Z2202⟩,Z2866⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4636,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u32 Z1535 32),(R Z5572 u112 112),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u109 Z2328 109),(R (R Z7452 u92 92) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3070⟩,⟨⟨Z967,(R (R Z4906 u22 22) u78 78),Z967,Z967⟩,⟨Z1807,Z5869,Z1807,Z1807⟩,⟨(R u113 Z2603 113),(R (R Z7633 u88 88) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u32 Z3282 32),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z972,(R Z4913 u78 78),Z972,Z972⟩,⟨(R u107 Z1828 107),Z5976,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),(R (R Z7642 u88 88) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z185,Z3639,Z185,Z185⟩,⟨(R Z1147 u88 88),(R (R Z5093 u22 22) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2025,(R Z6824 u88 88),Z2025,Z2025⟩,⟨Z2771,(R (R Z7762 u92 92) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z363,Z3882,Z363,Z363⟩,⟨Z1330,(R Z5192 u78 78),Z1330,Z1330⟩,⟨(R u43 Z2213 43),Z7200,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2887 u128 128)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4696 u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1554 93),(R Z5579 u112 112),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 Z2333 45),Z7474,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3077⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z996,(R Z4965 u22 22),Z996,Z996⟩,⟨Z1882,Z6340,Z1882,Z1882⟩,⟨Z2661,(R Z7675 u88 88),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z232 65),Z3713,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1187,(R Z5113 u78 78),Z1187,Z1187⟩,⟨Z2053,Z6941,Z2053,Z2053⟩,⟨Z2802,Z7834,Z2802,Z2802⟩⟩,⟨⟨(R u1 Z414 1),Z4092,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,(R Z5306 u112 112),Z1401,Z1401⟩,⟨(R u107 Z2237 107),(R Z7249 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2953⟩,⟨⟨(R u16 Z778 16),(R Z4756 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1612 93),(R Z5646 u112 112),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7512 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3524,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1018,(R Z5049 u112 112),Z1018,Z1018⟩,⟨Z1943,(R Z6534 u92 92),Z1943,Z1943⟩,⟨Z2677,Z7713,Z2677,Z2677⟩⟩,⟨⟨Z286,Z3773,Z286,Z286⟩,⟨(R u32 Z1221 32),(R Z5157 u78 78),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2072,(R (R Z6981 u88 88) u128 128),Z2072,Z2072⟩,Z2830⟩,⟨⟨(R Z506 u78 78),(R Z4176 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u32 Z1425 32),Z5415,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u107 Z2271 107),Z7406,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2988⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(R Z4794 u112 112),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R u32 (R u16 Z1644 16) 32),Z5819,(R u32 (R u16 Z1644 16) 32),(R u32 (R u16 Z1644 16) 32)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7556 u128 128),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3203⟩⟩,⟨⟨⟨Z139,Z3572,Z139,Z139⟩,⟨(R u93 Z1077 93),(R (R Z5073 u22 22) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1988,Z6751,Z1988,Z1988⟩,⟨Z2734,(R Z7739 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z334,Z3858,Z334,Z334⟩,⟨Z1310,(R Z5174 u78 78),Z1310,Z1310⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7030 u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2850⟩,⟨⟨(R u107 Z556 107),(R Z4452 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1506 93),(R (R Z5502 u22 22) u112 112),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2317 109),(R (R Z7433 u88 88) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z930 u81 81),(R Z4884 u112 112),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1772,(R Z5854 u112 112),Z1772,Z1772⟩,⟨(R u113 Z2554 113),(R Z7604 u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3322,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z983 u81 81),(R Z4917 u78 78),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1849,Z6112,Z1849,Z1849⟩,⟨Z2637,(R (R Z7646 u88 88) u92 92),Z2637,Z2637⟩⟩,⟨⟨Z190,Z3654,Z190,Z190⟩,⟨Z1151,(R (R (R Z5097 u22 22) u78 78) u112 112),Z1151,Z1151⟩,⟨Z2035,(R (R Z6847 u92 92) u128 128),Z2035,Z2035⟩,⟨Z2775,(R (R Z7768 u92 92) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u16 Z370 16),Z3886,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1343,(R Z5230 u112 112),Z1343,Z1343⟩,⟨(R u43 Z2224 43),Z7211,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨(R u16 Z683 16),(R Z4708 u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u32 Z1577 32),Z5585,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u45 Z2337 45),Z7486,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1000,(R Z4986 u112 112),Z1000,Z1000⟩,⟨Z1887,(R Z6356 u88 88),Z1887,Z1887⟩,⟨Z2665,(R Z7679 u88 88),Z2665,Z2665⟩⟩,⟨⟨Z244,Z3722,Z244,Z244⟩,⟨Z1193,(R Z5121 u78 78),Z1193,Z1193⟩,⟨Z2058,Z6950,Z2058,Z2058⟩,⟨Z2815,(R Z7839 u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z440 65),(R Z4124 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1409 u92 92),Z5337,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2241 107),(R (R Z7256 u92 92) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2962⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(R Z4762 u78 78),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1616,(R Z5699 u112 112),Z1616,Z1616⟩,⟨(R u49 Z2495 49),(R Z7523 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5059 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1962,(R Z6548 u92 92),Z1962,Z1962⟩,⟨Z2681,(R Z7722 u128 128),Z2681,Z2681⟩⟩,⟨⟨(R Z295 u78 78),Z3795,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1276 u29 29),(R Z5161 u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2081,Z6990,Z2081,Z2081⟩,Z2835⟩,⟨⟨(R Z510 u78 78),(R Z4233 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u32 Z1431 32),(R (R Z5438 u22 22) u112 112),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u107 Z2278 107),(R Z7413 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z2993⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4821 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5830 u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2525 49),(R Z7565 u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨Z167,Z3579,Z167,Z167⟩,⟨(R Z1091 u81 81),(R Z5079 u78 78),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1993,Z6760,Z1993,Z1993⟩,⟨Z2748,(R Z7746 u92 92),Z2748,Z2748⟩⟩,⟨⟨Z341,Z3862,Z341,Z341⟩,⟨Z1316,(R (R Z5178 u78 78) u112 112),Z1316,Z1316⟩,⟨Z2177,(R (R Z7117 u88 88) u128 128),Z2177,Z2177⟩,Z2856⟩,⟨⟨Z565,Z4592,Z565,Z565⟩,⟨(R u93 Z1515 93),(R Z5506 u22 22),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2321 109),Z7442,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u107 Z3044 107)⟩,⟨⟨Z936,(R Z4895 u112 112),Z936,Z936⟩,⟨Z1780,Z5862,Z1780,Z1780⟩,⟨(R u113 Z2558 113),Z7618,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z988 u81 81),Z4921,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1863,(R Z6302 u88 88),Z1863,Z1863⟩,⟨Z2647,(R (R (R Z7651 u88 88) u92 92) u128 128),Z2647,Z2647⟩⟩,⟨⟨Z194,Z3684,Z194,Z194⟩,⟨Z1155,(R (R Z5101 u22 22) u78 78),Z1155,Z1155⟩,⟨Z2044,(R Z6891 u92 92),Z2044,Z2044⟩,⟨Z2779,(R Z7814 u128 128),Z2779,Z2779⟩⟩,⟨⟨Z386,Z3984,Z386,Z386⟩,⟨(R Z1354 u92 92),Z5281,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2228 107),(R Z7231 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u113 Z2921 113)⟩,⟨⟨Z724,(R Z4733 u78 78),Z724,Z724⟩,⟨(R u32 Z1581 32),(R Z5620 u112 112),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u109 Z2363 109),Z7496,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1004,(R Z5024 u112 112),Z1004,Z1004⟩,⟨(R u45 Z1892 45),(R Z6460 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2669,(R (R Z7686 u88 88) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R Z270 u22 22),Z3760,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1197 u88 88),(R Z5125 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2062,Z6964,Z2062,Z2062⟩,⟨Z2819,(R Z7845 u128 128),Z2819,Z2819⟩⟩,⟨⟨Z478,(R Z4144 u78 78),Z478,Z478⟩,⟨Z1415,(R Z5358 u112 112),Z1415,Z1415⟩,⟨(R u43 Z2245 43),(R Z7271 u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2976⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(R Z4766 u78 78),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨(R u32 (R u16 Z1628 16) 32),Z5792,(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u113 Z2508 113),(R Z7528 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3546,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5065 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1973,(R (R Z6568 u92 92) u128 128),Z1973,Z1973⟩,⟨(R u113 Z2712 113),(R Z7729 u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z321,Z3816,Z321,Z321⟩,⟨(R u93 Z1286 93),(R Z5165 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2091,(R Z6996 u92 92),Z2091,Z2091⟩,Z2839⟩,⟨⟨(R u43 Z531 43),(R (R Z4352 u22 22) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u93 Z1495 93),(R Z5479 u22 22),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2307 45),(R Z7422 u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z2997⟩,⟨⟨(R Z908 u22 22),(R Z4833 u112 112),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1731,Z5839,Z1731,Z1731⟩,⟨(R u49 Z2529 49),(R Z7578 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3232⟩⟩,⟨⟨⟨Z176,Z3615,Z176,Z176⟩,⟨Z1138,(R (R Z5083 u78 78) u112 112),Z1138,Z1138⟩,⟨Z2003,Z6788,Z2003,Z2003⟩,⟨(R Z2759 u22 22),(R (R Z7753 u92 92) u128 128),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z345,Z3868,Z345,Z345⟩,⟨Z1320,(R (R Z5183 u78 78) u112 112),Z1320,Z1320⟩,⟨Z2199,(R (R Z7136 u92 92) u128 128),Z2199,Z2199⟩,Z2862⟩,⟨⟨(R Z613 u80 80),Z4616,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1519,(R Z5527 u112 112),Z1519,Z1519⟩,⟨(R u109 Z2325 109),(R Z7448 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3063⟩,⟨⟨Z958,Z4901,Z958,Z958⟩,⟨(R u43 Z1789 43),(R Z5866 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2588 49),(R Z7626 u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3380,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z992,(R Z4947 u112 112),Z992,Z992⟩,⟨Z1876,(R Z6312 u92 92),Z1876,Z1876⟩,⟨Z2653,(R Z7671 u88 88),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z225 65),Z3707,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1161,(R Z5108 u78 78),Z1161,Z1161⟩,⟨Z2049,(R Z6916 u128 128),Z2049,Z2049⟩,⟨Z2787,(R Z7829 u128 128),Z2787,Z2787⟩⟩,⟨⟨(R Z402 u88 88),(R Z4052 u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1381,(R Z5298 u112 112),Z1381,Z1381⟩,⟨(R u107 Z2233 107),Z7242,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z773 u80 80),(R Z4752 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1591,(R Z5638 u112 112),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7506 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u45 Z3111 45)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3512,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1008,(R Z5042 u112 112),Z1008,Z1008⟩,⟨(R u109 Z1930 109),Z6512,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2673,(R Z7694 u92 92),Z2673,Z2673⟩⟩,⟨⟨Z276,Z3765,Z276,Z276⟩,⟨(R u32 Z1209 32),(R Z5134 u78 78),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2066,(R Z6973 u88 88),Z2066,Z2066⟩,⟨Z2823,(R Z7851 u128 128),Z2823,Z2823⟩⟩,⟨⟨Z495,(R Z4168 u78 78),Z495,Z495⟩,⟨(R u32 Z1420 32),(R Z5409 u112 112),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u43 Z2249 43),(R Z7292 u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z2984⟩,⟨⟨(R u16 Z792 16),Z4776,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u32 (R u16 Z1637 16) 32),(R Z5809 u112 112),(R u32 (R u16 Z1637 16) 32),(R u32 (R u16 Z1637 16) 32)⟩,⟨(R u113 Z2513 113),(R Z7538 u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3182⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3559,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1067 u22 22) u29 29),(R Z5069 u78 78),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1983,(R Z6710 u128 128),Z1983,Z1983⟩,⟨(R u113 Z2720 113),(R Z7733 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z330,Z3829,Z330,Z330⟩,⟨(R u93 Z1299 93),(R Z5170 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2101 u112 112),Z7019,(R Z2101 u112 112),(R Z2101 u112 112)⟩,Z2844⟩,⟨⟨(R u107 Z547 107),Z4392,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1499 93),(R (R Z5494 u22 22) u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2313 109),(R Z7428 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u43 Z3018 43)⟩,⟨⟨Z923,Z4872,Z923,Z923⟩,⟨Z1756,(R Z5845 u112 112),Z1756,Z1756⟩,⟨(R u113 Z2550 113),(R Z7590 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3237⟩⟩,⟨⟨⟨Z181,Z3620,Z181,Z181⟩,⟨(R Z1143 u88 88),(R Z5087 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2018,Z6801,Z2018,Z2018⟩,⟨Z2764,(R (R Z7758 u92 92) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z352,Z3876,Z352,Z352⟩,⟨Z1324,(R Z5187 u78 78),Z1324,Z1324⟩,⟨Z2203,(R Z7192 u92 92),Z2203,Z2203⟩,Z2867⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4644,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1538,Z5573,Z1538,Z1538⟩,⟨Z2329,Z7459,Z2329,Z2329⟩,Z3073⟩,⟨⟨Z968,(R Z4907 u78 78),Z968,Z968⟩,⟨(R u107 Z1815 107),Z5870,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),(R Z7636 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u32 Z3283 32),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z979,(R Z4914 u78 78),Z979,Z979⟩,⟨(R u107 Z1830 107),(R Z5984 u88 88),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2616 113),(R (R Z7643 u88 88) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z186,Z3641,Z186,Z186⟩,⟨Z1148,(R (R Z5094 u22 22) u78 78),Z1148,Z1148⟩,⟨Z2026,(R (R Z6828 u88 88) u128 128),Z2026,Z2026⟩,⟨Z2772,(R (R Z7765 u92 92) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u16 Z364 16),Z3883,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1333,(R Z5203 u112 112),Z1333,Z1333⟩,⟨(R u43 Z2214 43),(R Z7201 u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4700 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1563,(R Z5580 u112 112),Z1563,Z1563⟩,⟨(R u45 Z2334 45),Z7477,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3078⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z997,Z4967,Z997,Z997⟩,⟨Z1884,Z6342,Z1884,Z1884⟩,⟨Z2662,(R Z7676 u88 88),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z233 65),Z3715,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1190,(R Z5114 u78 78),Z1190,Z1190⟩,⟨Z2054,(R Z6945 u128 128),Z2054,Z2054⟩,⟨Z2805,Z7835,Z2805,Z2805⟩⟩,⟨⟨(R u1 Z420 1),(R Z4104 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1403,Z5308,Z1403,Z1403⟩,⟨(R u107 Z2238 107),(R Z7250 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2958⟩,⟨⟨(R u16 Z779 16),(R Z4759 u78 78),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1613 93),(R Z5688 u112 112),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨Z2456,Z7516,Z2456,Z2456⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3525,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1019,(R Z5050 u112 112),Z1019,Z1019⟩,⟨Z1955,(R Z6536 u92 92),Z1955,Z1955⟩,⟨Z2678,Z7716,Z2678,Z2678⟩⟩,⟨⟨Z289,Z3774,Z289,Z289⟩,⟨(R Z1224 u22 22),(R Z5158 u78 78),(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨Z2076,(R Z6982 u92 92),Z2076,Z2076⟩,Z2831⟩,⟨⟨(R Z507 u78 78),(R Z4180 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u32 Z1426 32),Z5417,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u107 Z2272 107),(R Z7410 u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z2989⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4796,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 (R u16 Z1645 16) 32),(R Z5823 u112 112),(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨Z2522,Z7558,Z2522,Z2522⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨Z141,Z3575,Z141,Z141⟩,⟨(R u93 Z1082 93),(R Z5074 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1990,(R Z6752 u88 88),Z1990,Z1990⟩,⟨Z2736,(R (R Z7740 u92 92) u128 128),Z2736,Z2736⟩⟩,⟨⟨Z335,Z3859,Z335,Z335⟩,⟨Z1311,(R Z5175 u78 78),Z1311,Z1311⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7033 u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2852⟩,⟨⟨(R u107 Z557 107),Z4484,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1507 93),(R Z5503 u22 22),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2318 109),(R Z7434 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z931 u81 81),Z4885,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1774,(R Z5855 u112 112),Z1774,Z1774⟩,⟨(R u113 Z2555 113),(R Z7611 u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3324,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z984 u81 81),(R Z4918 u78 78),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1853,(R Z6232 u128 128),Z1853,Z1853⟩,⟨Z2639,(R (R Z7647 u88 88) u92 92),Z2639,Z2639⟩⟩,⟨⟨Z191,Z3671,Z191,Z191⟩,⟨Z1152,(R (R Z5098 u22 22) u78 78),Z1152,Z1152⟩,⟨Z2038,(R Z6862 u128 128),Z2038,Z2038⟩,⟨Z2776,(R Z7795 u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u16 Z373 16),Z3976,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1350,(R Z5242 u112 112),Z1350,Z1350⟩,⟨(R u43 Z2225 43),(R Z7226 u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z2892 u88 88) u128 128)⟩,⟨⟨(R u16 Z685 16),Z4724,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u32 Z1578 32),Z5586,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u45 Z2339 45),(R Z7487 u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1001,Z4988,Z1001,Z1001⟩,⟨Z1888,(R Z6364 u92 92),Z1888,Z1888⟩,⟨Z2666,(R (R Z7681 u88 88) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z247,Z3756,Z247,Z247⟩,⟨Z1194,(R (R Z5122 u78 78) u112 112),Z1194,Z1194⟩,⟨Z2059,Z6952,Z2059,Z2059⟩,⟨Z2816,(R Z7841 u128 128),Z2816,Z2816⟩⟩,⟨⟨Z455,(R Z4128 u78 78),Z455,Z455⟩,⟨(R Z1410 u92 92),Z5338,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2242,Z7257,Z2242,Z2242⟩,Z2965⟩,⟨⟨(R u16 Z784 16),(R (R Z4763 u78 78) u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1617,(R Z5700 u112 112),Z1617,Z1617⟩,⟨(R u49 Z2505 49),(R Z7524 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3542,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5060 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1964,(R Z6552 u92 92),Z1964,Z1964⟩,⟨(R u49 Z2688 49),Z7724,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3800,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1279 u29 29),(R Z5162 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2082,(R Z6991 u128 128),Z2082,Z2082⟩,Z2836⟩,⟨⟨(R Z511 u78 78),(R Z4235 u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u32 Z1432 32),(R Z5441 u22 22),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u45 Z2298 45),Z7417,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2994⟩,⟨⟨Z883,Z4823,Z883,Z883⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5831 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),(R Z7566 u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3209⟩⟩,⟨⟨⟨Z172,Z3601,Z172,Z172⟩,⟨Z1126,(R Z5080 u78 78),Z1126,Z1126⟩,⟨Z1994,Z6779,Z1994,Z1994⟩,⟨(R Z2756 u22 22),(R (R Z7747 u92 92) u128 128),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z342,Z3863,Z342,Z342⟩,⟨Z1317,(R Z5179 u78 78),Z1317,Z1317⟩,⟨Z2178,(R Z7130 u92 92),Z2178,Z2178⟩,Z2858⟩,⟨⟨Z593,Z4596,Z593,Z593⟩,⟨(R u93 Z1516 93),(R Z5507 u22 22),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2322 109),(R Z7443 u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u107 Z3045 107)⟩,⟨⟨Z941,(R Z4896 u112 112),Z941,Z941⟩,⟨Z1781,(R Z5863 u112 112),Z1781,Z1781⟩,⟨Z2575,(R Z7622 u128 128),Z2575,Z2575⟩,Z3267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3372,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,(R Z4932 u112 112),Z989,Z989⟩,⟨Z1866,(R Z6304 u88 88),Z1866,Z1866⟩,⟨Z2648,(R Z7652 u88 88),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z200 1),Z3686,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1158,(R Z5102 u78 78),Z1158,Z1158⟩,⟨Z2046,Z6902,Z2046,Z2046⟩,⟨Z2780,(R Z7817 u128 128),Z2780,Z2780⟩⟩,⟨⟨Z392,(R Z4029 u112 112),Z392,Z392⟩,⟨(R Z1355 u92 92),(R Z5287 u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2229 107),(R (R Z7237 u88 88) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u113 Z2924 113)⟩,⟨⟨Z750,Z4734,Z750,Z750⟩,⟨(R u32 Z1582 32),Z5622,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7500 u128 128),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1005,Z5026,Z1005,Z1005⟩,⟨(R u109 Z1918 109),(R Z6476 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2670,(R (R Z7687 u88 88) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R Z271 u22 22),Z3761,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1198 u88 88),(R Z5126 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2063,Z6966,Z2063,Z2063⟩,⟨Z2820,(R Z7847 u128 128),Z2820,Z2820⟩⟩,⟨⟨Z480,(R Z4156 u78 78),Z480,Z480⟩,⟨Z1417,Z5360,Z1417,Z1417⟩,⟨(R u43 Z2246 43),(R Z7277 u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2978⟩,⟨⟨(R u32 (R u16 Z789 16) 32),(R Z4767 u78 78),(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨(R u32 Z1630 32),(R Z5802 u112 112),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u113 Z2509 113),(R Z7529 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3547,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1063 u22 22) u29 29),(R Z5066 u78 78),(R (R Z1063 u22 22) u29 29),(R (R Z1063 u22 22) u29 29)⟩,⟨Z1975,(R Z6626 u128 128),Z1975,Z1975⟩,⟨(R u113 Z2713 113),Z7730,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z323,Z3817,Z323,Z323⟩,⟨(R u93 Z1287 93),(R Z5166 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2094,(R Z6999 u92 92),Z2094,Z2094⟩,Z2840⟩,⟨⟨(R u43 Z532 43),(R Z4364 u22 22),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u93 Z1496 93),(R (R Z5483 u22 22) u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2309 45),(R Z7423 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z2998⟩,⟨⟨Z920,(R Z4844 u112 112),Z920,Z920⟩,⟨Z1742,Z5842,Z1742,Z1742⟩,⟨(R u49 Z2531 49),Z7583,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3234⟩⟩,⟨⟨⟨Z178,Z3616,Z178,Z178⟩,⟨Z1139,(R Z5084 u78 78),Z1139,Z1139⟩,⟨Z2006,(R Z6792 u128 128),Z2006,Z2006⟩,⟨(R Z2760 u22 22),(R Z7754 u92 92),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z346,Z3873,Z346,Z346⟩,⟨Z1321,(R (R Z5184 u78 78) u112 112),Z1321,Z1321⟩,⟨Z2200,(R Z7144 u128 128),Z2200,Z2200⟩,Z2864⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4624,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u32 Z1531 32),Z5566,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u109 Z2326 109),(R Z7450 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3065⟩,⟨⟨Z959,(R Z4904 u78 78),Z959,Z959⟩,⟨(R u43 Z1801 43),(R Z5867 u112 112),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2591 49),(R Z7629 u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R u32 Z3273 32)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3388,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z993,Z4949,Z993,Z993⟩,⟨Z1877,Z6326,Z1877,Z1877⟩,⟨Z2654,(R (R Z7672 u88 88) u128 128),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z226 65),Z3708,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1164,(R Z5109 u78 78),Z1164,Z1164⟩,⟨Z2050,(R Z6934 u88 88),Z2050,Z2050⟩,⟨Z2795,(R Z7831 u128 128),Z2795,Z2795⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4068,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1382,(R Z5303 u112 112),Z1382,Z1382⟩,⟨(R u107 Z2234 107),Z7246,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2942⟩,⟨⟨(R Z774 u80 80),(R (R Z4753 u22 22) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1609 93),(R Z5643 u112 112),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7507 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u45 Z3113 45)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3517,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1009,Z5044,Z1009,Z1009⟩,⟨(R u109 Z1931 109),Z6526,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2674,(R Z7695 u92 92),Z2674,Z2674⟩⟩,⟨⟨Z277,Z3767,Z277,Z277⟩,⟨(R u32 Z1210 32),(R Z5135 u78 78),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2067,(R Z6974 u88 88),Z2067,Z2067⟩,⟨Z2827,(R Z7852 u128 128),Z2827,Z2827⟩⟩,⟨⟨Z499,(R (R Z4169 u78 78) u112 112),Z499,Z499⟩,⟨Z1421,(R Z5410 u112 112),Z1421,Z1421⟩,⟨(R u43 Z2250 43),(R Z7399 u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2985⟩,⟨⟨(R u32 (R u16 Z793 16) 32),(R Z4779 u112 112),(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨(R u32 (R u16 Z1639 16) 32),(R Z5810 u112 112),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨(R u113 Z2515 113),(R Z7545 u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3184⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3564,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1068 u29 29),(R Z5070 u78 78),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1984,(R Z6712 u128 128),Z1984,Z1984⟩,⟨(R u113 Z2725 113),(R Z7734 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z331,Z3830,Z331,Z331⟩,⟨(R Z1304 u81 81),(R Z5171 u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7021 u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2846⟩,⟨⟨(R u107 Z548 107),(R Z4404 u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1500 93),(R (R Z5499 u22 22) u112 112),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2314 109),(R Z7429 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u107 Z3028 107)⟩,⟨⟨Z924,Z4876,Z924,Z924⟩,⟨Z1768,(R Z5846 u112 112),Z1768,Z1768⟩,⟨(R u113 Z2551 113),(R Z7592 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3255⟩⟩,⟨⟨⟨Z182,Z3632,Z182,Z182⟩,⟨(R Z1144 u88 88),(R (R Z5088 u22 22) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2020,(R Z6805 u128 128),Z2020,Z2020⟩,⟨Z2768,(R Z7759 u92 92),Z2768,Z2768⟩⟩,⟨⟨Z353,Z3878,Z353,Z353⟩,⟨Z1325,(R Z5188 u78 78),Z1325,Z1325⟩,⟨Z2204,Z7193,Z2204,Z2204⟩,Z2869⟩,⟨⟨Z618,Z4648,Z618,Z618⟩,⟨(R (R Z1544 u22 22) u29 29),Z5576,(R (R Z1544 u22 22) u29 29),(R (R Z1544 u22 22) u29 29)⟩,⟨(R u45 Z2330 45),(R Z7467 u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3074⟩,⟨⟨Z969,(R Z4908 u78 78),Z969,Z969⟩,⟨(R u107 Z1818 107),Z5871,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),(R Z7637 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R u32 Z3277 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u32 Z3284 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z980,(R Z4915 u78 78),Z980,Z980⟩,⟨Z1833,(R Z5992 u92 92),Z1833,Z1833⟩,⟨(R u113 Z2617 113),(R (R Z7644 u88 88) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z187,Z3651,Z187,Z187⟩,⟨Z1149,(R (R Z5095 u22 22) u78 78),Z1149,Z1149⟩,⟨Z2032,(R Z6842 u92 92),Z2032,Z2032⟩,⟨Z2773,(R Z7766 u92 92),Z2773,Z2773⟩⟩,⟨⟨(R u16 Z367 16),Z3884,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1339,(R (R Z5217 u22 22) u112 112),Z1339,Z1339⟩,⟨(R u43 Z2222 43),Z7206,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2889 u88 88)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4704 u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1571 u78 78) u96 96),Z5582,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u45 Z2335 45),(R Z7478 u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3080⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z998,(R Z4974 u112 112),Z998,Z998⟩,⟨Z1885,(R Z6346 u128 128),Z1885,Z1885⟩,⟨Z2663,(R (R Z7677 u88 88) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z237 65),Z3716,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1191,(R Z5115 u78 78),Z1191,Z1191⟩,⟨Z2055,(R Z6947 u88 88),Z2055,Z2055⟩,⟨Z2807,(R Z7836 u128 128),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z434 65),Z4108,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1407 u92 92),(R (R Z5322 u22 22) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2239 107),(R Z7251 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2959⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(R Z4760 u78 78),(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨(R u93 Z1614 93),(R Z5693 u112 112),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2490 49),Z7517,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨Z87,Z3536,Z87,Z87⟩,⟨Z1025,(R Z5057 u78 78),Z1025,Z1025⟩,⟨Z1956,(R Z6538 u92 92),Z1956,Z1956⟩,⟨Z2679,(R Z7717 u128 128),Z2679,Z2679⟩⟩,⟨⟨Z292,Z3793,Z292,Z292⟩,⟨Z1254,(R Z5159 u78 78),Z1254,Z1254⟩,⟨Z2078,Z6986,Z2078,Z2078⟩,Z2833⟩,⟨⟨(R Z508 u78 78),(R Z4184 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1428,(R (R Z5426 u22 22) u112 112),Z1428,Z1428⟩,⟨(R u107 Z2276 107),(R Z7411 u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z2990⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4808 u22 22) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1647 32),(R Z5828 u112 112),(R u32 Z1647 32),(R u32 Z1647 32)⟩,⟨(R u49 Z2523 49),(R Z7560 u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨Z160,Z3577,Z160,Z160⟩,⟨(R u93 Z1083 93),(R Z5075 u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1991,Z6756,Z1991,Z1991⟩,⟨Z2737,(R Z7741 u92 92),Z2737,Z2737⟩⟩,⟨⟨Z336,Z3860,Z336,Z336⟩,⟨Z1313,(R Z5176 u78 78),Z1313,Z1313⟩,⟨Z2155,(R Z7035 u128 128),Z2155,Z2155⟩,Z2853⟩,⟨⟨(R u107 Z558 107),(R Z4496 u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1513 93),(R Z5504 u22 22),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2319 109),Z7438,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z933 u81 81),(R Z4889 u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1775,(R Z5856 u112 112),Z1775,Z1775⟩,⟨(R u113 Z2556 113),Z7613,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z985 u81 81),(R Z4919 u78 78),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1858,Z6296,Z1858,Z1858⟩,⟨Z2645,(R (R Z7648 u88 88) u92 92),Z2645,Z2645⟩⟩,⟨⟨Z192,Z3672,Z192,Z192⟩,⟨Z1153,(R (R Z5099 u22 22) u78 78),Z1153,Z1153⟩,⟨Z2041,(R Z6877 u128 128),Z2041,Z2041⟩,⟨Z2777,(R Z7802 u128 128),Z2777,Z2777⟩⟩,⟨⟨Z380,(R Z3979 u78 78),Z380,Z380⟩,⟨Z1352,(R Z5253 u112 112),Z1352,Z1352⟩,⟨(R u107 Z2226 107),(R (R Z7228 u88 88) u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2893⟩,⟨⟨(R u16 Z687 16),Z4728,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u32 Z1579 32),(R Z5593 u112 112),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u109 Z2360 109),(R Z7488 u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1002,(R Z4997 u112 112),Z1002,Z1002⟩,⟨Z1889,(R (R Z6454 u88 88) u92 92),Z1889,Z1889⟩,⟨Z2667,(R Z7682 u88 88),Z2667,Z2667⟩⟩,⟨⟨(R Z268 u22 22),Z3758,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1195 u88 88),(R Z5123 u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2060,Z6954,Z2060,Z2060⟩,⟨Z2817,(R Z7842 u128 128),Z2817,Z2817⟩⟩,⟨⟨Z459,(R (R Z4132 u22 22) u78 78),Z459,Z459⟩,⟨(R Z1411 u92 92),(R Z5347 u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2243 43),Z7263,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2973⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(R Z4764 u78 78),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨Z1618,(R Z5701 u112 112),Z1618,Z1618⟩,⟨(R u113 Z2506 113),(R Z7525 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3543,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1038 u88 88),(R Z5061 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1965,(R Z6562 u92 92),Z1965,Z1965⟩,⟨(R u49 Z2694 49),Z7725,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z300,Z3810,Z300,Z300⟩,⟨(R u93 Z1281 93),(R Z5163 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2085,(R Z6992 u92 92),Z2085,Z2085⟩,Z2837⟩,⟨⟨Z512,(R Z4236 u112 112),Z512,Z512⟩,⟨(R u93 Z1493 93),(R (R Z5449 u22 22) u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2299 45),Z7418,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2995⟩,⟨⟨Z898,Z4824,Z898,Z898⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5837,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2527 49),(R Z7573 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z3210 u128 128)⟩⟩,⟨⟨⟨Z173,Z3613,Z173,Z173⟩,⟨Z1129,(R Z5081 u78 78),Z1129,Z1129⟩,⟨Z1995,(R Z6781 u88 88),Z1995,Z1995⟩,⟨(R Z2757 u22 22),(R Z7748 u92 92),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z343,Z3864,Z343,Z343⟩,⟨Z1318,(R Z5181 u78 78),Z1318,Z1318⟩,⟨Z2180,(R Z7131 u92 92),Z2180,Z2180⟩,Z2859⟩,⟨⟨Z606,Z4600,Z606,Z606⟩,⟨(R u93 Z1517 93),(R Z5508 u22 22),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2323 109),(R Z7444 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3047⟩,⟨⟨Z954,(R Z4897 u112 112),Z954,Z954⟩,⟨Z1782,(R Z5864 u112 112),Z1782,Z1782⟩,⟨(R u49 Z2576 49),Z7624,(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R u32 Z3268 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3375,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z990,Z4939,Z990,Z990⟩,⟨Z1869,Z6306,Z1869,Z1869⟩,⟨Z2650,(R (R Z7659 u88 88) u128 128),Z2650,Z2650⟩⟩,⟨⟨(R u1 Z206 1),Z3688,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1159,(R Z5103 u78 78),Z1159,Z1159⟩,⟨Z2047,Z6903,Z2047,Z2047⟩,⟨Z2781,(R Z7822 u128 128),Z2781,Z2781⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4031 u112 112),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1359 u92 92),Z5288,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2230 107),(R Z7238 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u113 Z2928 113)⟩,⟨⟨Z764,(R Z4746 u112 112),Z764,Z764⟩,⟨Z1589,(R Z5627 u112 112),Z1589,Z1589⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7502 u88 88) u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1006,(R Z5031 u112 112),Z1006,Z1006⟩,⟨(R u109 Z1924 109),(R Z6484 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2671,(R Z7691 u92 92),Z2671,Z2671⟩⟩,⟨⟨(R Z272 u22 22),Z3762,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1199 u88 88),(R Z5132 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2064,(R Z6970 u128 128),Z2064,Z2064⟩,⟨Z2821,(R Z7848 u128 128),Z2821,Z2821⟩⟩,⟨⟨Z488,(R Z4160 u78 78),Z488,Z488⟩,⟨(R u32 Z1418 32),(R Z5403 u112 112),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u43 Z2247 43),(R Z7282 u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2979⟩,⟨⟨(R u16 Z790 16),Z4768,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u32 (R u16 Z1631 16) 32),(R Z5807 u112 112),(R u32 (R u16 Z1631 16) 32),(R u32 (R u16 Z1631 16) 32)⟩,⟨(R u113 Z2511 113),(R (R Z7530 u92 92) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3180⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3553,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1064 u22 22) u29 29),(R Z5067 u78 78),(R (R Z1064 u22 22) u29 29),(R (R Z1064 u22 22) u29 29)⟩,⟨Z1976,(R Z6652 u128 128),Z1976,Z1976⟩,⟨(R u113 Z2718 113),(R Z7731 u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z328,Z3825,Z328,Z328⟩,⟨(R u93 Z1292 93),(R (R Z5167 u78 78) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2096 u112 112),(R (R Z7000 u92 92) u128 128),(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2841⟩,⟨⟨(R u107 Z542 107),Z4376,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1497 93),(R (R Z5489 u22 22) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2310 45),(R (R Z7424 u88 88) u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u43 Z3005 43)⟩,⟨⟨Z921,Z4868,Z921,Z921⟩,⟨Z1754,(R Z5843 u112 112),Z1754,Z1754⟩,⟨(R u49 Z2532 49),Z7586,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3235⟩⟩,⟨⟨⟨Z179,Z3617,Z179,Z179⟩,⟨Z1141,(R Z5085 u78 78),Z1141,Z1141⟩,⟨Z2015,(R Z6794 u88 88),Z2015,Z2015⟩,⟨Z2762,(R Z7755 u92 92),Z2762,Z2762⟩⟩,⟨⟨Z347,Z3874,Z347,Z347⟩,⟨Z1322,(R (R Z5185 u78 78) u112 112),Z1322,Z1322⟩,⟨Z2201,(R Z7169 u128 128),Z2201,Z2201⟩,Z2865⟩,⟨⟨(R Z615 u92 92),(R Z4632 u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u32 Z1532 32),(R Z5567 u112 112),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u109 Z2327 109),(R Z7451 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3067⟩,⟨⟨Z960,(R Z4905 u78 78),Z960,Z960⟩,⟨(R u43 Z1802 43),(R Z5868 u112 112),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2602 113),(R Z7632 u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R u32 Z3274 32)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3412,Z35,Z35⟩,⟨Z994,(R (R Z4961 u22 22) u112 112),Z994,Z994⟩,⟨Z1879,Z6328,Z1879,Z1879⟩,⟨Z2659,(R Z7673 u88 88),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z227 65),Z3710,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,(R (R Z5110 u78 78) u112 112),Z1167,Z1167⟩,⟨Z2051,Z6937,Z2051,Z2051⟩,⟨Z2796,(R Z7832 u128 128),Z2796,Z2796⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4076,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1383,(R Z5304 u112 112),Z1383,Z1383⟩,⟨(R u107 Z2235 107),(R Z7247 u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2946⟩,⟨⟨(R Z775 u80 80),(R Z4754 u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u93 Z1610 93),(R Z5644 u112 112),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7509 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1011,(R Z5047 u112 112),Z1011,Z1011⟩,⟨(R u109 Z1936 109),(R Z6530 u128 128),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2675,(R (R Z7696 u92 92) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z283,Z3769,Z283,Z283⟩,⟨(R u32 Z1218 32),(R Z5136 u78 78),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2068,(R Z6975 u88 88),Z2068,Z2068⟩,Z2828⟩,⟨⟨Z500,(R (R Z4171 u78 78) u112 112),Z500,Z500⟩,⟨Z1422,(R Z5411 u112 112),Z1422,Z1422⟩,⟨(R u43 Z2252 43),(R Z7401 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z2986⟩,⟨⟨(R u32 (R u16 Z794 16) 32),Z4780,(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨(R u32 (R u16 Z1641 16) 32),Z5816,(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u113 Z2516 113),(R Z7551 u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3191⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3569,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),(R Z5071 u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1986,(R Z6730 u128 128),Z1986,Z1986⟩,⟨(R u113 Z2726 113),(R Z7736 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z332,Z3831,Z332,Z332⟩,⟨Z1307,(R Z5172 u78 78),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7025,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2847⟩,⟨⟨(R u107 Z551 107),Z4408,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1501 93),(R (R Z5500 u22 22) u112 112),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2315 109),(R Z7431 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u107 Z3031 107)⟩,⟨⟨Z926,(R Z4878 u112 112),Z926,Z926⟩,⟨Z1769,Z5849,Z1769,Z1769⟩,⟨(R u113 Z2552 113),(R Z7595 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z183,Z3633,Z183,Z183⟩,⟨(R Z1145 u88 88),(R (R Z5089 u22 22) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2021,(R (R Z6819 u88 88) u92 92),Z2021,Z2021⟩,⟨Z2769,(R Z7760 u92 92),Z2769,Z2769⟩⟩,⟨⟨Z356,Z3880,Z356,Z356⟩,⟨Z1326,(R Z5189 u78 78),Z1326,Z1326⟩,⟨Z2205,Z7195,Z2205,Z2205⟩,Z2872⟩,⟨⟨(R u109 Z657 109),(R Z4656 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1550 93),(R Z5577 u112 112),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u45 Z2331 45),Z7468,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3075⟩,⟨⟨Z970,(R Z4909 u78 78),Z970,Z970⟩,⟨(R u107 Z1819 107),Z5872,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2612 113),(R Z7638 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R u32 Z3279 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25735 ok25735)
