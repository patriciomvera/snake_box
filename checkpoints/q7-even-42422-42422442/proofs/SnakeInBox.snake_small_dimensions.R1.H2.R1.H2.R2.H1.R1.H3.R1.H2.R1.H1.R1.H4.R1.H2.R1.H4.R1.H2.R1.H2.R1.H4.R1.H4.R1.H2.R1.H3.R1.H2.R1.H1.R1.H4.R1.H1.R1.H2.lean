import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s37081 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114783987) (lf 1099005860212703288) (lf 57349)) (node (lf 10478164998020038557708) (lf 954852741401444376) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 35737953443865) (lf 92369580261406) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002017000365523092) (lf 6936714436824497684488) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 79790579942186610048679940) (lf 8120967233) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 12483584058) (lf 1384489) (lf 1384489)) (node (lf 140200551866551) (lf 112161460944936) (lf 140200551866551) (lf 140200551866551)) (node (lf 1728715) (lf 6936714440123032567822) (lf 1728715) (lf 1728715))) (node (node (lf 87420906365063) (lf 3326247) (lf 87420906365063) (lf 87420906365063)) (node (lf 15906349221) (lf 9150422809263519252496) (lf 15906349221) (lf 15906349221)) (node (lf 44535120453641) (lf 9150503894947532996662) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852630117) (lf 801730904363253796) (lf 7852630117) (lf 7852630117))) (node (node (lf 83418980840616371656237060) (lf 3539287) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1089971177395601554) (lf 8265096191712208519192) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 61028331806795) (lf 123158993305676) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943819) (lf 9002857874867945439268) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 1597587) (lf 136905641238745) (lf 9003083068043453907004) (lf 1597587)) (node (lf 8191210140077751713934) (lf 112161125400604) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105016045559987) (lf 7527109338470707314718) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023635) (lf 846751500763332616) (lf 2023635) (lf 2023635))) (node (node (lf 110512261243017) (lf 3178761) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727112224777) (lf 954875284275494988) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738222010417) (lf 1144014369366392884) (lf 35738222010417) (lf 35738222010417)) (node (lf 1843421) (lf 8781587005880947834894) (lf 1843421) (lf 1843421))) (node (node (lf 26939175854089) (lf 3359031) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819243151) (lf 864774695634042904) (lf 12819243151) (lf 12819243151)) (node (lf 128106595131529) (lf 9150449853951027707962) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 1098976176351641650) (lf 1892455) (lf 1892455))) (node (node (lf 3691241495) (lf 3309929) (lf 3691241495) (lf 3691241495)) (node (lf 31339638464533) (lf 1116979577059786780) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125265038) (lf 136354475212896) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906676941) (lf 9002857875967457067046) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 13221568645) (lf 17114816699) (lf 13221568645) (lf 13221568645)) (node (lf 1008911880453030032) (lf 10940039198) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 33539064504349) (lf 9150503881753393463326) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510288921) (lf 6567707499954620760076) (lf 6510288921) (lf 6510288921))) (node (node (lf 11476770955) (lf 3457297) (lf 11476770955) (lf 11476770955)) (node (lf 8560081976655523119240) (lf 16643981347) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663171) (lf 1008918473160097844) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764496) (lf 9002749779680795328532) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 114908697059465) (lf 3522881) (lf 114908697059465) (lf 114908697059465)) (node (lf 1071961176731369614) (lf 9150341748868272947224) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 15772278987) (lf 9150593969139103825978) (lf 15772278987) (lf 15772278987)) (node (lf 9076870068535266164902) (lf 747687701855387684) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10330573028832560988180) (lf 3408249) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638307680295) (lf 864793387331960860) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085573321) (lf 1004406082002976804) (lf 123709085573321) (lf 123709085573321)) (node (lf 8255348851) (lf 1062946276330897456) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 11208302727) (lf 2089087) (lf 11208302727) (lf 11208302727)) (node (lf 1026913085091496068) (lf 139648916504628) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 34638576148511) (lf 1144006672784982056) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007709) (lf 8560090967907697573900) (lf 1007709) (lf 1007709))) (node (node (lf 9887797112474236461060) (lf 3359007) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12685025451) (lf 9663905808) (lf 12685025451) (lf 12685025451)) (node (lf 8412670172896167502018) (lf 7084387493895012302902) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 936830091722686484) (lf 1876131) (lf 1876131))) (node (node (lf 7674638256168252833928) (lf 3490125) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953460905) (lf 8264979098121896673304) (lf 12953460905) (lf 12953460905)) (node (lf 114912724082829) (lf 116561118134336) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117020816129425576) (lf 7674647265562168016932) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1946378259) (lf 878288798419763216) (lf 1946378259) (lf 1946378259)) (node (lf 35737953558581) (lf 13690830876) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728707) (lf 6936606350433440595976) (lf 1728707) (lf 1728707)) (node (lf 16443662549) (lf 8560136024794692288562) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1106053) (lf 16577781943) (lf 8781505966376422457404) (lf 1106053)) (node (lf 10551960982613777399822) (lf 13087473688) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 94300641436780481642561560) (lf 954849988058710046) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 680007) (lf 747672308692598792) (lf 680007) (lf 680007))) (node (node (lf 79791760605869320014209028) (lf 3187075) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727112241189) (lf 1144021520219095098) (lf 57727112241189) (lf 57727112241189)) (node (lf 12819292319) (lf 9371900844932887904296) (lf 12819292319) (lf 12819292319)) (node (lf 1663131) (lf 6936741461720796839950) (lf 1663131) (lf 1663131))) (node (node (lf 113810124972175) (lf 3326251) (lf 113810124972175) (lf 113810124972175)) (node (lf 1062952877965000868) (lf 105562780467216) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 57729796874249) (lf 9150539923744552026166) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 1044925284241702948) (lf 7852564517) (lf 7852564517))) (node (node (lf 954846693886673028) (lf 3539291) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339638579237) (lf 123155503644696) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644900102929465414) (lf 116562057658446) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 792724797640802342) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1409359877) (lf 1121531563521933528) (lf 1409359877) (lf 1409359877)) (node (lf 106113677910161) (lf 116561319460892) (lf 106113677910161) (lf 106113677910161)) (node (lf 105015911276715) (lf 9150422816960100646942) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826967) (lf 7231970428395444469768) (lf 1826967) (lf 1826967))) (node (node (lf 7379454317793297612932) (lf 3326217) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57728185999369) (lf 13826023502) (lf 57728185999369) (lf 57728185999369)) (node (lf 11806208975238779568176) (lf 12482723892) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 794719) (lf 846764700808478740) (lf 794719) (lf 794719))) (node (node (lf 44531361882121) (lf 3227961) (lf 44531361882121) (lf 44531361882121)) (node (lf 11476983951) (lf 6715326495137909162008) (lf 11476983951) (lf 11476983951)) (node (lf 8560262142083443769540) (lf 109963645616186) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927751) (lf 114359947362360) (lf 7449927751) (lf 7449927751))) (node (node (lf 12282175639) (lf 3244397) (lf 12282175639) (lf 12282175639)) (node (lf 64325524299813) (lf 11274616860) (lf 64325524299813) (lf 64325524299813)) (node (lf 53331750412365) (lf 950373879711924232) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438291535) (lf 846770192461004842) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 11074183301) (lf 16846332093) (lf 11074183301) (lf 11074183301)) (node (lf 417827) (lf 11275624488) (lf 417827) (lf 417827)) (node (lf 1423172670715232284) (lf 9371900839435329765406) (lf 1423172670715232284) (lf 1423172670715232284)) (node (lf 15101272277) (lf 9002677717688710758412) (lf 15101272277) (lf 15101272277))) (node (node (lf 11476885643) (lf 3277077) (lf 11476885643) (lf 11476885643)) (node (lf 58827831861259) (lf 17046683683) (lf 58827831861259) (lf 58827831861259)) (node (lf 46734143692805) (lf 954876376337989684) (lf 46734143692805) (lf 46734143692805)) (node (lf 1013431976446263456) (lf 6936741465019331723284) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 114908697043081) (lf 3260741) (lf 114908697043081) (lf 114908697043081)) (node (lf 1369129474381381648) (lf 1008889885857579032) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 42336231399437) (lf 9372062984415078187066) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196222757368004648) (lf 765702100364902436) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 88520954929301) (lf 3195259) (lf 88520954929301) (lf 88520954929301)) (node (lf 93696104730989123407757334) (lf 1144016568389681180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 114912724066449) (lf 122607358115888) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443662515) (lf 7231970450385677025328) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13355835527) (lf 8523735103) (lf 13355835527) (lf 13355835527)) (node (lf 10847144912192706764834) (lf 1008913531129298998) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 106115691405495) (lf 9150404808059149271080) (lf 106115691405495) (lf 106115691405495)) (node (lf 1007691) (lf 1098955282677432332) (lf 1007691) (lf 1007691))) (node (node (lf 9731940485) (lf 3490079) (lf 9731940485) (lf 9731940485)) (node (lf 11476967565) (lf 756683905725431824) (lf 11476967565) (lf 11476967565)) (node (lf 8412670172895966150788) (lf 9150422830154240180278) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 7231970434992514236436) (lf 1892515) (lf 1892515))) (node (node (lf 10134659219) (lf 3457359) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 7379562404179991855128) (lf 1466419) (lf 1466419)) (node (lf 114912724033677) (lf 136352327729216) (lf 114912724033677) (lf 114912724033677)) (node (lf 1925227) (lf 9002812838871671652388) (lf 1925227) (lf 1925227))) (node (node (lf 10671579283) (lf 878307490117713936) (lf 10671579283) (lf 10671579283)) (node (lf 35737953558569) (lf 1008922871206674460) (lf 35737953558569) (lf 35737953558569)) (node (lf 64327135043605) (lf 666607515399782408) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547861) (lf 9002947954557074407474) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1597573) (lf 8121147449) (lf 8781532987974186729532) (lf 1597573)) (node (lf 105014166282395) (lf 10939170844) (lf 105014166282395) (lf 105014166282395)) (node (lf 67624193466427) (lf 1144001175226843166) (lf 67624193466427) (lf 67624193466427)) (node (lf 974871) (lf 6936741458422261956616) (lf 974871) (lf 974871))) (node (node (lf 110511187370119) (lf 3252619) (lf 110511187370119) (lf 110511187370119)) (node (lf 31338833174537) (lf 927847087293972544) (lf 31338833174537) (lf 31338833174537)) (node (lf 9371810785588751548574) (lf 136350717116456) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6510321749) (lf 9002812826777043746830) (lf 6510321749) (lf 6510321749))) (node (node (lf 10671480967) (lf 3260721) (lf 10671480967) (lf 10671480967)) (node (lf 1062952877964951692) (lf 109960827043856) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 99135754527527676485861384) (lf 9371954895824997842998) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241477) (lf 1044926383753330726) (lf 15638241477) (lf 15638241477))) (node (node (lf 116558434312324) (lf 3440993) (lf 116558434312324) (lf 116558434312324)) (node (lf 33538661834773) (lf 139648178307096) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912858300615) (lf 139651802185806) (lf 114912858300615) (lf 114912858300615)) (node (lf 200118431989836) (lf 846767993437749286) (lf 200118431989836) (lf 200118431989836)))) (node (node (node (lf 2483134469) (lf 8523833403) (lf 2483134469) (lf 2483134469)) (node (lf 123705863905425) (lf 139651063988252) (lf 123705863905425) (lf 123705863905425)) (node (lf 9224227824150620029098) (lf 7822284265248361283614) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076798002143725928598) (lf 8781496930589865377800) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 1006739467) (lf 3293453) (lf 1006739467) (lf 1006739467)) (node (lf 97318121824393) (lf 14228676692) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115624304816) (lf 918839882200645684) (lf 106115624304816) (lf 106115624304816)) (node (lf 1843423) (lf 1071944682177413140) (lf 1843423) (lf 1843423))) (node (node (lf 10035389073414974177288) (lf 3506491) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16040419471) (lf 8264852997332330070040) (lf 16040419471) (lf 16040419471)) (node (lf 8560262142083443769480) (lf 9150503897146556252218) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577798375) (lf 855787294031331388) (lf 16577798375) (lf 16577798375))) (node (node (lf 12282224791) (lf 3285391) (lf 12282224791) (lf 12282224791)) (node (lf 93091568025198314593337380) (lf 123151745187868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412305) (lf 116009215361044) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718443) (lf 8560136020396645777450) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 1105927) (lf 16443482301) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 107215269134388) (lf 1466531) (lf 1466531)) (node (lf 1581245) (lf 139648580960286) (lf 1581245) (lf 1581245)) (node (lf 15101272265) (lf 6936714439023520940044) (lf 15101272265) (lf 15101272265))) (node (node (lf 42332338626571) (lf 3473689) (lf 42332338626571) (lf 42332338626571)) (node (lf 10994736881380117200906) (lf 6862873421732043227152) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 97926681115941660810297348) (lf 1117009263874179124) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 8560081965106489327636) (lf 876647) (lf 876647))) (node (node (lf 114909770817673) (lf 3408201) (lf 114909770817673) (lf 114909770817673)) (node (lf 1369129474381381648) (lf 7084369463003828371480) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 59928551661581) (lf 9150485886046581620800) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835915977) (lf 792723698129174564) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 720660063086346376) (lf 3383707) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 100617327796375) (lf 954868679756480540) (lf 100617327796375) (lf 100617327796375)) (node (lf 941365585509941392) (lf 1044957720908464176) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007157) (lf 8781496952580097933360) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1122313) (lf 1148555360443678942) (lf 1122313) (lf 1122313)) (node (lf 11342766215) (lf 13087719478) (lf 11342766215) (lf 11342766215)) (node (lf 12953575607) (lf 7527136365566029725736) (lf 12953575607) (lf 12953575607)) (node (lf 1827037) (lf 8560136003903971360780) (lf 1827037) (lf 1827037))) (node (node (lf 1171471) (lf 3227941) (lf 1171471) (lf 1171471)) (node (lf 15906201741) (lf 918813493921480720) (lf 15906201741) (lf 15906201741)) (node (lf 15503794375) (lf 7822284278442500816950) (lf 15503794375) (lf 15503794375)) (node (lf 1990851) (lf 8781496937186935144468) (lf 1990851) (lf 1990851))) (node (node (lf 12013756563) (lf 3424597) (lf 12013756563) (lf 12013756563)) (node (lf 92487031319406406334308386) (lf 105563317338136) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 121509793800333) (lf 113263120072776) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960523) (lf 1044925280483213348) (lf 7449960523) (lf 7449960523))) (node (node (lf 12550627467) (lf 1144021517400522768) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136297) (lf 15033171996) (lf 66524279136297) (lf 66524279136297)) (node (lf 102762974708232082422267924) (lf 801728703729385480) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147447) (lf 882808885621522488) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 1204363) (lf 66528306077753) (lf 9002947960054632546364) (lf 1204363)) (node (lf 8191075032088930599054) (lf 107214866432028) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 94902964506261946789871642) (lf 100066161770526) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1777863) (lf 7674638242969750470664) (lf 1777863) (lf 1777863))) (node (node (lf 110512261111941) (lf 3350935) (lf 110512261111941) (lf 110512261111941)) (node (lf 26940786647049) (lf 13087801408) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362592317) (lf 864791188308672564) (lf 4362592317) (lf 4362592317)) (node (lf 6241820701) (lf 7674692289463813898254) (lf 6241820701) (lf 6241820701))) (node (node (lf 1187857) (lf 3391797) (lf 1187857) (lf 1187857)) (node (lf 16040468651) (lf 123154966773776) (lf 16040468651) (lf 16040468651)) (node (lf 128106595147913) (lf 7527136375461634375738) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676901) (lf 855780696961564720) (lf 15906676901) (lf 15906676901))) (node (node (lf 1677910023) (lf 3195235) (lf 1677910023) (lf 1677910023)) (node (lf 64324987412501) (lf 900806791724777500) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405532684431) (lf 9371954912317672259668) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941739) (lf 7674692302657953431590) (lf 1941739) (lf 1941739)))) (node (node (node (lf 4630814725) (lf 2056427) (lf 4630814725) (lf 4630814725)) (node (lf 1008894837821472912) (lf 918841536971112478) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 9224227823600260169882) (lf 9371810767442782191646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120901717) (lf 8707800026287440527368) (lf 8120901717) (lf 8120901717))) (node (node (lf 2885804043) (lf 3293455) (lf 2885804043) (lf 2885804043)) (node (lf 128104447385737) (lf 1117015863829921888) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115489988768) (lf 1116998268757737524) (lf 106115489988768) (lf 106115489988768)) (node (lf 1843297) (lf 738671706507608084) (lf 1843297) (lf 1843297))) (node (node (lf 88520417992845) (lf 3375425) (lf 88520417992845) (lf 88520417992845)) (node (lf 16040583311) (lf 756688303771942936) (lf 16040583311) (lf 16040583311)) (node (lf 5302214667) (lf 116560715481146) (lf 5302214667) (lf 5302214667)) (node (lf 16040911047) (lf 1062952876890751036) (lf 16040911047) (lf 16040911047))) (node (node (lf 31337759301641) (lf 3228021) (lf 31337759301641) (lf 31337759301641)) (node (lf 34638441930803) (lf 864791188308672540) (lf 34638441930803) (lf 34638441930803)) (node (lf 53331750363153) (lf 950357388916310052) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911055) (lf 6936777509209513541680) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 4765048839) (lf 137455329837244) (lf 4765048839) (lf 4765048839)) (node (lf 10773348921001831055364) (lf 123158389325876) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 69823350956091) (lf 927833887449972776) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564270233) (lf 6936741460621285212172) (lf 14564270233) (lf 14564270233))) (node (node (lf 9887580933094851559428) (lf 3440925) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550758539) (lf 711647907975233552) (lf 12550758539) (lf 12550758539)) (node (lf 112713432342661) (lf 1144037459110920244) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 9002812830075578630164) (lf 1892581) (lf 1892581))) (node (node (lf 7674566190327676371080) (lf 3375437) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1450129) (lf 9371765728147973521432) (lf 1450129) (lf 1450129)) (node (lf 100344827939109294114947084) (lf 113262583201856) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835899561) (lf 801730897383931940) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 972865490711134344) (lf 3342721) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1107989974220161174) (lf 1144019866924613660) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 696403) (lf 127558314950712) (lf 696403) (lf 696403)) (node (lf 112434528969722038816768052) (lf 936846584397103154) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 22541666230281) (lf 9408965512754617893054) (lf 22541666230281) (lf 22541666230281)) (node (lf 15503646887) (lf 918841538850160698) (lf 15503646887) (lf 15503646887)) (node (lf 17114341567) (lf 105564391079976) (lf 17114341567) (lf 17114341567)) (node (lf 1810587) (lf 6936642382528994508814) (lf 1810587) (lf 1810587))) (node (node (lf 9961376916589078724614) (lf 3162407) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12685025421) (lf 100065222246416) (lf 12685025421) (lf 12685025421)) (node (lf 15503777927) (lf 9371810780636921724982) (lf 15503777927) (lf 15503777927)) (node (lf 7315726437) (lf 8560226080294565445652) (lf 7315726437) (lf 7315726437))) (node (node (lf 46731190542357) (lf 3359063) (lf 46731190542357) (lf 46731190542357)) (node (lf 133602945163411) (lf 109961363914776) (lf 133602945163411) (lf 133602945163411)) (node (lf 8707854109071898132620) (lf 139651399532616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846266603) (lf 7674692301558441803812) (lf 16846266603) (lf 16846266603))) (node (node (lf 10478164980977407000588) (lf 878301993096364056) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 66524816023605) (lf 17046683676) (lf 66524816023605) (lf 66524816023605)) (node (lf 9003002018649834406084) (lf 6125057697579801018376) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130803) (lf 1071960072789655608) (lf 16712130803) (lf 16712130803)))))) (node (node (node (node (node (lf 90117) (lf 16577880247) (lf 7231979464182001549372) (lf 90117)) (node (lf 1302559) (lf 954870333587488792) (lf 1302559) (lf 1302559)) (node (lf 66524816023593) (lf 819741997224329246) (lf 66524816023593) (lf 66524816023593)) (node (lf 729159) (lf 7674584199774221926408) (lf 729159) (lf 729159))) (node (node (lf 79791760605864921497911300) (lf 211114689232960) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 12482797626) (lf 26940786663461) (lf 26940786663461)) (node (lf 12819325087) (lf 113260972589096) (lf 12819325087) (lf 12819325087)) (node (lf 2056403) (lf 747675607227482126) (lf 2056403) (lf 2056403))) (node (node (lf 9731956871) (lf 3162411) (lf 9731956871) (lf 9731956871)) (node (lf 15906152589) (lf 7379562399781945344016) (lf 15906152589) (lf 15906152589)) (node (lf 57729796874309) (lf 113261912113206) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 90170691354660) (lf 7315693637) (lf 7315693637))) (node (node (lf 117108257235091) (lf 3359067) (lf 117108257235091) (lf 117108257235091)) (node (lf 1089973376418857106) (lf 116558433779736) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 61028331806735) (lf 9371954907919625748556) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 9002866882067200196644) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 7158066364012550996100) (lf 1121531563521933528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88521357598865) (lf 112163272884252) (lf 88521357598865) (lf 88521357598865)) (node (lf 103916399648939) (lf 7822257243650597011486) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728663) (lf 936823494652919816) (lf 1728663) (lf 1728663))) (node (node (lf 6198790635083801870468) (lf 3211529) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339370061833) (lf 13691543628) (lf 31339370061833) (lf 31339370061833)) (node (lf 4362575929) (lf 918836583665713204) (lf 4362575929) (lf 4362575929)) (node (lf 14832804045) (lf 738678309751390228) (lf 14832804045) (lf 14832804045))) (node (node (lf 44531361898505) (lf 3408183) (lf 44531361898505) (lf 44531361898505)) (node (lf 16040583345) (lf 1008889885857382424) (lf 16040583345) (lf 16040583345)) (node (lf 128107668971721) (lf 9371810782835944980538) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449944167) (lf 103364830920760) (lf 7449944167) (lf 7449944167))) (node (node (lf 10268893331) (lf 3342697) (lf 10268893331) (lf 10268893331)) (node (lf 64325255864357) (lf 1144001175226662940) (lf 64325255864357) (lf 64325255864357)) (node (lf 8781650092016033906830) (lf 139653010145376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941709) (lf 6936768498711723900970) (lf 1941709) (lf 1941709)))) (node (node (node (lf 10000375941) (lf 16846315707) (lf 10000375941) (lf 10000375941)) (node (lf 303139) (lf 13087522846) (lf 303139) (lf 303139)) (node (lf 35738221977629) (lf 113260301500446) (lf 35738221977629) (lf 35738221977629)) (node (lf 8120901705) (lf 666609714423037964) (lf 8120901705) (lf 8120901705))) (node (node (lf 13624254603) (lf 3522833) (lf 13624254603) (lf 13624254603)) (node (lf 1044931881915957384) (lf 16644333688) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1613893) (lf 13690830900) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 6936723450620822208532) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 114909770817679) (lf 3547567) (lf 114909770817679) (lf 114909770817679)) (node (lf 1071961176731336846) (lf 819738698689445912) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 13893197963) (lf 9371954898024021098554) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 6936723459416915230756) (lf 1908841) (lf 1908841))) (node (node (lf 84628054252196339615170568) (lf 3424633) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 93694038668630720082395158) (lf 1008908577555300380) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 114912858284177) (lf 1004407181514620964) (lf 114912858284177) (lf 114912858284177)) (node (lf 7852679219) (lf 1071953475719856176) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 13355786375) (lf 8523833455) (lf 13355786375) (lf 13355786375)) (node (lf 1368103) (lf 139651063988276) (lf 1368103) (lf 1368103)) (node (lf 69823216705591) (lf 7084369471799921393704) (lf 69823216705591) (lf 69823216705591)) (node (lf 761883) (lf 9002812825677532119052) (lf 761883) (lf 761883))) (node (node (lf 9731940491) (lf 3408159) (lf 9731940491) (lf 9731940491)) (node (lf 11879669901) (lf 1116971880478375952) (lf 11879669901) (lf 11879669901)) (node (lf 7822338331541218279556) (lf 7527109351664846848054) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 1062930883168108564) (lf 1925351) (lf 1925351))) (node (node (lf 1204243) (lf 3359055) (lf 1204243) (lf 1204243)) (node (lf 11879653521) (lf 102264782405656) (lf 11879653521) (lf 11879653521)) (node (lf 130305886871749) (lf 9150539929242110165056) (lf 130305886871749) (lf 130305886871749)) (node (lf 1049465172316979368) (lf 8560090981101837107236) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1946378251) (lf 107212047810576) (lf 1946378251) (lf 1946378251)) (node (lf 31339772813353) (lf 954876376337989660) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990867) (lf 7674476113383164837896) (lf 1990867) (lf 1990867)) (node (lf 16712114405) (lf 8707709977384637136946) (lf 16712114405) (lf 16712114405))))) (node (node (node (node (lf 1138821) (lf 9372063017957968363702) (lf 7674728343549600366652) (lf 1138821)) (node (lf 10551960982613777367054) (lf 1144021517937393688) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1531963) (lf 1008893184392462366) (lf 1531963) (lf 1531963)) (node (lf 679959) (lf 6936723444023752441864) (lf 679959) (lf 679959))) (node (node (lf 84122371432583) (lf 3195139) (lf 84122371432583) (lf 84122371432583)) (node (lf 31339370061863) (lf 900825489529700416) (lf 31339370061863) (lf 31339370061863)) (node (lf 17114325175) (lf 123156577386536) (lf 17114325175) (lf 17114325175)) (node (lf 2056347) (lf 6936768483318561112078) (lf 2056347) (lf 2056347))) (node (node (lf 13892722831) (lf 3178801) (lf 13892722831) (lf 13892722831)) (node (lf 1062946280492531852) (lf 9150449830861283524624) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 99135754527527676485877828) (lf 9371900852629469298742) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6778560549) (lf 1098968479770247204) (lf 6778560549) (lf 6778560549))) (node (node (lf 116558434312338) (lf 3318163) (lf 116558434312338) (lf 116558434312338)) (node (lf 31339638579221) (lf 9150593950447406153752) (lf 31339638579221) (lf 31339638579221)) (node (lf 100948774286038799349235726) (lf 9371900865823608832078) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1639370194860933196) (lf 6936768496512700645414) (lf 1639370194860933196) (lf 1639370194860933196)))) (node (node (node (lf 2483101701) (lf 136905708339416) (lf 2483101701) (lf 2483101701)) (node (lf 123705863954577) (lf 123158389325852) (lf 123705863954577) (lf 123705863954577)) (node (lf 102816351084699) (lf 9371783745845017919518) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023623) (lf 7674692286165279014920) (lf 2023623) (lf 2023623))) (node (node (lf 7379454317793767399558) (lf 3178765) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318121824421) (lf 1008922875703066708) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691421857) (lf 1116994970222805044) (lf 106115691421857) (lf 106115691421857)) (node (lf 778319) (lf 855771900063236116) (lf 778319) (lf 778319))) (node (node (lf 44533509398541) (lf 3359035) (lf 44533509398541) (lf 44533509398541)) (node (lf 16040419495) (lf 6862900447727854010392) (lf 16040419495) (lf 16040419495)) (node (lf 7969930299079227113608) (lf 9150485882748046737466) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927719) (lf 127554087092280) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671546515) (lf 3309933) (lf 10671546515) (lf 10671546515)) (node (lf 64325524299797) (lf 1116985074618007580) (lf 64325524299797) (lf 64325524299797)) (node (lf 44535523155985) (lf 1004417075240370184) (lf 44535523155985) (lf 44535523155985)) (node (lf 1648386740300103782) (lf 1098971775351849002) (lf 1648386740300103782) (lf 1648386740300103782)))) (node (node (node (lf 13221666949) (lf 16846266557) (lf 13221666949) (lf 13221666949)) (node (lf 1351843) (lf 13087604776) (lf 1351843) (lf 1351843)) (node (lf 12953559227) (lf 123155906297886) (lf 12953559227) (lf 12953559227)) (node (lf 14564368585) (lf 87970325921804) (lf 14564368585) (lf 14564368585))) (node (node (lf 13624500363) (lf 3375385) (lf 13624500363) (lf 13624500363)) (node (lf 1342104577679573002) (lf 17046986878) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 55531042086981) (lf 13825065012) (lf 55531042086981) (lf 55531042086981)) (node (lf 843877) (lf 6567833605142233874452) (lf 843877) (lf 843877))) (node (node (lf 97317584773261) (lf 3293509) (lf 97317584773261) (lf 97317584773261)) (node (lf 167130062790696) (lf 10200973336) (lf 167130062790696) (lf 167130062790696)) (node (lf 59928820162629) (lf 7527172407557188288576) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282128667113555558440) (lf 6936741473815424745508) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 88520954929289) (lf 3219847) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642841255) (lf 900825483422728220) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085556881) (lf 846773492539424816) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577880243) (lf 7674692308155511570480) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11208417415) (lf 69827243729007) (lf 11208417415) (lf 11208417415)) (node (lf 10847144904496058220550) (lf 12214255651) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12953575611) (lf 8264979106917989695528) (lf 12953575611) (lf 12953575611)) (node (lf 614427) (lf 7010609501709550452748) (lf 614427) (lf 614427))) (node (node (lf 112709673787525) (lf 3522847) (lf 112709673787525) (lf 112709673787525)) (node (lf 15906201765) (lf 7822176171160722800656) (lf 15906201765) (lf 15906201765)) (node (lf 1630279) (lf 9371783759039157452854) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 7674692292762348781588) (lf 1990891) (lf 1990891))) (node (node (lf 10403094675) (lf 3539279) (lf 10403094675) (lf 10403094675)) (node (lf 32439284441139) (lf 7527136356769936703512) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510062301325) (lf 139650862661696) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449976939) (lf 846766893926121508) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671579275) (lf 918841536031588368) (lf 10671579275) (lf 10671579275)) (node (lf 35737953558553) (lf 14227767324) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974726248130400632900) (lf 6936642379230459625480) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1117027414004498644) (lf 9003056040948131495986) (lf 1117027414004498644) (lf 1117027414004498644))))) (node (node (node (node (lf 1138823) (lf 66528440295481) (lf 8560226102284798001212) (lf 1138823)) (node (lf 105014166282391) (lf 13086654492) (lf 105014166282391) (lf 105014166282391)) (node (lf 33539064487979) (lf 6863008537417445982238) (lf 33539064487979) (lf 33539064487979)) (node (lf 103367511432038938879508502) (lf 7674611221371986198536) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 84122371432581) (lf 3293443) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999399) (lf 12885426211) (lf 57728185999399) (lf 57728185999399)) (node (lf 1581121) (lf 139649252048936) (lf 1581121) (lf 1581121)) (node (lf 6510321741) (lf 846754799298215950) (lf 6510321741) (lf 6510321741))) (node (node (lf 113810124955783) (lf 3326257) (lf 113810124955783) (lf 113810124955783)) (node (lf 11879669927) (lf 112159850332176) (lf 11879669927) (lf 11879669927)) (node (lf 128106595147973) (lf 136351656640566) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 93469226237994) (lf 15638241445) (lf 15638241445))) (node (node (lf 1237015) (lf 3514795) (lf 1237015) (lf 1237015)) (node (lf 64325524299827) (lf 9372062965723380514840) (lf 64325524299827) (lf 64325524299827)) (node (lf 131405666967751) (lf 9372062995410194464846) (lf 131405666967751) (lf 131405666967751)) (node (lf 1639370194860933196) (lf 1044926379994841126) (lf 1639370194860933196) (lf 1639370194860933196)))) (node (node (node (lf 4630618117) (lf 13946306040905086091322) (lf 4630618117) (lf 4630618117)) (node (lf 123708011454617) (lf 107212987334686) (lf 123708011454617) (lf 123708011454617)) (node (lf 9224227824150620029082) (lf 8265006123018195828766) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777753) (lf 7674701293364533772296) (lf 1777753) (lf 1777753))) (node (node (lf 2885787659) (lf 3326221) (lf 2885787659) (lf 2885787659)) (node (lf 128104984289447) (lf 1144030866671910996) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115624304800) (lf 954868679756480564) (lf 106115624304800) (lf 106115624304800)) (node (lf 1827023) (lf 1098966279941685268) (lf 1827023) (lf 1827023))) (node (node (lf 10035389090457605750792) (lf 3178813) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12819161231) (lf 86871619387416) (lf 12819161231) (lf 12819161231)) (node (lf 8560262142083443753096) (lf 7822347331036307374138) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257863) (lf 882808891795603516) (lf 15638257863) (lf 15638257863))) (node (node (lf 12282159239) (lf 3342703) (lf 12282159239) (lf 12282159239)) (node (lf 93091568025198314593337364) (lf 426012) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395977) (lf 950363984912433172) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943823) (lf 8707709972986590625834) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 1006706695) (lf 15906611389) (lf 1006706695) (lf 1006706695)) (node (lf 1351717) (lf 112163272884276) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 9372062969021915398174) (lf 1564735) (lf 1564735)) (node (lf 16711950553) (lf 9002749775282748817420) (lf 16711950553) (lf 16711950553))) (node (node (lf 42333143932939) (lf 3522841) (lf 42333143932939) (lf 42333143932939)) (node (lf 1532075) (lf 7084234350616960499728) (lf 1532075) (lf 1532075)) (node (lf 97926681115943859833552900) (lf 1144030862041055284) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843843) (lf 801722101290909716) (lf 843843) (lf 843843))) (node (node (lf 114910844559497) (lf 3424585) (lf 114910844559497) (lf 114910844559497)) (node (lf 1369129474381381648) (lf 7822239225953552613400) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 100344827939109294114947140) (lf 9371846814931498893376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835915945) (lf 6936768495413189017636) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7969714099905612644488) (lf 3506559) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 135801968418983) (lf 1008911876090232860) (lf 135801968418983) (lf 135801968418983)) (node (lf 1008921229322190992) (lf 1004407182454145074) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 66528305913909) (lf 9002857881465015205936) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 13745036271623) (lf 1148555360443547838) (lf 13745036271623) (lf 13745036271623)) (node (lf 15503532199) (lf 864793393975787578) (lf 15503532199) (lf 15503532199)) (node (lf 106115691372703) (lf 7600923341861002149928) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810643) (lf 8707709956493916209164) (lf 1810643) (lf 1810643))) (node (node (lf 43431850270731) (lf 3260709) (lf 43431850270731) (lf 43431850270731)) (node (lf 12685025445) (lf 9664102416) (lf 12685025445) (lf 12685025445)) (node (lf 13490512007) (lf 8265006136212335362102) (lf 13490512007) (lf 13490512007)) (node (lf 1990819) (lf 9002857866071852417044) (lf 1990819) (lf 1990819))) (node (node (lf 7748434236364146507923) (lf 3473749) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 92487031301390908245950482) (lf 9150449835259330035736) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130305886822541) (lf 116561655005256) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960491) (lf 1098968476816965668) (lf 7449960491) (lf 7449960491))) (node (node (lf 837756402512576650) (lf 107212584484888) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 66524279136281) (lf 1117015860944044060) (lf 66524279136281) (lf 66524279136281)) (node (lf 134704738771141) (lf 87970057486344) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800679) (lf 936852081955274808) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 1335435) (lf 8121032761) (lf 8707908141265799938108) (lf 1335435)) (node (lf 8191210140627843104918) (lf 105564055535644) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 94905178124558541550665770) (lf 9150404802561591132190) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2023641) (lf 8560081958509419560968) (lf 2023641) (lf 2023641))) (node (node (lf 92919001391241) (lf 3547567) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727649128485) (lf 1116999922857476160) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356228145) (lf 1008906378532012084) (lf 35738356228145) (lf 35738356228145)) (node (lf 6241755165) (lf 8560136005003482988558) (lf 6241755165) (lf 6241755165))) (node (node (lf 9346855575561) (lf 3424565) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819243175) (lf 136349106503696) (lf 12819243175) (lf 12819243175)) (node (lf 128107132035269) (lf 7822284280641524072506) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 1044931881311469616) (lf 16443547845) (lf 16443547845))) (node (node (lf 3691192343) (lf 3309923) (lf 3691192343) (lf 3691192343)) (node (lf 33538930286629) (lf 954849988058529820) (lf 33538930286629) (lf 33538930286629)) (node (lf 8781650092566125297862) (lf 136353669906516) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726093) (lf 8560136018197622521894) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 9463472261) (lf 2056379) (lf 9463472261) (lf 9463472261)) (node (lf 1008911880453079192) (lf 954852741804097566) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1548349) (lf 109961766567966) (lf 1548349) (lf 1548349)) (node (lf 5973385241) (lf 8781587002582412951560) (lf 5973385241) (lf 5973385241))) (node (node (lf 5033517067) (lf 3375377) (lf 5033517067) (lf 5033517067)) (node (lf 128104984289417) (lf 1117015865977405536) (lf 128104984289417) (lf 128104984289417)) (node (lf 565315) (lf 1144019866924613684) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 6936714443421567451156) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 114908697059469) (lf 3408193) (lf 114908697059469) (lf 114908697059469)) (node (lf 855780697633505422) (lf 7084306412609045069848) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 13893214411) (lf 9150539925943575281722) (lf 13893214411) (lf 13893214411)) (node (lf 16040911015) (lf 1098981673909780540) (lf 16040911015) (lf 16040911015))) (node (node (lf 31337759285257) (lf 3277173) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772796967) (lf 1008906378532012060) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912858317001) (lf 1004400584444756004) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718415) (lf 9002812845468741419056) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 79187223900077411688054791) (lf 137454792966332) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 10773348927598900822020) (lf 1335348) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 35738356211743) (lf 1008898681950601256) (lf 35738356211743) (lf 35738356211743)) (node (lf 16711884953) (lf 6936768482219049484300) (lf 16711884953) (lf 16711884953))) (node (node (lf 9887797105876965343236) (lf 3473693) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15772115115) (lf 837748699420655632) (lf 15772115115) (lf 15772115115)) (node (lf 125908377215173) (lf 16643981364) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 846758097833099284) (lf 1925349) (lf 1925349))) (node (node (lf 7674638247921714299016) (lf 3391821) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12953460905) (lf 7084387477402337886232) (lf 12953460905) (lf 12953460905)) (node (lf 100344827939109294114897932) (lf 9150512907644345892928) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108474212521) (lf 6936777502612443775012) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 972865490711117960) (lf 878285499884830736) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1107986125593821334) (lf 13422362652) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 942163) (lf 1044951124644003900) (lf 942163) (lf 942163)) (node (lf 13724918087123332661300) (lf 1044932977064607794) (lf 13724918087123332661300) (lf 13724918087123332661300)))) (node (node (node (lf 40133852274697) (lf 8523817057) (lf 40133852274697) (lf 40133852274697)) (node (lf 15503515783) (lf 954870335869190202) (lf 15503515783) (lf 15503515783)) (node (lf 140200686117023) (lf 9150449844055423057960) (lf 140200686117023) (lf 140200686117023)) (node (lf 1827019) (lf 846764700405825550) (lf 1827019) (lf 1827019))) (node (node (lf 9961593089371192508422) (lf 3211559) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 15906349233) (lf 9150404794865009737744) (lf 15906349233) (lf 15906349233)) (node (lf 8486430125394151096454) (lf 109963377180726) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852597349) (lf 9002947938064399990804) (lf 7852597349) (lf 7852597349))) (node (node (lf 46732801155093) (lf 3408215) (lf 46732801155093) (lf 46732801155093)) (node (lf 133603213598867) (lf 112160387203096) (lf 133603213598867) (lf 133603213598867)) (node (lf 8707854107422429315212) (lf 9372062992111659581512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 8560136017098110894116) (lf 15906726091) (lf 15906726091))) (node (node (lf 10478164998020038606868) (lf 878304192119652376) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 31339638497305) (lf 1144050653250650140) (lf 31339638497305) (lf 31339638497305)) (node (lf 8117540287063797563540) (lf 6493992579054663139336) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114800375) (lf 1098981670956531768) (lf 17114800375) (lf 17114800375)))))) (node (node (node (node (node (lf 90119) (lf 17114783975) (lf 7674701321951836094524) (lf 90119)) (node (lf 10551960965571011592206) (lf 1008913529116033048) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 66524816023577) (lf 837756396002246686) (lf 66524816023577) (lf 66524816023577)) (node (lf 974937) (lf 8560027915313891016712) (lf 974937) (lf 974937))) (node (node (lf 79791760605869319544422404) (lf 211114286383168) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31338833174565) (lf 13087752250) (lf 31338833174565) (lf 31338833174565)) (node (lf 17114325179) (lf 8265096200508301541416) (lf 17114325179) (lf 17114325179)) (node (lf 1728667) (lf 6936723447322287325198) (lf 1728667) (lf 1728667))) (node (node (lf 113809185431687) (lf 3195179) (lf 113809185431687) (lf 113809185431687)) (node (lf 15906349197) (lf 7600923328666862616592) (lf 15906349197) (lf 15906349197)) (node (lf 44535120437257) (lf 8265096208204882935862) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 846766900637040676) (lf 7315693605) (lf 7315693605))) (node (node (lf 117108257235077) (lf 3391835) (lf 117108257235077) (lf 117108257235077)) (node (lf 8929061901273685835922) (lf 9150539907251877609496) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 61028197556295) (lf 136353133035596) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 9002947946860493013028) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 1089541) (lf 136905708437736) (lf 1089541) (lf 1089541)) (node (lf 106113677910169) (lf 113260637044764) (lf 106113677910169) (lf 106113677910169)) (node (lf 103916399648923) (lf 8264979101420431556638) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827015) (lf 1044909887320424456) (lf 1827015) (lf 1827015))) (node (node (lf 7379382255801213173892) (lf 3227913) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57728186064937) (lf 13691805772) (lf 57728186064937) (lf 57728186064937)) (node (lf 4362575921) (lf 954865381221548084) (lf 4362575921) (lf 4362575921)) (node (lf 1810645) (lf 801728704534691860) (lf 1810645) (lf 1810645))) (node (node (lf 44533509398543) (lf 3424567) (lf 44533509398543) (lf 44533509398543)) (node (lf 16040468623) (lf 10200776728) (lf 16040468623) (lf 16040468623)) (node (lf 128107132035209) (lf 7822320309438543102010) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 104464342564920) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671562903) (lf 3178861) (lf 10671562903) (lf 10671562903)) (node (lf 64325255864341) (lf 864783491727163420) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 139654620758136) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 801734195918815274) (lf 1957999) (lf 1957999)))) (node (node (node (lf 11074117765) (lf 16846250171) (lf 11074117765) (lf 11074117765)) (node (lf 319523) (lf 1144021518340046878) (lf 319523) (lf 319523)) (node (lf 11658630518499585720348) (lf 8265096195010743402526) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 5973286937) (lf 6936642381429482881036) (lf 5973286937) (lf 5973286937))) (node (node (lf 10403045515) (lf 3391763) (lf 10403045515) (lf 10403045515)) (node (lf 1044931881915941000) (lf 16643981379) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 46734412161093) (lf 1117004865827602484) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764448) (lf 7010510426915794632724) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 88520417976457) (lf 3178821) (lf 88520417976457) (lf 88520417976457)) (node (lf 1450033) (lf 864774695634239512) (lf 1450033) (lf 1450033)) (node (lf 8634004080183119200394) (lf 136351925076026) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500738633) (lf 8560036937906308562980) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10330573028832560988168) (lf 3449251) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 93696104730989123407855654) (lf 12482723868) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709085573265) (lf 1044957720103157796) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577896691) (lf 1098975073886732336) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 10134610055) (lf 8523833407) (lf 10134610055) (lf 10134610055)) (node (lf 56628540137479) (lf 864791194952532022) (lf 56628540137479) (lf 56628540137479)) (node (lf 69823216705567) (lf 8264961092519480180776) (lf 69823216705567) (lf 69823216705567)) (node (lf 680011) (lf 846753699786588172) (lf 680011) (lf 680011))) (node (node (lf 112709673787531) (lf 3440927) (lf 112709673787531) (lf 112709673787531)) (node (lf 15906250923) (lf 7084261372214724771856) (lf 15906250923) (lf 15906250923)) (node (lf 8412634141899923931268) (lf 8264979114614571089974) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 1098959680723943444) (lf 1990887) (lf 1990887))) (node (node (lf 3422724115) (lf 3408207) (lf 3422724115) (lf 3422724115)) (node (lf 12953460881) (lf 9150422813661565763608) (lf 12953460881) (lf 12953460881)) (node (lf 112713566560397) (lf 123158187999296) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117020816129196200) (lf 8707664933691781955620) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3959660571) (lf 878304191582781456) (lf 3959660571) (lf 3959660571)) (node (lf 31339772813337) (lf 13825064988) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728659) (lf 6936615357632695353352) (lf 1728659) (lf 1728659)) (node (lf 16712114389) (lf 9002857882564526833714) (lf 16712114389) (lf 16712114389))))) (node (node (node (node (lf 1204357) (lf 2039929) (lf 8560172059089269456956) (lf 1204357)) (node (lf 86441664369572064459407374) (lf 107212987154460) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638710399027) (lf 10603626526) (lf 34638710399027) (lf 34638710399027)) (node (lf 974919) (lf 7674593206973476683784) (lf 974919) (lf 974919))) (node (node (lf 92918464454791) (lf 3219847) (lf 92918464454791) (lf 92918464454791)) (node (lf 26940786663433) (lf 918839888039215168) (lf 26940786663433) (lf 26940786663433)) (node (lf 140200551833759) (lf 9150593959243499175976) (lf 140200551833759) (lf 140200551833759)) (node (lf 9224371956932425629850) (lf 801718802756026382) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 10671480971) (lf 3211569) (lf 10671480971) (lf 10671480971)) (node (lf 1062952877965000844) (lf 9371810759746200797200) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 99135164195684672269221896) (lf 123157516910646) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906709733) (lf 91270202982438) (lf 15906709733) (lf 15906709733))) (node (node (lf 954846693886673028) (lf 3375457) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 64325255864371) (lf 9371954879332323426328) (lf 64325255864371) (lf 64325255864371)) (node (lf 100949364644900102929465358) (lf 123159127523406) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 200118431989860) (lf 8560081975002093977638) (lf 200118431989860) (lf 200118431989860)))) (node (node (node (lf 4630585349) (lf 136905574121688) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454623) (lf 1335324) (lf 123708011454623) (lf 123708011454623)) (node (lf 138001260109995) (lf 7379562407478526738462) (lf 138001260109995) (lf 138001260109995)) (node (lf 1630359) (lf 8560136001704948105224) (lf 1630359) (lf 1630359))) (node (node (lf 7379454317793767399556) (lf 3195149) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 92919941079177) (lf 1008922877850550356) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691323553) (lf 1144016568389681204) (lf 106115691323553) (lf 106115691323553)) (node (lf 1040479) (lf 882793497827508244) (lf 1040479) (lf 1040479))) (node (node (lf 44533509398537) (lf 3391803) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819193999) (lf 7084261376612771282968) (lf 12819193999) (lf 12819193999)) (node (lf 8560226109437932765320) (lf 8265060181606887161914) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 6912794663) (lf 129753110380600) (lf 6912794663) (lf 6912794663))) (node (node (lf 12282159251) (lf 3342701) (lf 12282159251) (lf 12282159251)) (node (lf 64324987297813) (lf 1144006672784883740) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412361) (lf 76971384438796) (lf 53331750412361) (lf 53331750412361)) (node (lf 1648378493627318350) (lf 7231970447087142141994) (lf 1648378493627318350) (lf 1648378493627318350)))) (node (node (node (lf 13221798021) (lf 16443613405) (lf 13221798021) (lf 13221798021)) (node (lf 1368227) (lf 100066497314868) (lf 1368227) (lf 1368227)) (node (lf 12953559227) (lf 9150593953745941037086) (lf 12953559227) (lf 12953559227)) (node (lf 16711885013) (lf 846764700271607820) (lf 16711885013) (lf 16711885013))) (node (node (lf 1155085) (lf 3408153) (lf 1155085) (lf 1155085)) (node (lf 1342130966965346338) (lf 17046683715) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 46734412128261) (lf 1008922871206674484) (lf 46734412128261) (lf 46734412128261)) (node (lf 876645) (lf 792714902036152340) (lf 876645) (lf 876645))) (node (node (lf 114909770817677) (lf 3342661) (lf 114909770817677) (lf 114909770817677)) (node (lf 167129056083984) (lf 1116976278525083672) (lf 167129056083984) (lf 167129056083984)) (node (lf 44535388872717) (lf 7822320312737077985344) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282196222757367775272) (lf 9002776810074652622884) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 88520954912905) (lf 3416479) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642841239) (lf 918839882200645660) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085524113) (lf 950362887279837232) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846315699) (lf 8560136023695180660784) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 13356032135) (lf 115457101795695841518534718) (lf 13356032135) (lf 13356032135)) (node (lf 10847144912192639614982) (lf 12215148598) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115691405471) (lf 102265856147496) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007643) (lf 7231970430594467725324) (lf 1007643) (lf 1007643))) (node (node (lf 13758505101) (lf 3178789) (lf 13758505101) (lf 13758505101)) (node (lf 12684976269) (lf 92368640737296) (lf 12684976269) (lf 12684976269)) (node (lf 5302198343) (lf 7379562420672666271798) (lf 5302198343) (lf 5302198343)) (node (lf 1925315) (lf 8560136008302017871892) (lf 1925315) (lf 1925315))) (node (node (lf 12013707411) (lf 3375445) (lf 12013707411) (lf 12013707411)) (node (lf 30240126951443) (lf 7822284261949826400280) (lf 30240126951443) (lf 30240126951443)) (node (lf 130306155323533) (lf 112163608428616) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742763) (lf 855774093315080228) (lf 7315742763) (lf 7315742763))) (node (node (lf 12550660251) (lf 10939924496) (lf 12550660251) (lf 12550660251)) (node (lf 66524816023607) (lf 1117009263874179100) (lf 66524816023607) (lf 66524816023607)) (node (lf 102762089264516544363790356) (lf 7010429355525432049672) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 9003074055346641010738) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1204359) (lf 8121131113) (lf 8707800054874742849596) (lf 1204359)) (node (lf 105014166282383) (lf 100066497314844) (lf 105014166282383) (lf 105014166282383)) (node (lf 67624059232307) (lf 7084369466302363254814) (lf 67624059232307) (lf 67624059232307)) (node (lf 1777875) (lf 792708304966385672) (lf 1777875) (lf 1777875))) (node (node (lf 92918464454789) (lf 3318163) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112241161) (lf 12886237248) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738356260921) (lf 9372062974519473537064) (lf 35738356260921) (lf 35738356260921)) (node (lf 6510321693) (lf 7010609502809062080526) (lf 6510321693) (lf 6510321693))) (node (node (lf 13892837519) (lf 3162419) (lf 13892837519) (lf 13892837519)) (node (lf 12819243179) (lf 113259361976336) (lf 12819243179) (lf 12819243179)) (node (lf 128107132035271) (lf 139650191573046) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443613413) (lf 96767761121328) (lf 16443613413) (lf 16443613413))) (node (node (lf 1677910035) (lf 3539297) (lf 1677910035) (lf 1677910035)) (node (lf 29140480991253) (lf 756691601501437980) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405666967695) (lf 123159530176596) (lf 131405666967695) (lf 131405666967695)) (node (lf 200118431940684) (lf 7010609516003201613862) (lf 200118431940684) (lf 200118431940684)))) (node (node (node (lf 2483200005) (lf 2089211) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454609) (lf 864780749256523806) (lf 123708011454609) (lf 123708011454609)) (node (lf 9224227824150619963546) (lf 105563719991326) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288981) (lf 7674728314962298044424) (lf 6510288981) (lf 6510288981))) (node (node (lf 5033271307) (lf 3162383) (lf 5033271307) (lf 5033271307)) (node (lf 128104447402121) (lf 15033720928) (lf 128104447402121) (lf 128104447402121)) (node (lf 869299194305052832) (lf 1008911876090232884) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 2089183) (lf 6493992585651732906004) (lf 2089183) (lf 2089183))) (node (node (lf 10035389090457605734408) (lf 3244349) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16040583335) (lf 9150296712871999160344) (lf 16040583335) (lf 16040583335)) (node (lf 1663051) (lf 113262180548666) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 936852087324147772) (lf 15638257831) (lf 15638257831))) (node (node (lf 6715326495144419672198) (lf 3482023) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93091568025198314593222676) (lf 136347495333916) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 44535388905489) (lf 14161281080) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773452495) (lf 8781496949281563050026) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 2617319431) (lf 137455329968348) (lf 2617319431) (lf 2617319431)) (node (lf 10773132748219717271556) (lf 116561319460916) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 35738356244535) (lf 864783491727261736) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272217) (lf 747674507715854348) (lf 15101272217) (lf 15101272217))) (node (node (lf 15944059559941) (lf 3375389) (lf 15944059559941) (lf 15944059559941)) (node (lf 1400971) (lf 7822104113566684741648) (lf 1400971) (lf 1400971)) (node (lf 117111747322053) (lf 15033172020) (lf 117111747322053) (lf 117111747322053)) (node (lf 942115) (lf 6936777493816350752788) (lf 942115) (lf 942115))) (node (node (lf 114910844690577) (lf 3457353) (lf 114910844690577) (lf 114910844690577)) (node (lf 1450153) (lf 100065759117336) (lf 1450153) (lf 1450153)) (node (lf 100344237589254090412032012) (lf 112163071557696) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108608430249) (lf 8560081973902582349860) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 972865490711134356) (lf 3539327) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 855784546461073558) (lf 12885426204) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1008921229322158224) (lf 1098994319501459506) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 64328208916533) (lf 846774590507515954) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 40133315338247) (lf 1148555359906676926) (lf 40133315338247) (lf 40133315338247)) (node (lf 127005875314855) (lf 878307492936286266) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200686117047) (lf 7822284270745919422504) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810635) (lf 8781496932788888633356) (lf 1810635) (lf 1810635))) (node (node (lf 43431850270727) (lf 3309861) (lf 43431850270727) (lf 43431850270727)) (node (lf 11879620749) (lf 6863008529720864587792) (lf 11879620749) (lf 11879620749)) (node (lf 15503843527) (lf 105565330604086) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 7231979442191768993812) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1220629) (lf 3490133) (lf 1220629) (lf 1220629)) (node (lf 102816619585683) (lf 7822320290746845429784) (lf 102816619585683) (lf 102816619585683)) (node (lf 8707854109071898132676) (lf 123158724870216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7181262891) (lf 7010609514903689986084) (lf 7181262891) (lf 7181262891))) (node (node (lf 33537050976269) (lf 878288798956634136) (lf 33537050976269) (lf 33537050976269)) (node (lf 35737953542185) (lf 1144037459110920220) (lf 35737953542185) (lf 35737953542185)) (node (lf 134705007206549) (lf 846764700003172360) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523800631) (lf 1044938474622779448) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1597579) (lf 113643491687329514818043960) (lf 8781695117560772362300) (lf 1597579)) (node (lf 8191210140627843104910) (lf 107215269134364) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 94905178124558541550665754) (lf 9371765731446508404766) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777815) (lf 7674647250169005228040) (lf 1777815) (lf 1777815))) (node (node (lf 110511187435657) (lf 3424519) (lf 110511187435657) (lf 110511187435657)) (node (lf 31338833158153) (lf 13423370312) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362592313) (lf 12214255668) (lf 4362592313) (lf 4362592313)) (node (lf 15101305045) (lf 8707709957593427836942) (lf 15101305045) (lf 15101305045))) (node (node (lf 26939175854093) (lf 3506485) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879637135) (lf 139647641436176) (lf 11879637135) (lf 11879637135)) (node (lf 114912455598217) (lf 8265006138411358617658) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 97867272749106) (lf 16443547813) (lf 16443547813))) (node (node (lf 2080563219) (lf 3211625) (lf 2080563219) (lf 2080563219)) (node (lf 33538930286613) (lf 1008893184392282140) (lf 33538930286613) (lf 33538930286613)) (node (lf 8191291231262545068174) (lf 139652204838996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906676941) (lf 8707709970787567370278) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 10000343173) (lf 17114816755) (lf 10000343173) (lf 10000343173)) (node (lf 1008911880453079184) (lf 954870333990141982) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 35738222026805) (lf 9150485867354883948574) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510288969) (lf 9002947931467330224136) (lf 6510288969) (lf 6510288969))) (node (node (lf 9597722763) (lf 3408145) (lf 9597722763) (lf 9597722763)) (node (lf 792726454291169416) (lf 1144037461594194016) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1614019) (lf 1008916274136809524) (lf 1614019) (lf 1614019)) (node (lf 123709890896033) (lf 7010501419716539875348) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 88520417992841) (lf 3440961) (lf 88520417992841) (lf 88520417992841)) (node (lf 1071961176731369638) (lf 7822176175558769311768) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 15772262603) (lf 9371900854828492554298) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 6494001601647080685604) (lf 16577781927) (lf 16577781927))) (node (node (lf 10330428896601853558792) (lf 3211639) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638441930791) (lf 12214255644) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085573325) (lf 122606552809508) (lf 123709085573325) (lf 123709085573325)) (node (lf 1144045712696983758) (lf 846773490995888176) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 9597689991) (lf 1126034063100707004) (lf 9597689991) (lf 9597689991)) (node (lf 11342749829) (lf 1597492) (lf 11342749829) (lf 11342749829)) (node (lf 69823350956087) (lf 11274715176) (lf 69823350956087) (lf 69823350956087)) (node (lf 761939) (lf 8560081960708442816524) (lf 761939) (lf 761939))) (node (node (lf 9887797112474236461066) (lf 3490077) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 15772115115) (lf 864770297587531792) (lf 15772115115) (lf 15772115115)) (node (lf 117111478853765) (lf 17046683700) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 855765297222058004) (lf 1990885) (lf 1990885))) (node (node (lf 7674638256168252850316) (lf 3440973) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879653521) (lf 7527109335172172431384) (lf 11879653521) (lf 11879653521)) (node (lf 114912724082885) (lf 9371873836529263165504) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835670185) (lf 7010564478907416199204) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1269787) (lf 89619861569552) (lf 1269787) (lf 1269787)) (node (lf 1107989974220062870) (lf 1117002666804314140) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 679955) (lf 1044957721713770556) (lf 679955) (lf 679955)) (node (lf 16712114419) (lf 1098976173398360114) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 40134926016521) (lf 8523817025) (lf 40134926016521) (lf 40134926016521)) (node (lf 127005875298439) (lf 1008913531397734458) (lf 127005875298439) (lf 127005875298439)) (node (lf 12819325111) (lf 9371810772940340330536) (lf 12819325111) (lf 12819325111)) (node (lf 2056415) (lf 936836692953399310) (lf 2056415) (lf 2056415))) (node (node (lf 87420906365067) (lf 3227943) (lf 87420906365067) (lf 87420906365067)) (node (lf 15906250893) (lf 7084387473004291375120) (lf 15906250893) (lf 15906250893)) (node (lf 1646665) (lf 9150485880549023481910) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 747687708834709540) (lf 7047258181) (lf 7047258181))) (node (node (lf 29139004465157) (lf 3424599) (lf 29139004465157) (lf 29139004465157)) (node (lf 837769598262853778) (lf 9150503878454858579992) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8707854109071898083468) (lf 113263388508236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 8707709969688055742500) (lf 15906726059) (lf 15906726059))) (node (node (lf 10478164998020038606860) (lf 878307490654584856) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 66524279119913) (lf 756691602306826270) (lf 66524279119913) (lf 66524279119913)) (node (lf 9003002018649834406036) (lf 6567779555349635563528) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130791) (lf 1098982770468175928) (lf 16712130791) (lf 16712130791)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 17114783927) (lf 8707718990081450033212) (lf 77978150488493595035746308)) (node (lf 10551960982613777399830) (lf 10939990040) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 66524279021593) (lf 864777994169122846) (lf 66524279021593) (lf 66524279021593)) (node (lf 729111) (lf 6494001586253917896712) (lf 729111) (lf 729111))) (node (node (lf 79791760605869320014209030) (lf 3162371) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 1116994973108994106) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200551866527) (lf 116559507521576) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056395) (lf 8560036925811680657422) (lf 2056395) (lf 2056395))) (node (node (lf 10671497359) (lf 3244331) (lf 10671497359) (lf 10671497359)) (node (lf 846773498378748044) (lf 8265006115321614434320) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 57729259970569) (lf 116560447045686) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 936838893184614436) (lf 7852564549) (lf 7852564549))) (node (node (lf 83572884127876) (lf 3440987) (lf 83572884127876) (lf 83572884127876)) (node (lf 33538930286643) (lf 9371900836136794882072) (lf 33538930286643) (lf 33538930286643)) (node (lf 61028197523471) (lf 139651667968076) (lf 61028197523471) (lf 61028197523471)) (node (lf 9224444023324234301610) (lf 6936741474914936373286) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 872488965) (lf 136905708437720) (lf 872488965) (lf 872488965)) (node (lf 123705863954585) (lf 116559171977244) (lf 123705863954585) (lf 123705863954585)) (node (lf 138001394393267) (lf 102265185058846) (lf 138001394393267) (lf 138001394393267)) (node (lf 2023647) (lf 7010609499510527197192) (lf 2023647) (lf 2023647))) (node (node (lf 7379454313395251101828) (lf 3293449) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727649128457) (lf 954876381639639118) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362543153) (lf 1008908577555300404) (lf 4362543153) (lf 4362543153)) (node (lf 1810637) (lf 87970862792724) (lf 1810637) (lf 1810637))) (node (node (lf 26939175837705) (lf 3506487) (lf 26939175837705) (lf 26939175837705)) (node (lf 12819194023) (lf 1116976278524887064) (lf 12819194023) (lf 12819194023)) (node (lf 128107668906121) (lf 8265042167208377647162) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986864231) (lf 107762877497400) (lf 7986864231) (lf 7986864231))) (node (node (lf 10268893319) (lf 3195245) (lf 10268893319) (lf 10268893319)) (node (lf 33538661720085) (lf 1008898681950502940) (lf 33538661720085) (lf 33538661720085)) (node (lf 44535523156041) (lf 116009215262728) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438324303) (lf 9002812842170206535722) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 13221601413) (lf 16846332141) (lf 13221601413) (lf 13221601413)) (node (lf 352291) (lf 819747502097350696) (lf 352291) (lf 352291)) (node (lf 1423172670715281460) (lf 116558836432926) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 8120901657) (lf 7674512144379207122956) (lf 8120901657) (lf 8120901657))) (node (node (lf 13624270987) (lf 3424531) (lf 13624270987) (lf 13624270987)) (node (lf 1400875) (lf 16644595832) (lf 1400875) (lf 1400875)) (node (lf 42336097181701) (lf 1144026463994478644) (lf 42336097181701) (lf 42336097181701)) (node (lf 1013431976714698912) (lf 765693304271880212) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 97316510998665) (lf 3227973) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737416572945) (lf 954846689523826712) (lf 35737416572945) (lf 35737416572945)) (node (lf 1679437) (lf 139650460008506) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 6567806592340562624548) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10330573028832560971784) (lf 3187075) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 93696104730989123407855638) (lf 1116994970222805020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556937) (lf 1098994318561935396) (lf 123709085556937) (lf 123709085556937)) (node (lf 16846332147) (lf 7010609521500759752752) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 11208351879) (lf 8523800639) (lf 11208351879) (lf 11208351879)) (node (lf 10846928731713944436742) (lf 878307492667850806) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 69823216672799) (lf 100066832859176) (lf 69823216672799) (lf 69823216672799)) (node (lf 679963) (lf 936825693676175372) (lf 679963) (lf 679963))) (node (node (lf 13758472331) (lf 3473695) (lf 13758472331) (lf 13758472331)) (node (lf 12684976293) (lf 86871082516496) (lf 12684976293) (lf 12684976293)) (node (lf 8412670170696942895236) (lf 102266795671606) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 7010609506107596963860) (lf 1892547) (lf 1892547))) (node (node (lf 82814444134824463330082835) (lf 3440975) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106114751733905) (lf 9371783742546483036184) (lf 106114751733905) (lf 106114751733905)) (node (lf 130306155323589) (lf 9150593972437638709312) (lf 130306155323589) (lf 130306155323589)) (node (lf 1117020815994978472) (lf 8781451909986754379812) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 3959676955) (lf 864780748316999696) (lf 3959676955) (lf 3959676955)) (node (lf 66524279136309) (lf 1117005965339246620) (lf 66524279136309) (lf 66524279136309)) (node (lf 1744981) (lf 7674485120582419595272) (lf 1744981) (lf 1744981)) (node (lf 136905641205973) (lf 9002866889763781591090) (lf 136905641205973) (lf 136905641205973))))) (node (node (node (node (lf 1335429) (lf 66528440393785) (lf 8707746011679214305340) (lf 1335429)) (node (lf 88521357615247) (lf 107213658325020) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638710399019) (lf 1116979577059967006) (lf 34638710399019) (lf 34638710399019)) (node (lf 581655) (lf 8560036922513145774088) (lf 581655) (lf 581655))) (node (node (lf 110510650499207) (lf 3227907) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727649128487) (lf 918841539252813888) (lf 57727649128487) (lf 57727649128487)) (node (lf 17114325151) (lf 9371954888128416448552) (lf 17114325151) (lf 17114325151)) (node (lf 1810525) (lf 6936777490517815869454) (lf 1810525) (lf 1810525))) (node (node (lf 113810124955787) (lf 3244337) (lf 113810124955787) (lf 113810124955787)) (node (lf 1062952877562298508) (lf 7822320286348798918672) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 99135754527527676485877768) (lf 9150593966940080570422) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443580645) (lf 846768000148668454) (lf 16443580645) (lf 16443580645))) (node (node (lf 116558232961156) (lf 3408225) (lf 116558232961156) (lf 116558232961156)) (node (lf 33538661834789) (lf 136349643374616) (lf 33538661834789) (lf 33538661834789)) (node (lf 100949364644900102929432590) (lf 136353267253326) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1639370194860933196) (lf 9002812839971183280166) (lf 1639370194860933196) (lf 1639370194860933196)))) (node (node (node (lf 1409392645) (lf 2056315) (lf 1409392645) (lf 1409392645)) (node (lf 106113677861009) (lf 1597468) (lf 106113677861009) (lf 106113677861009)) (node (lf 7010609527555859234970) (lf 7527136360068471586846) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023575) (lf 8707709954294892953608) (lf 2023575) (lf 2023575))) (node (node (lf 1138699) (lf 3244301) (lf 1138699) (lf 1138699)) (node (lf 128104447402149) (lf 14228414548) (lf 128104447402149) (lf 128104447402149)) (node (lf 869299194305052832) (lf 900825483422728244) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 778271) (lf 1044923084413141012) (lf 778271) (lf 778271))) (node (node (lf 10035244958226898321416) (lf 3440955) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16040583339) (lf 7822131139562495524888) (lf 16040583339) (lf 16040583339)) (node (lf 8560262138234951729288) (lf 112162668904506) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040927463) (lf 134151156957240) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671546503) (lf 3211631) (lf 10671546503) (lf 10671546503)) (node (lf 93089501971846011145191444) (lf 105557411659804) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535523123217) (lf 122606285078542) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203773485263) (lf 7674692304856976687146) (lf 140203773485263) (lf 140203773485263)))) (node (node (node (lf 7231862348606289805445) (lf 16443613373) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400995) (lf 105564055535668) (lf 1400995) (lf 1400995)) (node (lf 1548475) (lf 136350046027806) (lf 1548475) (lf 1548475)) (node (lf 14564368537) (lf 6567779557548658819084) (lf 14564368537) (lf 14564368537))) (node (node (lf 15944059559947) (lf 3424537) (lf 15944059559947) (lf 15944059559947)) (node (lf 1342130965958639626) (lf 17047249022) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 97926681079912863791333380) (lf 14227767348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942181) (lf 6936768486617095995412) (lf 942181) (lf 942181))) (node (node (lf 97317584773257) (lf 3375433) (lf 97317584773257) (lf 97317584773257)) (node (lf 167130062790672) (lf 1143997876691959832) (lf 167130062790672) (lf 167130062790672)) (node (lf 59928820162573) (lf 109964048269376) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282196222757233557544) (lf 6567833613938326896676) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 119307817394313) (lf 3359103) (lf 119307817394313) (lf 119307817394313)) (node (lf 135802505322675) (lf 927847081589604380) (lf 135802505322675) (lf 135802505322675)) (node (lf 1008921229322191048) (lf 1004406082808283184) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9224480056519836713138) (lf 8707709976285125509168) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 7305658333200028598407) (lf 140204310388927) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12282306727) (lf 12214362166) (lf 12282306727) (lf 12282306727)) (node (lf 140200686117051) (lf 9371783751342576058408) (lf 140200686117051) (lf 140200686117051)) (node (lf 104576584825608356753915930) (lf 7674692288364302270476) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 918813498284261508) (lf 3195173) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 15906349227) (lf 864770297587728400) (lf 15906349227) (lf 15906349227)) (node (lf 13893181639) (lf 7527136373262611120182) (lf 13893181639) (lf 13893181639)) (node (lf 1925283) (lf 8707709960891962720276) (lf 1925283) (lf 1925283))) (node (node (lf 12013723795) (lf 3391829) (lf 12013723795) (lf 12013723795)) (node (lf 32439150206995) (lf 8265006119719660945432) (lf 32439150206995) (lf 32439150206995)) (node (lf 130306960629957) (lf 9150503904843137646664) (lf 130306960629957) (lf 130306960629957)) (node (lf 8255299691) (lf 936838887815708708) (lf 8255299691) (lf 8255299691))) (node (node (lf 12550627475) (lf 13087408144) (lf 12550627475) (lf 12550627475)) (node (lf 31339772715033) (lf 1144030862041055260) (lf 31339772715033) (lf 31339772715033)) (node (lf 102762974726248130400632852) (lf 7674512142180183867400) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523817079) (lf 855787287454646328) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 1597575) (lf 8121131065) (lf 8781587031169715273788) (lf 1597575)) (node (lf 105014032031887) (lf 107214597963804) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576115755) (lf 7822239229252087496734) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827033) (lf 6936768480020026228744) (lf 1827033) (lf 1827033))) (node (node (lf 92919001325701) (lf 3326211) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339370061861) (lf 12885450816) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356260913) (lf 837769590141796404) (lf 35738356260913) (lf 35738356260913)) (node (lf 6241820749) (lf 7231970431693979353102) (lf 6241820749) (lf 6241820749))) (node (node (lf 7600770206283894702214) (lf 3227955) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879669903) (lf 116557896908816) (lf 11879669903) (lf 11879669903)) (node (lf 114912455614601) (lf 7379562422871689527354) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676933) (lf 846773497706807344) (lf 15906676933) (lf 15906676933))) (node (node (lf 2080579607) (lf 3162467) (lf 2080579607) (lf 2080579607)) (node (lf 64324987412517) (lf 864777994168942620) (lf 64324987412517) (lf 64324987412517)) (node (lf 131405532717199) (lf 9150593983432754987092) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906726093) (lf 7231970444888118886438) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 4630683653) (lf 2056435) (lf 4630683653) (lf 4630683653)) (node (lf 864779649745617040) (lf 878307491057238046) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 9224218816401005428890) (lf 9150449838557864919070) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5973385289) (lf 8560226073697495678984) (lf 5973385289) (lf 5973385289))) (node (node (lf 1812062219) (lf 3244303) (lf 1812062219) (lf 1812062219)) (node (lf 128104984289445) (lf 15033983072) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115624206496) (lf 12885426228) (lf 106115624206496) (lf 106115624206496)) (node (lf 1826975) (lf 6567779561946705330196) (lf 1826975) (lf 1826975))) (node (node (lf 79724190736521) (lf 3350935) (lf 79724190736521) (lf 79724190736521)) (node (lf 16040386703) (lf 9371657641756916432920) (lf 16040386703) (lf 16040386703)) (node (lf 5302231115) (lf 8265096210403906191418) (lf 5302231115) (lf 5302231115)) (node (lf 16577847527) (lf 1044938478381236284) (lf 16577847527) (lf 16577847527))) (node (node (lf 1253401) (lf 3178869) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 139646432870428) (lf 1499191) (lf 1499191)) (node (lf 53331750395921) (lf 1004399484933111844) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718439) (lf 801737494453698608) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 2617368583) (lf 137455329968316) (lf 2617368583) (lf 2617368583)) (node (lf 10773348927599102173218) (lf 123156241842228) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 35738356244511) (lf 918826688061014056) (lf 35738356244511) (lf 35738356244511)) (node (lf 16711885001) (lf 6936723446222775697420) (lf 16711885001) (lf 16711885001))) (node (node (lf 42333143965709) (lf 3391773) (lf 42333143965709) (lf 42333143965709)) (node (lf 1925291) (lf 83572547584016) (lf 1925291) (lf 1925291)) (node (lf 125907840344261) (lf 1117015860944044084) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 7010564470111323176980) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 6493974569610265067656) (lf 3539273) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1581233) (lf 9150404799263056248856) (lf 1581233) (lf 1581233)) (node (lf 100344827885064449117683724) (lf 9150503900445091135552) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835899593) (lf 9002803831672416895012) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 972861642219094152) (lf 3277185) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1107989974220161190) (lf 1116998268757737500) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1008921229187940496) (lf 122608297689144) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13724918087124272316468) (lf 855781789896474674) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 13745036271621) (lf 1148553160883421374) (lf 13745036271621) (lf 13745036271621)) (node (lf 12282290311) (lf 900827140340645946) (lf 12282290311) (lf 12282290311)) (node (lf 12953575583) (lf 8265006128515753967656) (lf 12953575583) (lf 12953575583)) (node (lf 2056413) (lf 9002857861673805905932) (lf 2056413) (lf 2056413))) (node (node (lf 43432789811215) (lf 3326245) (lf 43432789811215) (lf 43432789811215)) (node (lf 15906250917) (lf 7084369458605781860368) (lf 15906250917) (lf 15906250917)) (node (lf 13893165191) (lf 9150449851752004452406) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 9002866873271107174420) (lf 1876069) (lf 1876069))) (node (node (lf 29139004497941) (lf 3539285) (lf 29139004497941) (lf 29139004497941)) (node (lf 133603213631667) (lf 8265042148516679974936) (lf 133603213631667) (lf 133603213631667)) (node (lf 8117504253868195217548) (lf 136352864600136) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 7231970443788607258660) (lf 16040960235) (lf 16040960235))) (node (node (lf 10478020865789331144716) (lf 107212584681496) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35737953542169) (lf 16643981340) (lf 35737953542169) (lf 35737953542169)) (node (lf 134704470204565) (lf 936836692550746120) (lf 134704470204565) (lf 134704470204565)) (node (lf 113039213253971786519593014) (lf 1062952873400696888) (lf 113039213253971786519593014) (lf 113039213253971786519593014))))) (node (node (node (node (lf 1335443) (lf 136905775554793) (lf 8781713131959281877052) (lf 1335443)) (node (lf 8191210140627843072142) (lf 109964249595932) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 94905178124558541550600218) (lf 7084387480700872769566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728711) (lf 9002812823478508863496) (lf 1728711) (lf 1728711))) (node (node (lf 110512261177481) (lf 3457287) (lf 110512261177481) (lf 110512261177481)) (node (lf 57728185999397) (lf 954875282128011340) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362592305) (lf 1116992771199516724) (lf 4362592305) (lf 4362592305)) (node (lf 15101305037) (lf 8781496933888400261134) (lf 15101305037) (lf 15101305037))) (node (node (lf 44531361898509) (lf 3522869) (lf 44531361898509) (lf 44531361898509)) (node (lf 16040468647) (lf 9372062961325334003728) (lf 16040468647) (lf 16040468647)) (node (lf 128107668906181) (lf 105565599039546) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 936846589766008882) (lf 15369543845) (lf 15369543845))) (node (node (lf 2080563207) (lf 3228009) (lf 2080563207) (lf 2080563207)) (node (lf 64325524332597) (lf 10603446300) (lf 64325524332597) (lf 64325524332597)) (node (lf 8781650092566125297806) (lf 9372062998708729348180) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941733) (lf 8781496947082539794470) (lf 1941733) (lf 1941733)))) (node (node (node (lf 11074084997) (lf 17114816747) (lf 11074084997) (lf 11074084997)) (node (lf 8265006124671624741008) (lf 1008913529518686238) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738222026781) (lf 112160789856286) (lf 35738222026781) (lf 35738222026781)) (node (lf 8120967257) (lf 6936615359831718608908) (lf 8120967257) (lf 8120967257))) (node (node (lf 10403029131) (lf 3440913) (lf 10403029131) (lf 10403029131)) (node (lf 1044931881915957412) (lf 1144037463741677664) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1630403) (lf 13422362676) (lf 1630403) (lf 1630403)) (node (lf 123709622460577) (lf 7674584206371291693076) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 97316511015049) (lf 3506497) (lf 97316511015049) (lf 97316511015049)) (node (lf 1071953479747289230) (lf 92369177608216) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 13758980235) (lf 123157785346106) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 6567788577942053109796) (lf 15503777959) (lf 15503777959))) (node (node (lf 10330573011789929414664) (lf 3252619) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339772698647) (lf 1116992771199516700) (lf 31339772698647) (lf 31339772698647)) (node (lf 114912858316945) (lf 950362886474530852) (lf 114912858316945) (lf 114912858316945)) (node (lf 1990771) (lf 1044931877552980016) (lf 1990771) (lf 1990771)))) (node (node (node (lf 10134560903) (lf 134156258083004) (lf 10134560903) (lf 10134560903)) (node (lf 15369314469) (lf 136350381572148) (lf 15369314469) (lf 15369314469)) (node (lf 69823350956063) (lf 1116985074618105896) (lf 69823350956063) (lf 69823350956063)) (node (lf 761931) (lf 801717703244398604) (lf 761931) (lf 761931))) (node (node (lf 9887797112474035109892) (lf 3522845) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11879669925) (lf 900799095143366672) (lf 11879669925) (lf 11879669925)) (node (lf 125908377247941) (lf 1144050653250650164) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 882786895388934164) (lf 1876163) (lf 1876163))) (node (node (lf 7674638256168252850312) (lf 3457357) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12953460881) (lf 7822257240352062128152) (lf 12953460881) (lf 12953460881)) (node (lf 130306155323595) (lf 8265096213702441074752) (lf 130306155323595) (lf 130306155323595)) (node (lf 1117020816129425608) (lf 7231925407792333471780) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2080612379) (lf 107212047613968) (lf 2080612379) (lf 2080612379)) (node (lf 9076653868811560468630) (lf 1008918473160097820) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1745107) (lf 630578718380752904) (lf 1745107) (lf 1745107)) (node (lf 136905641320661) (lf 7231970451485188653106) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 40134926082057) (lf 8523620417) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322021408760414342) (lf 12482723875) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 105015911309471) (lf 7822320299542938452008) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826971) (lf 6567779558648170446862) (lf 1826971) (lf 1826971))) (node (node (lf 9731956875) (lf 3309863) (lf 9731956875) (lf 9731956875)) (node (lf 12684927117) (lf 102264245534736) (lf 12684927117) (lf 12684927117)) (node (lf 40136939708425) (lf 112162400469046) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 792723705108496420) (lf 7047258149) (lf 7047258149))) (node (node (lf 46732801187861) (lf 3473751) (lf 46732801187861) (lf 46732801187861)) (node (lf 1089973376620322978) (lf 113259898847256) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1695823) (lf 116561923440716) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 8781496945983028166692) (lf 16846282987) (lf 16846282987))) (node (node (lf 85837127663780156267462668) (lf 918841536568459288) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 66524279119897) (lf 7084306415907579953182) (lf 66524279119897) (lf 66524279119897)) (node (lf 9002984002601856041108) (lf 738665109437841416) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130743) (lf 1098992666072973368) (lf 16712130743) (lf 16712130743)))))))
set_option maxRecDepth 524288 in
private def p37081 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb6c709825f1c721db412382ff21ae378c71a80b30aa21c0c85f42db861a0114130425f9c261c7412583011c56097c20584131c3a428c006826084bf0c0c6f183011c56384c123871d00a20bcc70c824b04c201246f784a508890146125825f00a2102c16d85f504c200344588e3d112a428c17583011c3a384c2098e2a91630b6c12585f504c201246f780451bc6009486b8e350976097c38383ab1c560b9c1808e131c7243040598551059e22ac84d45f58e3a38f44588de305fe17d2458c2db0e3222c47098e3921821bdc86b8e3504be22660598551217d0b6e71189ad1c3a097c028840b04960b6c71c83011c560e741cf8def1c7a10b60b690a285b710b470989ad1c3a0b6c71582ff1bc602cc3b6825f05e622624d6c25f085a014470984131c560bfc6f180b3060238e471182f3135942fe3c789a52173222448182ce935b384c3b68899a1720b3a216c2e71c560b6c8688e1c885722644d642db85b605b485f42db84be0144205824b218509f64e388f884bf092c12382491c26387486c8e2304be0b9c715839d073e37bc71e816d21461f2416c82db085210b4215827ca1b3091c70982eb116322544588e3c80a3014412590d90e32098418080491c5642fe85f8deea1b3014444a8e3d1162384c71c8701208a269444489032179435e125804d0e3e0982869c701219f15443c950c1912a38f471c876d1c2622c617385f4912b38e4125871d04c20094022804d0092378c71a8def112a1db486048959c721c0c2a884bb0f1e26a44d58891112a251c45884d302fe037c05990c080a30bcc70c828100a23874711838707160e348678e2b1bde38f4709825d05fe0c0485e8de31c72240c482876d1112223448589a511f6434c1a5878f07c21b2c37c82691c6e0abc70650d58a8e26943c748fd912223f2869c5470aa241e471a50d19c46433e1c390cd85ce38aa2ccc4bf00d2166439c84fa8beb17d471550c58eda0b32028c0511c4542ee1e58e2a8ef31de43bd868c80a3431470982f3217a240c444890b00a20a0470c90bb1c56108486650bb85020bcc70c83cb89420d2a028d0c51c2642ec6f7816d0496428c71e8e23073e38ac17f83011bc638e4059876d05a2240c4828889111a242c47d8e2302da092c1c187cd0de20df4024828105e6386402883cb219b38cc865c49b069501461db8da91b563834133805100ae008c6f380c7018a1a34352818ea18b42ec6f7816d04960b9c71590c52187428c86150c585ce38ac12f8429085a10ac16c82db218a1f2486150c98696431e47c89c712154316715827d218738f42fac39f1c4509f6125902702da01246d48dab04fa130434685f5031d09f637a802304fa1bd4011880903660f7285dd0bb2183384c1738e2b217f0e7471150bba176388a85ed0b7059a378c3b683031c7142ee179839d1c560bfc1808de31c7202cc3b682d12173240c444890b05023864253834aa16f02cc16550b591f642ce4e58904926724cc22350b1909e38e2222c1f501661114499c2cb115624ca857c3211bcd42b625e804d0e3e139284ec4bd009a1c7c27348ab938e240a2bec6a70af90bce12582f705e60bd416f8e391c56378c70988ab213a38d438f835504c142ae4c588b0a1531a942fe50a7915e42964df8946a13b0bd46f1803305ee38e42a8870309760bcc71582df1c2622ac059876d048e092c1aa82610dba1c7471e8793134a26a444488911206251c16884d30816104c2f48e1d213a37ba455c0b30eda091c125800d004a01340248e351bde12ec381855103ea037c45588af11122244481894705a2134c20584130bd2387471e90a38f920e0a850c9a9213f26fc478509d82da0e0a84dc8ab128a037c0bf84d2a1331a7432486c2a12f091c02b826aa12b274447050938e221d7a848c71710a9423e30988e5138a25f2846c7c90fd52c56847908d1626169c58a508f962235b42d58d70a11b16d42d78d7ca1170154392826aa1130b0c15e87130ebd421e065868c92ab26d44aa50858d6219442e686c28ecf005c004871b09cd1d963b386d90ec9420e35885df0c9218c2702c28f05063812840c6b10ca61b1282cc6b10b7a14ec2ce451f8d664162289c51f0a2618c283fd0770f7941f642288430de941ee82082210a6707ac011452d8a6618642965079897a17dc38d84e8a0ef1e043bf868ca0eb1504346877f0b4541ce32c81d6a0e319640ec506f931e1d3e4e6896e8e9b1d3c365874ca0db1a642f681f920d725c4834c9c511b1419e34a81f90d76419646b89cd131d418e29b8554a0c3150c2d1505f8ffa1fe441c86f4a0bb1acc277853b0b76167282dc83b05a6113c21a505989de168282bc4ef20ab1ac42e0859ca0a7210443a50518d62171c34f86c0a09f20ec42e504d9c0e38541498e1aa0970714824c8e113a2232a823c65b03b1274e474899313a510c60f284410839076e3c2868c83a3076c30e81d0885f10c4345842ea08b1db43c650438e461dcc3d65041835607a4110503f8e1e1d7a81ec7970f3a1bd281dc6af03be40ba81cc7990f3e1bd281bc1ed043540d61f0845520670dac1e3503186d610f41d9502f88b640b264fd02f193e33dc1f28cb8a05f2dcc5ab83e11699327e1fb83eb193d40b60d08206a0571a4c2db8554a05302fc061868ca04f05b41c0502584860962811c04301dd) (ReplayFast.packedGroup 6 0x23b2166c76d016642e417f426d881e0b3416586d1000a09b23c9c76d0f2524562798022912312ec2f484d0911b00541c246f788ae115460146cf80a2380c0128039006a38d46f785f702da063a274c71500a2380c0128039006a00c471a8def1bc612f42fb84e8888f090c38483a904ad105e3b5878c81b302c408e80d887a323c44df8935088d0ee648188f9059a0b2c368800504d50bfe05980511c0600c4719824311da0bfc16782cb0d9a1db420790251c7238ac17d89ae85ff241c448891705fe3834482888d11f623b40288e03006238cc0288e0304860ee481286cb04d20ef471143b980a2380c1428e2285ff23b40288e03006238cc12682ff1c6e1cd41dc8e1d07a2105c81286cf1c6a245471c86f705021f244cf49af9c320a5c711499f8e1a1d843b188210a5612fc81c49158976014470188ed0062409414089a5128a1db42a890d3099e38f427e870f0ec51b3e0288e030d9e38f471183a11bde05b402585f7031d1b3e02886cf1c051bde71e86cf8746388a20bc0511c061c14384870b1c7238f471a87c9097a40e21e8c735049a014470182431b5236ac12d82550dee1c2438582811c7a38d43b08763103e144c1e8806b04fd0ee647680511c0600c41218417115a096c36783710772388a456c0511c0622261c48e2285ff23b40288e0300621bfc812829f1c450bce036827e84bf012c83c405185e6386412f8281122a384c1238e2305fe38ac25080511c66103c16490bc905b0cdc6f3405185e6386412f80511c460bfc71584a1055e38dc48a8e13050220b46f183031c721db437c8898905b0bcc70c825f1c460bfc71584a1122a384c14080b30592014448a8e13048e0b3c3b983351c750bfe12f80511c462454709824705020bcc70c830105fe38e46f1876d01660b3c481888912160d2c1a6849b023a38cc1998de6904b209430d882c888b0b34164c2c91205104e48783cb937e267a0b1c1f103de008a028c9151c1a384c123825f0502388c0b180511c3a0eec13488fb111a241448a8e13048e42f485f8413016638ac17f8de280a3058c71189151c1a384c123825f0502014471983bd04d223ec4468905217a103c71582ff0602378c71c80b30eda0b3a164c88912160d2a132c24711f2240c1358005059d01460b18e23122a0bcc7068e13048e097c1408e1900a238ec3b9826504d209ac84b83b7000a379c1678903120a2224446890b135e432c24984a11c5637dc2108215092221843d54265922a384c71d8773048e097c14082f31c3223e447d8889111a242c48282cf0166378c17f90ba80a3097c0b182f31c4624547068e13048e0a040288e1904ca0edc13488fb111a241419c8de701720b3c3b68e3906020c0c7158de302b6128408e847115dd099648a8e13048e099485e83cb059243321e5c24b04be24541798e13048e099485e840b06fa05b46f78e2305023864167876d1c720c041818e2b1bc600bc25081f507960d2422280d88da7272c45643cb85e6386408e90c084cb097c0b189151c1a384c1408905111a23ec84b90c082c70bcc71189151c1a384c1238e190da21b4c1e583b70776099470e90cd1206241c44488911216223c86584a11c560bfc6518de302c605b40598007005e37ba866c9151c26091c12590bd059e102c059837f1bc61f2417f83030819432e12f82f305020d2c70c43cb84be38341798e23122a384c12382811c32432c00280b304ce378c47c82ff111238ac48583caa197097c706872b1c761b4448a8e13048e0a041678905111a23ec13380571bce0ce4719891505e6384c123825f05021b4416789031112242c71190cb1c31430e71d90c18672379a85fc9151c26091c85e82cf08261db471583011c71426e48388fd212d328e1798e0d00a23864125837d089610847198e2309360ef464c4887910e001a4dcc11d069124561798e191c460b9c71584a104be0a0448a8329065a3834719834b218e226a48ac2f31c320ba46f180511bce056c08e8af29163226c02b8e33116209aa445c88b000d234e122826904d60f0402b8e33065a379a458c72b065e38ea44dc245077a09a4133872b00ae38ec1988de690bf26fc4d44857a18e0d422b7c4bd09d315cc27445638ade158c34647db938e24522fac89b11a5097e12f8e22881b215c33b885e84bf097c71e840d0e0e435c71a406980d218c2206c5f50e32092c2068260889312f4274440d9162378c1798e19081a38ac250825f1c7a014402680491c6a37bc0fa85e9089224d444889b9102e1f6a4d6c06d0c6117d686b82f31c32103471584a104be38f471c85f51162378c028824b1c6a26b46f7804904c12bc64a489bb936226ea4d6c551006612ec38081f50bd2112426990a5126922c612580450bea098244cc78d0696225616d89a68beb01441798e190e2638dc1528c5c881b097c71e90d71c6a1c1c20687191c720bfc6f182e71c261db41238898881b097c71e90d71c6a1c1c25d824b04c20b9c17f8301004a01247098de31c7237bc12380b30eda15442f482cf09a6240c4e3894484bf097c866825f05d60ba420682d31bc638e402890d71c6a15f42a88ca2881b097c1748de305d638e438e805105e63864125840b21ae098471a857d001a15448518e1d081a38cc1968de702b604745784445915a0b6e4e5890c84bf1c74179824b04be)) (q (ReplayFast.packedGroup 6 0x8a1ebc17f0d321f4c4d743d587aa18bc1eb512f832e37ba896c8071c7544ae0d4864f03a9120635b8480a2531ac488d5127813a41c24e0c74f1381022e049808b0045449635a8835100e11d4439512383ce44861e3841d1247248c496c9cd1259447e2ec84c50bd524864e88920a23b0dac7eb511b8caa1b1288cc7b1222d25e64e889790c25445e40088050de917f632785fc9283250c4a04969936a25a288ac07b0389444e06b807b1bbd44460bc81c0a21f1ac444650338fe20f9c819510d86d610c2885c6b7090e40da884c3a5037d441e2f1868ca20b40a401151038ffe209a872c44d21c944061af84b0a1ff01ec0df50f98d6e43e287ec1e9004543ee31e85b90d7543e62369036a1ef042c82e50f5883a0da41ec499f8bbe267a475c94311d543ce34f85cb0d8543c604e8762a1df1a2c42c50ed91ca0f1c492c9c5124943ae4c890e9938a233a873c7fd0ff21bd2872c83b10b1438e30988cb13a225e2870c6b508f6086c34588729c67066c23090de91c338cc47050df8c821aa40f380ad040d437641f883d0de9436e2f1883d0f9d4366084859ca1a3177c35185fc9e4b177c2fe4f1989aa17e2250cf2509423c62866c5df0bf1432e0b6837ca18b079421f81faa1870704860c1fb217f22b4466482d83be065c4168206815b41240e040ab8156002405650bd906a42ee3508858a1731cbc3868762a16f1d0c41550b18f621edc37a509980f6143283cc179135f17644d748e986d623a42188993126138f63fd8e3b8d6a20d44394e398cb6075271ac3e5078d38ce4e8898c91f3196c47c4e2383d603f410c4def8c7617646f749cf93a2273a70ec11b03f138660e2839d037d120623f81b1206d0f4624083d099471ac46514e1389de14c2706c6af08ae079c1034e038a2225be4b789cd12a1241632d890492e327144b84def8bde07046f3c96f139a23326f1c8410ff636ae35a846f10e536a64b789cd11c5328e329888c935f17bc499c971138a23640fd4905844a06940ea49038e5e21c247cc1a903a923c641388d78fba1f8c37a48d3932623a2458d06503f522b64e688d6911b1a84362488983be40ec416c1fb0e7f23844e888d48e13069481b46ef8d624262367c64d104d15ce276850c8a87190435d425980720962223c6a309aa17ea222c4050c8e0712216c54320ad109e39f873d0c610f4642082f3900e21ca165c6fb102a1d22132c24d0e7e0bca12dc6eb0dde05c41c142558596096c70c82651c6601447018e23052e126c1e8825485970b2c4568e1c884b1c343b044238e1e1d821dec8f1137e26a43c642cd90d21eaa132c26500a2380c4d78ca304cb0b2c70e80511c06090c1328e0d064e0cd41998e131c76379c2748907137e23c41664265859638740288e031112108c70980511c0609541de88ed1bce271c19c82651c75108e1658e1d065e38ec39588d311f2271c47682cb1c3a014470182cd911209560288e030486095412b8025007200d401887050e1238d46f78de31c7238f42b990788597014470182431c46096c70c829705960b3421688ed138e23e42128e0d084638cc2138e13065a22c46f34427884638cc2128e0d05960b3421688ed138e388c0288e0304b6386414b8265077a430a212c4231c660b2c166842d11da271c48180511c06090c19383350666241470944239c46096c70c849b05960b340288e03052e10b41e8d0b911dd0ee61a482db85b623ba165ce2300a2380c12d8e19081624cc719849b0596384c2118e2b07360f4422342cb9c46096c70c840b00a2380c14b8243088a1094715844711da271c48183b90596383405c882c884b0144701840b0486109c21286cf085a23b44e38903216e43146f183051c711b3e12d8e1900a2380c711829704860e841d18def1c7a1b3c446825911da271c48190c5216122360288e031b5236ac4464445926638cc12d8e1900a2380c711849b08160a5c1218e3b0ee6111285cc9cb215f24341a5442d9c460144701825b1c320a5c21644479c460144701825b1c320a5c1cd84469267102c2108e2300a2380c715839b04b6386425082971265328e71180511c060a1418d8e0c92670f44223489b8cb6075a446c70b0e0a38d471c804b0ac641e2216c0511c06090c12b82550e121b3c71e43d384a21f2c1e9888d04fd103e3e58826859b388c0288e0307420e8c6f7826d1c79096e12d82e11c260be46f180b300a2380c01882fb1c721db43828e2304860b3418d8e0d050a328c12c42cd84b60b841668e1284db0944216425b9c4609b470980511c06090c715839b05ca38e438282e31bc600c412d88ed138e23e444d426d9c4601447018e2b0736103c706828504da0ef485742658ee60992207ce2300a2380c715839b04860c7418d8de71c6602e420749059c76379c274c7731c6d111e0288e030486111a207c495081e24ca1dec05704860ef413586cb0da2095c49a8e36877b090c47c88fb138e272c476890504ae1b3471b426d80a2380c14282431c660ef41668e2b073609b44e388ed088f095c22382550e0a38f42748e38859b0144701824305f60be471c82cd1bc538de05c82ce84cb1cac1324df78e561eaa651d0b911d9267e34e85fc9297195c3ae8828913701447018313062a38347198285113509b647c890304d924d645588ec922f262c4a542ff84fa) (q (ReplayFast.packedGroup 6 0x1a6c0bc9111098a38124c1c8931305475e35091d58ca21b028e9c71109c947466f381bea39f09bc1ee51cd8d3a192436051bd902e17ba8dcc453225946b641a8870a35314dc2c4515d855e0f6a87dc6952391422e3268825219a3c943ac9074a0f71d7441250798c5620aa83ac04b09c941b635290cca0cf041c89d50318a76167271bc7e5104938166f3917293b309bc1ea49d78cae1d74297862b1051274634f86c091471d74296488b9116228a4e6c3ef2371272e01e80410bf5018e03186309393137c86649c78aa616244678958938b1aac8de49c38c9e46a24dfc69922b920b6357882c937b1a6483c49b58d6e41ea4d9c5d920d926c63549066859b1c8c16649a78d6641d24d1c3e12061266e1d591ac93331aa487d42598e1609624c9c6f9082d250e1228e3686e70a347024371852a422a104c6af0411099e1228266849309241b942cf84920dc2135c24504d509a61228268848f091c16742d1848e0b42267c4bb099d134625d84d089a712ec26945f18bb217c212bc24304ad162e355858a8bdf17642f745eb8bb217aa106c6af04190816357820484171abc105486d8d5a21b22c7c6ab0b1d162635585888b1b1aac2c6491f9286247a46ec99311b9223e4df888e914b26fc4524929937e24a2419c9cb106526064e589809117272c44548ef939623ba4cbc9cb134d016e4da805a92bf26d44af48c1936a2302462c9c51189059e4e28166912f271444b498b938a270a48dc9c5123525ee4e6897a913b273444e495b939a256a48cc9cd123125f64e8897c925727444954937926e27624c4c9371365261e49b89a2929b24dc4a648b9931622e2453c98b114d26164d889d6919326c446446d7938e1b5a443c9c7110d22d64e388b49067272441947f7937a1fda36bc9970dad260e4cd86d69303266436b466f931219ba4bfc9870cdd25f64c1866e92f72614337461392fe184a463c9810c2523164be8612913f25ec3094167918e059a44ec8c502cd016e44f805a912f227402d4007912e001a447c88f000d472e0d082078d5e081a8e4c6410d771aa435d4f198c961a8c78c51c7834a086a817c6af205d136e35284da92071ad448150f38d6243ca8bcc65b22f1432e12890ca911b1ad444643d38e7a0f4a274c24709d1423638e908ca147094485150538d6a414a830c6b320c10986125826089c312f427044e7897a139a3e7c5e30f9d05ce2f2817284ff093413f46c78d621b1a362c6b10d891b0e35886c28d831ac436046018bbe18022fdc5df0bf517fe2ef85fe8a8b13042a244e3897a138a272c4bd09c91676359859c8d931ac436444fb897e13ea2cfc6b30b3d166e359859a8b431acc2d045a38d66168a43cc6b510f121c635a887090eb1ad443a438384a20e0a1c2c25107090e06128838086fb09441be437f84a20dfa813c251204d47160d49046843f1adc10f42198d6e086281bc6b7206d086e35b821a843b1adc10e48738d6a21ca43bc6b510ed44ee23f913aa1b7200486d50518ca24142820c6b72081088635b8220a32f19348cb51c383ce47062299194a37f13c431851bd840a19ac2c551bb89de170c29851b98336150e32086a9038a43ac2a151b78a7615e286fc19721bd46d601d80a29bd30eb46f451b383360f2226dc5df0fd2136a481c805120546c641a82f2a2d305ec8b451af8d6613bc31851ad874a0eb47b551ab925a238a8d4c1d503b2060c0454e238d6e388a8d3c5190c61251e3fd882a90bf1e3c42f894692c3264c4b051a58fa220928d1c7130ec546860d481d6a2db1ad4420916c938325bc28541019382207207ec0fd0202008a8cfc1a52215467686081bca3371a7c2de85748e131ac41138708a333172c11b51978fca209a8cac6af032e081a8c9c69902f243128bdc8350d6a1fec8bd8870a32318c428b80aaa31f05d40de518d907220dc37a518b8cf21a2c42e4953938a254a2f6c5d902f2431483585eca31301fc2009180a30f1bd446b87f91045461614183aea307458c25448df9286237a8c0c69902f206f485f90c4a2ff10ec42c517d91b243a40de517b8f6e1ec447851798ffe20aa8bbc83108c6443286cc6b709de170c86c51758f12216a179c6b7091a0bca8b9c5d90bd945c606b81fca2df14dc2ac50c38c8a430a8b6c48510e545ae0bb869922d31f4c6f751678d3245960bc8deea2c722b449d4e5d8eee445a0faced11cba07d47e6516189da143a89ac69b226942a632690a8935f1a644d7515f8cb6209a8aec17f135d456e3fd8826a2b305fc0fd4893800e262c4495157832e07022fec5df0d4a17f28aac079038940b6357846720590f4635a83d0a2a706a483848bd915a22f24bac99312e9230e4a188c292c706f445fd0e9117d233e4e88962838f233c07889c5117e04ca0dec1c70c0e06f28a8c6a122371ac4113911aa29f43a449e50a98bbe42a28a6c5d90c7205fc3e986990bdd3c662ef8f18888f177c223514b8e8e190c03e84ed0b5e143a8a4c61d0c5e209a2fcc6a710a9136e26d85f8a1531f948545147820e0902888c63b222145167ce854f1cad41367c682a92099450e3ff913b03620ca41ee51418d4e216a89fc17903f544f685f81c0a0d306fc34d80d7119e41a40fc513b8d6e06c40f68220a2730794220817703f544de316862b07b144d606b81f8a26714ec34651318306) (ReplayFast.packedGroup 6 0x1a9c9b3c7a310b5477631a86990b6e035c35d89b1131e19ac4ad874f0ab247742f752ff81aa4bfa48ed14d02fe11041b5891c9343229c4d051df86a61c148ef890ea6cb05dc34a913da27a44e29b1c5950ba54d86060935f807603ba9aec5370b194d6e43d8d0aa67721ec5c84927a676249c933535985a610ba9abc68710e94d560f78380a6a7066c0cb8c02a623066c98851f3835e47ca9a8c10704394d0634f9340a69f05e431d81df01594d362e286c6a69718e43218b74a69311dc923c107043d438692386c50c36187487052478cf219dc23d9247268f11ec43953458ca2173436446138d5613b430941018c7204042f751658d32066c8b2534383be46529a0c5cb0d8d4cfe323807b240d4cee0d0933aa67b1514346492791a6249a8fbc697098a47da99dc461206502b60d080ad2395492e276924aa67317bc48ec91d07654cde84f88aea66b1874362512f8d2244ba995c63f26554cce0cb80ad23294cc603d8542a49701ec925532f8342066c59a532d8b0e21b2995c6390c8e2e02994c6970bdd4c9e29185150c614c9639987310c614c7e98f859ca6471a442f74b778c6a18ec31b8b76a6432e143208d96a63f0ce42cd531d8606216c20688370e3a1faa98dc95b0ab14c6698b8cdaa5f31c3c97c531799aa21ec66e531583360702989c4c522e54c460cb8c1aa61f11ac4bac2d3086924764ba891c9fbf3b542f48fde9247066c1b584630fea45dc49183c6a16742cc486530da0ca4a6a8a9c0a122a511a62268468a5e705dc979530b915a07f2984c197249e239440b90e922214c1e0fd88dd1261064647092e283170644006818aa60b045482e51c1a38212c272ec835089a11bc72e90e4a60711c42584e1d832e077c31d81790d3247442f7896d12ee425446f8e1d04094c064be88d4a3bb1f448ee52df8d424b7a6d4c2071b5217ba96fc65325bd4bfe06b80cf25fb133c97dc94d000d11a623484b0a5f31c3420652f78cea1b0270cc92d21d206fc70c81c50716107297ac07104c60b0a979c3e5038145562039154a5e30f1c977c92111954bb603091b4a5d7010422452e989821a32973c987000d4b9603e8132a5c71a4435d52e18fa2439296fc8350ff638f443884ab22b620ac42d87e30fba1cbc96652dd898a402a96dc62f04414b6613b8022a5af21cc43b915b105620fc41e872f0e1e1bd296ad09523954b4e3a888d69bdf065c0bd83e5038237bc4658663212a40b2968c26f057d1d6e3d287408eab1d543ad86f49cbb216c38a8e3b1cba21d2967d095249d4b363bb86f4a5970d6c25852c993a6493a932c0f724ca1632963c75d10554b163358558a58703dc09852c181ee081295fc51b1fe5493e0f3924ea57b01e44e652bb929a23da3d7c7b50f5e1bd295ccf25219a21540c292b78e2e139295ac4c502fe26ca956c87110e61e9422992ad0b1d4ace0ef902ca563077c10344fb89f618c28fbc5eb23ee156a957c69720c647dc2f552ad92d623ac10452ab898615ea954c8d5212a233c935d26b04094a9e84a8208a54b1c6c27052a388a640da73ec0f71cf94a86399903ea53f13bc2cd529da31a215294dc1df03f54a6629b897ca52f18bc0ea52958d1215e2949c71b09cd4a4607b8208a51f13b48d441118442043608681110045271627689c4a51b490c42e528b91c21aea944c9030ec54a1e04d81d0a50b20d4941c7fb10e14a06417927f8f12215293ec3770f9d49ee30c862d03ad49e63ac86f4a4ef20d43fd87bb10e149d638f8448a4e716dc35d5271834a0762936d26d0bdd49be8b9926d8e9e263c35d526b8c1e162a934c5a9235145d68ba8558a4cf11840f391caa4cb19ac102526389de174a3d8c7b70f62235a930c8ad03f1497e34f9080a4bb20ec42d50eba1d643ea92dc62b0b45489e06b9226a4b320d492bc807091621ca92ac19b07e64442929c48d043538ce1f28e32a47f13ac91f52518d0e2172701c4c50d2e380c8b9524f88ca4652926c04709c9492e0cb80f7037e49268749214a48f18bc10d524589da03dc9229214a3a347442f7524592a6143a909c6510d89180626181750bf5144632287d10c02130c28892130a19490e343857aa4830104052523f80e214ba91ec5592477257c46d5239906a123c43952378eba1d6427251bda37a06f24e2c0f7138948ce2439232a46b029400a8186a4672104439523190e621c422987a504161634917c96911cd48b60bd8deea45746343465229a0f214ba913c69b115a256c0fc92258cd61552911d14d2443379c0de51cf8912473a04cc09909ba14aa309c61312aa143a90fc76b0df21d2c3c7921d932e267290dc1ed0441486601e80a4a42f00640c3496f8a2225bc2f5521591ca259c4e252138c1e20640e252118c9a42a43f28175219a06fc261920f8c1e14322cbd0770b2e1512906c4ef0b39482e8c68858a413066c1f281c48a7f14fc2bb520783360fcc0e2520589da162a901c74913022672900c04109c547fe4e580a4a3fb1c5441451fb8ca61b028fcc19703be08128ddc09f0cae1d748dd51f792be25ca4e0c697098a27048b951f58c92443a8f9c1ab004547c634485a2a3df123c71e51ed8e8620a28f5c71b09c947a629d859aa3cf1a8436343b9877240928f2c66b0b15478e0d58172a3c325bc28651dfa13e40928eec7890819476e41a8874a3b3)))) (q (q (ReplayFast.packedGroup 6 0x14dc55044a18bc212fc32d87fb0c61125e2508495092e3c52a4ccff71cca15447f85497813e173aa4ac87b159d466e25e84c12335524e324869d2199524626084bf0b8a042c2ce548f8ff63742a3ecfdb1dca0e247604df98d16216a1b9cdf928fa0dcc7a282991c1d52361ab9302a91711441b284b8a91301e42a152cfa59e25b2a43c8df03fd521631b89be9b531a646d45475900e51d2a41c83b0d194a46232929093fb12f40ba81770bf6193c4fe531b8d2616a429b931b2001520625e84bf28ff027432c852aa8fb37e470d8f55050e3e329ddc69127764002a3dc1e7032151e632685faa8ef196c2f084bf0ffe51d60d48630a8e7069471c5471888207940fd546f88f64ee2832d0fb20ca44e2a36c17b02ee28a27efc38d1fbd06460c882069b5305fc0ef8da8a8cf110ca33546b897a4f82a34c657258d519e0bf86991111519632d915aa8c7122c71e546188d612caa2fc47927715176202939ea8b71a742fd441b84de11f41ee4419883619b420c52798ea649e24dec63b13795166397877f0de94b5e32987fb25ad515e32a888c8adf011c38b856ea8ab09bc1ed53d38d661ac49e954539a46347443d8d20a8a319f442d544f866a0b0a9f8c05727e10dc61228370a5db051c976544d80c2028aa1ac6b10c521adc30b943503a9512e43f8c8ca893079c8ca5447813608eaa17c2b5285d511645388f492eb19fc33e8974a88719f442c544180c250fe39d827ea87b1494053543b864e12c2a1ccbd317ae21ec5ec543787de4d3aa1ac23d286705140eb54318e6a09faa0ec06100ba0cfa96cc2d525b136be07b8daea82f1ad435b941d2862506c61cd417187150c6a0e86b50d6e305467c8ce188ca3382a17c735285b018413f542b8eda091aa14cbf917e221ec5fb5427827a12e2a12c76b0f1d508e2c19042a84300f4053438584a209bc13883850de2008aa0fc63d1a99507635b941d1827117c22e84591825507635a86b7283a33ac22b8c1ca83b1ad435b845508b630aa5d6cba710fe2eb2a0dc46708c6307aa0cc0552811505e2308d22859f1f0c16754158172091a6e4c6b30d6e02f46e454138ee6091a6e4c1371b915046391874aa81f015ca04540d80ae09aaa05c72f0d661ad43bb87bca8131cac13554078ee636f244cc0570e4a09aa365c6cb0da222629fac1df0d2a07e2971c98d200318d49714dd9930e24026e4c05d022d36f605c93f5069136de6db8dd91b920a6c6de4dd18cb620aa6e2c39d07423e026dbcdc51ba20a7c6db4dc5852e0a946e243c59ee6400414d8fc487870f1430883c2a80b0a6c1508e14a807195c32d80a8a80300ac812406d80da019c2ce53ffa1421e3a9fbc0b327ed4ff60189024a7f742b4272804105894fe628e90aca7ef1dcc1a693f5a166091a9f9c0570e4a4fc61a690c704d54fbe36586d10f1d248e1f28922a6a311dc9a850f38caa08c48794aa189da16b42c54a9f95422a7c011535184524d429f6c35f045e12ba9f5c62f27d321c419a8872a7cf1f241c053ab807604dc9d54d7d9ae235b42d68d7ca7cb0e841c58f4e9ae316a42d98d70a7c7166c2d181410bad4f8632686a50fca4332915c6a724554f7e3d285a289cf1484388804109cd4b0e2d592c2a3fb17bc8359134a3ef18dc8fb48e18e1a47f2062c16b018a008a301c6030c1e1aec4708206a7bb1fc43a3881c83a7193c049818503a54f6e02087110a4213929ecc6a50d4e1122331c0d70cc54ee622893ce9c0f1c5c38d840c9bf7140c6b64df99bf60a6c14782a71bf137ee6fd82a10512381a6fdd3b91bf54f5e5768ba91916321c64085b702fe49b21c2c16d0709446671d883522314f56144828f1ea54f4e2b685d2a7a30734051478b8df21e2a9e7c357096149b631a926ca79b206c73253cb844a086a0c8c63503214f2622089bea78f035c09a53c588a212c29e1c5bd0d814f06119910ea77f1144880491f8fa6247a9ded2f90ec14c2e98588e2a1231a943f4909121994eee83281fc923f45340bf8977123e0ed29dcc2951e794ede5da8bc706d62efa9daccd71a820dac6875365833619049b253b38032063a7edcfdb27663da41d28eb6a7670e8c1d08ed89fb73f7476983ad1eb139867308feb102e3f6a730c81b102a3f72331ce5f103639821ebc63907ad04063e981008403010c0c741f783ee198c10053b18e62202a9d7c65f0d7539de73b88151ce14eb602393ab817a03ba9d4c0c101dd4bee97d84d0a74f012402685faa6374c6c4c753a591ce25a447286af01ee13b446293a38cca162a9d0c7bb20a5498647180d70d3649829cfc64703814e76324869d272b43349ca8f24a73740e442d539986fe1f343e58872a72f3c94866816d272b012c0c353938cee19e421a53918d120882223c64b088d4e3e02180470bf503f69bb80fc8a67463442d41af8e1a0b0207ec0fd26ee087c10e81af0a654e3688b887681ff03fc0818022a71702540468022a1d743ac8885389a1ba4e1e4399119a23221d2998c5b9266136ae4208daaa70b261c47b5383845211b425a53818d0e15d29bfc1ed04394df64c890fa820b13dc082859ca6f71bac3f55379a35610729bbc1e90356086a9bac6a721c94dce3fa83c6a6e30e4c1e3536fa576133a8f1c1e923c54db6236821ca6d718d434a88e3212a22b43a7898d03f245cc2a686baa6d3) (ReplayFast.packedGroup 6 0x11c496555a580f604ca9d7c8e7212a25a44c693af0b1549ce3499272a20f1bd483e910688eb201c23a8876ab4714dc935c0f724d5135e26b8574a25f05ec897516987fe45a2ad0c8352a55441631181a7220913d627a863093a7274c106559f8d4a3c9442c959b82ea566aacec831144d566e21d85dcab3305e42f75597819a07da8b5c19707fe45aaacacd1b08c233c2ac9c00f003e061a62ac5ad1ab11c5e38b84489677315459d83fd168931561ff840718a931f663b887b18f9095e3828256ab23240ca91903f10a9563e2429359889e4d62ac6c9891201562e2fd91eb1e49537623e94dc967313145bd440387f2100c2028b38a98f01fca63527f8fa249faac4c25d02c5561e1ac82d3067556160d0845b0415013e32c8185009d559e1ac9566ab07094412683de99d7117c6755581890a55fe446861b1c7555f60ef8177266549f63f0927caaf70a34a0c5579892a126c78b5577a12a38320d9c4971e61040e04781b3020555d65db817b17dd55ce128824f085d557e3f0955eaae313b42d3850c83ff03340ff556f80ce09fa4b5c96b11d60812818c5bf206155b686b857aa097065c8258204a35746ac20f556b80ba008aab4d16303f9559e1698306aacb035c26289b28ddf172c37746d78dae26daab1c5c11a0555860f392908bd713142f5928e89bb4e3c077404f89ba272c9c793a7009d4a3e2d3928eaabf42c4a95523b8a6e48ec2aa44df89be524a953d2a7127153c62e594f0a55303dc29b92a903f955761b98ba8aab7237c4b555598c721f4caac523d81ae48f48b8555983be555e0bf8443135d2d0e1f683f9080a2d0a64bc45708b6325aa8cc45b19cd33862338ce08bd754642f55555898a17aaaa9ccf507ce32daaa8c5372a71553e2e08d4e8bd718e434b85eaaa9b52fc011554b901246fa917c0f70a6e48baaa4c6b309de178c4018630aa8f0d1c64555459396075aaa1c71709c152ce27785c32965550647e88aeaa7f1944a935535a15a54d4272522f841648bca9c47858f0a1512a9ec5ab20c554ee80585511cdd48fe261923eaa7316ac2c551a98c4221c24cfc649133d183630691a8aa6f194427785c10a55245625f8914aa6b1c5c184553387fe0fcc64c5531917604ca84cc5b5213154be324938f29ed546e8c6951aaa5b17046ac55298d5e54a2a95c80710e154a629b80f70b565324102860912f6238aa93c5c10d81549604f95238e1a1d7aa90c7e91e49224e44988feaa3f1fa43cf885c815b065c05691cb072243b2a8ec26f06ba0ceaa8dc85b10b21f8481c551992d225caa8bc537119e25f430491a8aa2b0114a7255139ff60e9c7b954d78496535aa88c42704fd543e36f86e70ec1543637386f110165312a85c6df0dce1d7a59ed3250ebd2b5659e807d15a954261b084b8aa0f147428d82c524eb013493a44e389c6138485680410e220b124bfc8c512fd541648193bcaa07012413055018a4a1d92a7fc09f058553f638682c4a9f705b41c154f99012200c81c54f78c92267c8f5945aa9eb14744e584e48ab7092c12783068aaf155c32f855aa3a7146c8e94b5996b22d3c1f98ca096b30ffc1f38b58a9e71c6413054f18b8a1512a77c0f70b1553b602e80a2a9a71fc4a6954eb87aa0f740d68382879f1c6c0238448879b0f3c1e68630a9d3201c43b54e78c2e1a3297ac74325e90b6616c8434a9cb1c7413054e391ca43a48aa54e189ee168aa6fc83510b553761698340a9b718242c554d986ee1faaa6bc24f06114b661a192d9068153562d48d58a9a71fbc68a526394da29c4011452d8a5e498c29654d180c2029aa67c59f0b4613bc2eb537b80f6144236dc6db26f553362d98b10a9970d7c257541ba8360fcc1ff8c9ca8372d2c1f38b5499d7116c22b8cea9827304ca0d8c2a9c2719442e08e12a99314dc07b8205245e162a8b4c69722d1420e40484f52105531e22b81972892412422254c5897e178431854c38d6a177c3528835205152d607180e9004509de18f831b10f1040e08182772969530618a831307b952fe0d18172a52f186c94b406f834e01baa5ec251049a0f6aa5dcfc91fa617a476754b99f923f2c2a58fcea96f401c801854b200952d6279806ea837115ca0d54b38a6214ac38884489453017401d80a6944f176434b897a942b289c51480228113285c50a8022810f021c0008088a6ff120c9bf5037890640da99ac21d043e19e499a520d8b864832a58c83510e64e1c30d9090a95f06c4244821ea95b171436186190c3a16743448218a6271a5c989541b88aa116460e53dd87e24f729f9c28f27e545c634d9170a5e7066c97951558c8e4552701c6371c05270631b89c0a80b1174a0d53d1807a4f42990c29f280949b6348926c9b8b0e946e2530fa6564c8294dc44b261d02663258098a40f191c90345dd8d2a4a6a0b3c5dd02cd22762ee889c89431ad425052ed85624bb2a55c72f08494f0e34f93c2a79706949e5534b8c8e4d2a9a4c229269152a6329915aa4a706c4929425984860962a53c17b0c821a442f7896d212a4652937c6350d2249baa51c1a52945516e324945aa78319549e050e1845a4382a52c6a123f5136e32584daa5bf4b7c65154a3844a43e22cbc5ad09da1622063c68d018e165a4e3c537138d52860f686b710761a9c346549f83da0862a4ec223034a0764711808aa937)) (q (ReplayFast.packedGroup 6 0x4b1606b92c5136159962e98f190ba902fe05f80ee99d3116c22b8ce89fdb0e247f6566384a2093c21c56618bc60e0ab2fc7f10342118432180f703ce08369d2820cacbb3034613836b1831596e5288a9b07ce299aa8cc4572a3151d635a947480c7069c0315659849a093c19f510583464412b2bc6a10d8147b628684c327c1474627686ab0c8a17640bc869923a206fc3e888cb11a225e44aa87ed23da4582b2ac19b25e605dc22188cb119a25e445686670cba07eab29c5d92326237c4634f31893e3cc2b28c63b032e077c0bf95f326660e7c6d4564f8c9a1a9483841c387de01e40e155e5853a0a447a155139f320a147bc5505906a54124cdd5e51336544a1d4c3a91eb159361c98fdc9eb759341c683a31eb559367b583971fa90b66011816305b125be2da84c512dd55de303957711a9456634c9158a33f088c8cf45998cb61fec0d286b7044e44a433986770cf218c494185990431592e86c8681235d592611386c8ac8f110c34a8888ac8b1c149fe536d845a4db2309c4ed0c8e184c463881b0bea44528e2c7ff07b111be23793b891f323e48e2803d031d590e23c93ceac83582c10f563f831e075ab1ec925206958ee0f6963aa06740cc97792f2ac77120c82d56398b7a56caaadd55b2271251e32989468f6346b43d8915aac2f1fec3d891aca0e3216441288270e624632048c1a7012241c2b0ac19b07e60702abcc1c902d20632a0ac79710b5451e41d844f10b544f60bb83f72279272e4e5958aa1371a744e594f69fcb1c3441244978362086e10d9147044106ce0d984972af23c8a7c0c34b121e23f4a074b75a136250a587c7fb10ed2bae5758ea91e760e947914aeb95d63a9c1cf8eb295d70e741d58f2e95ab2b54575807f00f22c3a56acad516e92bc63b694149123152c28284ce8d93195436447d98bd2224457887d89db335646c6887f1b213b56b0a961685a31db4168406b84ca09fc03586309d6f004c00580a6874f3c5c1418f0e871f3adc1d38ed507520e3c76c4eb79d6e3f947c083991eb53f961c883ab1ed13ade75b8ebb07263b0276ac3a71daa0e5c77943a7875a0e9c1ca8fe4ac6f004c00580a2ac6b3f247bb82831f2d58ceb19803500723ba2b19cebb006e3dda124c7c30491511601694450105240648089092c6309ac0028246ac5f4eb49d5852aac5b1a2c110562b88be20b298ac3eb262958a61159344a3ab17348ea5627846244a288ac6452229589634985b72391588e0f48218ac433a9c8658f1c846708cc8945221a4424c4aad1c8cf212a077cad1523b8d36267ca498175098648ec0fb54ad8b8a52b229fc09d0cb21a8c26a84470b92013c2958183122a039429f452dac3a14b42eb44f189e214bab0fc71b2499587632b86530bad586e88b96198a82168ab0bcd691b4221fc6d25615ac2a35ac43d8d64ac2b21f44408da2a90f521c4bb416b82d607cab09c24b049a0af2a22d44504b15846117948aac1f3244645887b19253c5611590849dff3c5477f560da9e60c32650c7ef0fe23282b05c65b2c1307640ea805d007a0312b03c03f2c0b1c4c1305603844a12dab00c5e50bbe063aaffc31d096d4c263e4837ea5b745340bf897711be07da967c0c725b506e6322860f0372143a7fdc63b0d324c2496795989fbb3fec7b48fe507363f727fdd5ff1f020e247fd55ff870e0e3c7b9547b834251eaafec0d706d6397aafdc0b101b53c6e7a88f71051e3d0277fceff1e060a947844eb99d720e647b94f159e2a0a6c14b8f2a9e2b3c6c14f8f14abf3109c27d55f789262d0c64f55f58fea0f22af9c177105957c60d2822520e157be30794eeabdb1a9441a8854abd705ac0c355a58b725692af4c6090b0a25eaa56c109295a08ac33a86790b3a18b410c55e7823256d6ada8d64abcb3b6c77283a91d71578e35287e521c94f260f293c8abc305e499955df82f220b2aeec1e708ae0822aedc1a90ffe52f2aecc8070f76122c43b55ab87c212a2972c8cf212a56aa932c34725c933ae07b9095119e56fc22988770f4a49924e4c7e70c9a2722609cceb182552b611594aca7bb190c9ee53238c6a4c8aa5fc1ef297d4c4e31b9312945304dc51452118d4a48428fec69923f94ae635292b8870b05b41c253a58b5e4e924e2c5af138925be31b896ea3b318ec8ec4def8c7637ba95ac6372569474631d91d0a4b7496c43b548987f65222948c46503ce03dc2d89290a75f1d444115291a522180c9d755d78a7a1e1aaeac7e51e31574e32687e5220541e630c9078aba32c24ae6c87f16394b8e2d8896bab9a4b8a2c6c0f712d61632ae7d5c5086557362d895bea25f0f9489755cb82f649b28ffc25509ee47fa63fc7fd10552bae575807b18fd572613982c2ab8f1d44415484586ea0f62414c843108a49e483e87fd1051442688481c4ab8b17942f183808daf1b5c3eb55c380e2275aae0d05d064a56a2a70c53b29c1315662a8d4ea1a3193486855bf919e425407b91e58416082430791e4aa6754cc5a283e716a156f62e1815aa5d3178497455bb839a0b0aa6cd4d9086556d6ada8d4eab7315ec2be853b0ba956de0d49454ab6b16e458454bf86ea52faad9c53b0b3d56c63d1885ca4a315f42bc85f724a156be2d88d02a2671acc89955ad888e09b478c55ab81ee4996932860f0b1d56a629d85bb253d4e1e2429386ab4f) (q (ReplayFast.packedGroup 6 0xd5c169853b060e0c341a0833b27261e843cd87b904fe562488341eb834a306402d8d1503262ef434a8af9012233ec4cc898d212a4ac42328ce72b3e076445681fd08764f3a048c05b1a2a37dc316863d03b222b45de86952b3e016c68a86ad2c16341c2ec9457279e339c418897b0a6a4f7c60c81a5044a57c410c80911c7200f40f481eb24c54f7e4188bbd0d2a18b435d898d139e425423292912562340c30884ef27be21b29e7c46b279d18f60ec863d0c7e18d467d8d131a0e18b4b05cbbd2baa4f848548cff098605d491341d9977a1a5402d8d1511c6263cb058c1910f6344c0ec8af9133233ec316961b0d7518b62db95af20ba33fa0ecc05b1a2a2ef434a898f10f6344c32d960b1832238c117961b0d761694b40862d224e076467d809b0b6616b467f8d030a76167c2ce862b0e723744b41c8270fc61d8ab40c45308ca12cc2268ce6ac372ef430386352562341c23295e319cd582e4c7805b1a2a29b453881a5044a08640f481eb2c162be46fb865b2939582e5de869514da29c44cc84d919f6344c32c8e3903b2024401e80228a931d3c5de85ef22e61f442a4559f977a077c0f28c192946339a9e5c42f03de10d207fcbbd19ea03fc57c80f10d2a016c68a8a6d14e2586c67381e52796306443d84651a26082432d88e3212a22b44c6899919f6567c68390010b6e56bc67f95c128ae42142585457977a10eca2b559f89b61f94367905f2b3d4f2e02d8d1514da29c40d2822508ee4f2cb058df6ac3733d4235883b089a12c418b842f272610d442c81ef83de4f9aacdcdf71a2955565de80cd01ae33fca8cc7a306194fb60ba913481ff016c68a80ff1bef21ec68940ff81fe03c46fb8107183137de1178bbd0d2a37dc35d90010c7a341c67d87e52292449a6fbcbbd03be196c117898d131e42544568209040a114c0c981d52b364fb207fc5a501fe33ec2d6810b1a0518b65de819322921f443f28c9d1b52341a07fc22f14da29c432c809d224e074431681a30a56012c07f44d989b2016e02d8df728de33d26fbcdf71a1a220468991ef00b5515e8ac8c9c9bef016c3d8c22728ad016e3d88d0d00b65a0c57c405b8f62343432a805b0b4a595a02dcbbd2d0233d4b438ce7087e3064a8c87b11a1a19540ef805b13a233fc34d80d703fa4aa446a8d03212a1eec10480f125ee167a02dcbbd2d0233d4b438ce7087e3064a8c87b11a1a077c4308a6f14d6555406a80d7019e33fc2e385bd19f6340c27680f72b7e577446a88e311ce24b44b4858f29de1dc4334865f083e1074862824702ca241c484888f131201d40cf8df700b555565de968119ea5a1c673843f183254643d88d0d0caa077caaa8d0301ee56fcaee88d511ce07f40fb89690cbe1a6434d81750b16341c67f844709da33eaaaac6a1106a2ef40ef8a6d14e21eec2de85c1250a46b467f8cfb1a2618ac40288010d3640e40fe885511aa23643e8909512e255541048d0701e24244b0d5687977a3064b408cf50f62343432a8a6d14e221048b693870ff642446898d072ab23272954c1df01ae16ac9545685a0a233fab41c23128ad5a063d8967fa78234323d8d45f0f6159ee31a89be8f6359ec67a8a6d14e22204689865b0f6159f646b915aacf71fec689888128be33d2b3ccca31a2559de1fb967582f64ccaaabc87f1a294dfe651929b90fa344a4a5c1bf0bde01ec3e8894b19f51e063c08544a20b041c9bf5085ab520ce482e453f8cae20aa279c7111045136643d8d1482b313642e48a6d14e213cc5aa929b02b113ce5388a6d0a7e341c26c85c902f218ec2798d0d220a30640f591f3122913ce31d81790d32077433c8a6d14e2421478a8651046a306467a81972aae058c04784f30a56130c8b9896d12ee42542fa88df232a444424a81faaaaf1a646739519087e577a882ca6d0a7e4414683453f89b2111c29f95eaa20b13642e4955702f244145aa55578c6a1a542e4955716aa065cb3a88d921d225c488881bf2b3245cc03887d1102e130c6898657104e18ac29556758d2a0774b39c1fb08764d9e345867926cd582631a8695110221fc6898d151c7a114c99984a32bbd555e26c85c9220b441494dca6d0a7e341c8798d0d0cb208bc5de8cf50c6a0774440887f1a2634548ad8c9d0fa2555a882ca6d14e2056286cc8811a25056632c809d0d1619fc33c81d12c12449c882815889b31a2433c85c909b259ca48acbbd0d2a07ac0f486890d0a077433c86b714da4364681929b0d7616942d48cff2b3a23644b8934919ea220443f8d131a2a195caea87fb1a0e18c48b98915098659ce0758576ab3b07e406687a30af14a6e0f68ce7177a263c45690c5269233d28e0c36508764a6c47191c1183208a425c529b8bd21f4421d88ad2b3a30640cb93f5019a1044673883b21ca19e494d559d86ca1a4435485492706339a2a4c8ad098607940fc80cd251a51bc67f8d150a9256728e0c1df2381104645685dd0876077c26186910bb21aa49468cff0a9215344bd841103214a3635387a3251959c632b8530ac1303140d39608aa071c74a81563184a209341ea50978e561dccb18494384fa22ac84b86d1128559be31286190c5a187c99282bb0a321d8a6ecc26b1bb21d22b36c1df01ee412ab35c4871c7959a635184d50ae921e6247811510f21a1c34585a30c5a0882b33c5b32001) (ReplayFast.packedGroup 6 0x1442364c5b90b6e1b222ffc94d09a5144602d8b551a1a19043e88bbd15f229bc5358d032b5e599487d898d13222654467895321d2230c2ff81750f3633fc78c86a319f601ec55084ed22c2569409881bd037e144429c858f054a1bec391874901aa06540cc92e68f37016c5aa8bbd21f62654461898f12b6263446780d70a6e20a4a9c949b0262130c2758cfb00e2192c29545ff80b62d545de95af21f626448748953131e256c4c688cf1a0619043e886c319fe20a4a4d84c319f6192c2ff46c38fa2016c5aa8f190d46434467d8d1300f6144226fc64909be44cc2aece3919e9137e3e89493133e05d426180ff177a2be426f81f70ae6045468144df8fa2267c0ba949309861a743248bbd00b62d5457c80d719fe3c6467d807b09be23642b990e91a0606f42de86c3193a08b41fb8cf489bf1f4457c8bbd01ae33fc78c8cfb133e05d432480ff00b62d542ae8ce703ca07ec32f8e3919ea137c3cd84051a2538e6116910e8abb2be43e89493133e1a7435b81ed0ab91e6e57c805b16aa01ec07881bd1196233c08a8d0303b316bc90240ff8fa22be407f81d90f36344c71c8ce7213207b44cf817529261a7435b8bbd15f220ec2ae917f03ed426602d8b551c72339c0f6936d19ea267c0ba88d921d2441ca2e455d8bbe20ec3468bbd019a035c67f844f0aba158c9284e39a926267c025869d0c922ef46d58cf5087e21f468a95ed0d82159c95b85a519fe170406b923b1a0536ae11691f48f372be43cd8ce72926267c02584c30d3a192426f85731a064f0c36091d31049137e5de81e52926267c0ba869d14da29c489a8cff294a137c2b38855231a1ff48cb479b933e05d4a4984c30d3a2ef402d8b5515f229b453881ed26da33d484c913303ee035c67f8f191b5633ec681864500f616bc276850d12a2255c2fa879b1c7144ce94e8bbca13307b4a4984c30d3a177c35b8af914da29c446d895f0ae6340c6d58cff213216948e65099977a035c34d85550a6a520a701c05b16aa13ac2778cfb0c8a42626d5c69d0bbe137cb1c913320b21ce483e457391b6257c46c895300b62d545de882919fe3c6467d864500f616bc2b948298d36035ca9e41d981fe1a8407f8d07138a33d43e88af903b2344c329805b16aa18ec5de81790d6e29b453886c10b4a36ac2008827104a319c31087f90e861d743ac927919f601ec7018cff0b7a14f4681916112a222b48c98ce703da20a43464dab8ca61b042d28bbd00b62d540bc8dab1a2a4a6c67d807b230248846738cff0b7a340c88391d0a537194c3608bbd00b62d540bc90510b8233fc68180d70a6e37dc673929b03ee4a762218c9ca537016c5aa8bbd11b243a48889107832638e6241921a9bef1ab434c85d903ca464c41893009b57016c5aa8bbd0ff648cc4118ce7230201ec03c8cfb0eba319a0ecc1d91a0d271611686a12102252e68981d98fa6327207fcaf91a1a03fc68389c515f234340ec84d919ce2ef402d8b5502f21a5432086bb132243a44c7874f19ea0904a4f81930c5e4444a2e84011a26252c63349c583b2341c26c8ce7177a016c5aa817924de130c34a86410d76264487487d108da486c0c99111037e01c403d807919f6319c4eb8549902e344a26ccbbd00b62d540bc86950c821aec4c788ad0d5207948c981fb19ea10ec2a440ff9a1a2be40ec8bbd00b62d5434a86410d76264487489530fa203fc67a84d919ce1a943d08cff1e3233ec03d85112422344a288c51102ea06f40df881903711e865de805b16aa1a5432086bb131e22b40f2913502ea51bc854959a89b303fc67a8d0d08da486c31784d88f37064c30e8bbd00b62d548668f25098605d40df922700f61b2667f8f1919f513666d581eb9a2a21ecaf18d1281ff343457c81d9177a016c5aa86950c821aec4c890e912a6263c4568493048203fc67381ed043a121caab40ff8fa22ef402d8b5503ca10fc862917102ea33fc78c90d10d4633ec9bd8d1280b703fc02d8d1503d621fc43e96791a1907ae07f805b1a2a136411381ea89b303fc5de84d915f23274221849300b634545368a71183208f422f81df0caa1a8443e86c11a2616943448d070d3205fc8ac88d511b24254adf8971040e340c30393c30b8245cc67f84c519f51a2632a86a10d821f949f090a9030a457c41287fd23a61c442b3929c8c7b40e494e44d981fe016c68a84d90c0607aa316d0952561180e1188ca289b303fc02d929b1a2907ae43f8d0c83b318b42dc8cfa834f08c436440ff99ea59fc036c0ff19ea58440ec88ad177a1a54acf81eb03fa01b467384411939025e3fe80918ff240e2036d59f15f22ef434a809119f626644c694a3183211ac31e85b903d626c40ba81d9115a07f421d81a70d7229b4538835705a60d0419d87a525ca340c82d84d90d12175c2ce806d0c3209940b1809703ad13661699393085e1e8c82d81ef209d07ae57c84d903d6339a26ccaf9177a035c67f81a7012218f40ec88ad0d2a567c02d8d150c063064112821909b2344c32d81d502ea59ca301caf9177a035c67f80cd0d2a33ec4cc899112a6263484a85b90d72119410486030236143435387a3098656e20f5c44b06ae0b4caaa41a7977a1a5457c809119f626644c688cf212a016c68a8a6d14e2064c31481a5034e30644e292b11a06114c2328ce703d6033406b8cff0896))))) (q (q (q (ReplayFast.packedGroup 6 0x306204ccbbd070e339c0f281b901fe016c5aa8af919fe035c2258d070132137c46a88db212a23040988dab01e230642169195249e340c2298d150f764d5c92d44df977a1a6c02d8b55095f44e464e4099977a016c5aa849503722be402d8b5500f633ec5de80ff070e339c0f28cff0896341c6d58c1909be0262225c1790c7647f21c3c38703722ef402d8b55089630640cb855d0a8612bc47290e909ed150e57c805b16aa01ec2a1455d80b62d543228543a0a233ea257c1b9177a2be402d8b5501fe3874683869d0c92077c0cb92c1040a340c07885bd20ba47fc82c4387977a2be402d8b55089630640ef819719fe0e1c67d864500f612bc83443878896306457c8cff177a016c5aa80ff1c3a341c0dc869d0c920e1c21695271a0510b606b95a311764b0a1c3c44b1832137c257809980b62d5457c807918ce01c467f8bbd01fe387468381b9070e035c0ef913511aa568c68185c1085a54dc277809901de17dc72344df95f22ef467f80d70d36016c5aa80ff1c3a341c0ef8197037203c410288e311ce22b44ad88c1226a04c40ba81bb28b6130c9d690632ac6399a225c1b9038308b487c861d1c7106e607f8bbd00b62d5457c8a6f14d6343434a864121f6263c3a795991a0e137c67f8543038232740bb906519ce07b423681b919f63c64223844b0fc220ec8138432837343ec4ca88c3132243a44a9864100f606fc0de81930c1e06540cc81b92436143437e80f10f3603540678887128a134a0e0c54300b6343457c8cf50482327402d8b55177a43ec4ca8941132243a44c788ad0c821a54221817720ca07dc67383f7038206f40938193254612a22a1c4df19fe016c5aa8bbd1a1a43ec4c890e9131a42543208af91832065c0ef92c1040a340c078905d19f601ec27bc495037d137e02d8b55177a343487d898f115a2be406b84df092a4fd226fc0ff00b62d545de8d0d0d2a190487d898f0e9e566468388ad15f2306426f8ce703ca1e848b8843f19e9137e02d8b55177a343434a864121f6263c57c80d712b622b425792c503ee1e2421d925d177a016c5aa8d0d21f6263c320869501fe1d3cacc86a51a0d12be02d8b55177a12560bb8c9c859f00ec0528255802603ba07fcbbd00b62d5457c87d101fe30640cb81df059e095403d8cfb092a343434a90fb131a263c84a88ad040a046c09781f91a0e05d432586a51e49125657c805b16aa095403d8cfb00e20b3c07f8c190fa25a145de81df00b62d5406b83871a0e05e431d89b3025e130c46a95372b46340a1c3cbbd01ae1a6c0ef805b16aa065ca49899f098605d4913913511c6236c2b9820512be340c07885550a6a415a12ac2cf177a03fc60c81df00b62d540cb87d115f20e1c683825519fe1a6c06b84952926267c2618175244e44d44718951119a236c2b98205037e257c68180f10c8a15547018cfb0a6a415224acaf9177a095467f80d70d360b3c07f8c1903be016c5aa81971a1a08e487d8543131a263c4ca9095115a230c8ca81fd278e114c21d8495068a12bc67a425595f203fc60c82cf070e341c02d8b55032e1f445de8f1919f6191412a81bf02ea267c3618d0d12a64df212acaf901fe306416783871a0e1f4478c8bbd03be016c5aa8197119643a484a89912582081487d8d0301e2343482c85bd133e13dc90c8254870f2ef40ef805b16aa065c34c81790c7606fc46588cd21d24254456874f13224b04097913522e643ec68180cd19fe130c686853b0d3e16f42bb42cf977a03fc60c81df00b62d540cb87d115f20b3c1c38d0702f218ec0df88cb119a42544568205023e04ba1c3caf90fa2169436491cd1a190b3e5de81df00b62d540cb807b0252048c67d820511c622b40978d070d923c646868cff27da267a097c69902f207e207fcaf900b62d5416780ff00e201ec03c8c6719f6169409791d71a1904be67d85a52b5e13bc0878d13110221ec67a946f1a29043e3ae967081ff0b3c2d280ff15f2043c67a812f1a1a1a8411686c6825f0454ad741138cae456a087c2cf0b4a016c5aa84df1a0e18ec5de81790d3203fc0788af914de29ac0878ce7218a460446c88db080a43a44b888c11a2606fc8b994a5032a06643838d0d0b724bfc253812e821f124c1678bbd00b62d5426f8d0702f203fc57c83871a1a09042db95af19fe043c089853b294217946d88da7007a498a1c3c5a5294a252a167cbbd00b62d5426f8d070fa20b3c6868387138a33d464e83f723021a8467384d99076113c42c4387859e343457c805b16aa01ec67d86510aba2be402d8b55059e343426f8d07177a03fc0788387232658ec673438780b62d5403d8cfb00e601dc038863b177a05e434c87d114de29ac46a88d9119e43a44b8838722e6183c0ca84c30e0e54dc681858b0a6e14e497e438780b62d5403c8c6700f633ec5de817928ba41ec68942cf80b62d5426f8d070c762ef40bc869901fe03c457c8a6f14d61ae4800926f09b2263c4c889950e0e339c45690e911861bec67f879b019a03544d88241213201ec03984cf25fe25140f0819502ce1f6c0fd9111070e0b3a84cc05b16aa06fc0c9903693632ef402d8b5519ce05e493784c30fa2112c946479b826226c403b807b00e607840f192fc8df72ef402d8b5515f2137c6839001131e22b40bc851181ae07dc21d91dc89bf03fc07884df022a) (ReplayFast.packedGroup 6 0x2dc67381051a2a493c43d8c191a2608a485493e1009611dc07e410580b62d54a3793b923863062072cbbd0d2a016c5aa8105011e341c05bc6a514e229b472e81ea811f016c5aa8641177a1a5404788cd21d222b43a78991264645cc87d87d1016e30640cb81df27ea5824066854d19ea104467f937519cd02de04788cd0e9e4c8c3e888ad0132039467a8229016e339c872844d08da4e0c0f6821d062e4e4a05bcbbd0d2a016c5aa8641011e23343a79173264622b404c81e5238207ea047c05b16aa2ef434a8099011e236405b8193032e30640728cf5045243e4082c4af19cd03965de8695218a220443f8ce71a2659ac68a40b780b62d545de808f1322190488881bf00e202dc0728c1909be016c5aa8bbd21f6340c2d68cfb013216a467f815926a1039602d8b55177a264487d85a511b2239404c81df27ea0814b0480cd01e233d41af815a816f016c5aa8bbd222219040df808f132243ec47285d90d5202dc67d80e52cce14043a78cff113e1fb44088d13020a30640ef82072c12114c9dc8cf4820b14ec02d8b55177a43ec2d28641013204242ce86190c3e209ca5087d119ce4f2464e40b780b62d545de9111011e026405b8c1901d633d4a2e84011a2646ec63340eb8452522a05bc05b16aa2ef446c88e50132077c10385dd2c12114c21d910119e9023e02d8b550c822ef434a809912e24c8c8b984c3011e340c05b9111037e01c40728cfb09de170c29586570a9103965de869500b62d543209173098602645368a712626141467f90fb0d4e16fc29d898f020a15dc45680cd01d603940fc93f50046079460c85e52942339a05bc6b3177a1a5402d8b550c8245cc261809914da29c40cb8c19021202dc67d931319fe1a9c2df853b0b3e167408285770aea1ce430f80eb01ca1e748c690fd0d1902de04c805b16aa065c60c8109032619042e1851f122a088410c822919ea21fc68a886f2c96195c86c408f80b62d5404c808f19ea02dc0c981972692306205bc16719f625c49918bbd0d2a016c5aa864122e6130c3e89111037e01c42a4805b16aa275c63383fb1939023eaab816719f625c499187d1177a1a5402d8b550c8245cc2618415131e22b44c688cf011e1c1c2168cff0b52133408990eb0c1e06540cc92690b1602dc35f41138fa2205c0898d12885b20d45de869514da29c4353885510b21e743cb843b222e07ec2ee81e5085a306220ac835177a1a5402d8b5514da29c487d85a919fe1a9c42a88590f3a1e5c21d911710e6114caef92391831023e02d8b55177a026433585350a6e33fc35385c902b215dc06680eb01ca04bc46a9095082a345435a88350d1a185430f85e50a56023c931441580b62d5404c887f19ea4394673924f26a230620b3cbbd0d2a016c5aa864112e245cc26193230fa24c4c2d68cff21f6263c45681670cd607ec0fc843b019a4a320b3c05b16aa2ef42d690fb131e22b44c688cf09da1a54320897122e6132499187070bb21aa42cb8aa10ae602dc35f81e1032a059c0fd897d21d623143e1841510d61dbc407872710661fda05bc0b1016e04ba35fc5d9177a1a5435480990232016c5aa8a6f14d6223c45b86bf0d92260c3e086c28d931a54354876f0d8725f40ef80f88d7f1904354872701f2065c462457380a606640df455d92da233c9474131846a420207fc1ed0d19026657c80990b4a03fc8e68d0d0b7216dcad78cfb19fe14ec3d1966881ff026457c8d07026234342db8cff2b5e14ec5de805b16aa03fc70e8c1902f21a9c2ae8ce703da52840c5852f048236c22aec09915f204c468685b719fe56bc29d805b16aa18ec07f8bbd0d3205e42f7897711be16940f2959c8a5f20eca50844d08da573a098c05b16aa18ec07f8bbd0d3205e42f7897711be2be470e8c1901321694a5286a10262344c3608cf510fa186c8c98d15085b48cc67341b98d325662098c6a1013216940984099813233d40dc8bbd00b62d5457c842d19fe035c2ae8d130ca63274221817707ee07dc46a88d911b622b446790e912be24ec0de807100f601e467d8c670eba384c68185371052130c29784eb2a72162409087a50952114c4348b0f1a29157664e8af900b62d542ae807b19f601cc03b809919ea10145de842d19fe035c0dc80ff14de29ac221817725b607dc68388d511b2236c8e688cf123643a44af85c1076a4e7c681860f032a14dc41495390e1603cc97d455d813233d402d8b55080a2be45de842d19fe035c64e84430a8705dc27bd17d03ed10b604c8cf5037203fc5de805b16aa2be42a3905119f610b468386492786340c27b8d13193a1014276807b0c8a110c0bb81bd119a2344456891912aa07dc1da850d0a1e452c06a86ff04b24aec26944f78372414467d842d1a0e19249e18d0309da2be402d8b5500f619145de84f7193a05dc0de88d112aa47b227bc05b16aa026426fc38719e910b657c805b16aa06e48288cfb00f6191404c8cf501fe2ef434c81792b3225dc2fa81bd070f0fdc64e409983722ef402d8b5515f20e1c67381e501321a7c2ae842d1a0641440988cfb00f6137c11686bf1832065c96093a5248a59b43f68743102620ac68944df977a079407f805b16aa2be48fa90811a0e344c34c89bd2b3210ec4b989552a12452c633442d8d3e16f4098c0ff15f2016c5aa8bbd239a1b1c683822d1c3a)) (q (ReplayFast.packedGroup 6 0x190434a913d28d629523e0c4bd27c22ac2246caa91066498492983b723fa195c2469193115a263c55b87c115391236515887f091a28c2930c1b70ca647f492492611562494e517925300b5498632991fd0336016a51fd051153920ce41984bd27c22ac420a8a2e902716a440948339552498425e8a45106a4f8435a8a3d081628340f991930d421a9c4568a3f1472263c4195261948606dc9309249145e128c558526190fe28ac2518aac956712f49f08ab2955b12f49f08aaca4b712f40088021003a005c9f08a14891b0044010801d002e02242468e3ca4a70fac64a52518fa252a2926c36b08aa3f5a924c4bd002200840c3945aa48b077c91ad0c122ad489e3ff9226a45320ec35b81ed25d11fae226883b097a004437880210dbe21640c3945b0fd54386870883503e53dce7ed947d07160e547b952278d62194ca625221a8d600448de51ff8572581a24ac229092947f63ff91ed8d6e06c4a6251e583be498495850a18ed61c143c690a12801478658e8c5101ee36426fcc6791bf1477634a9064a3af115c6a3507b832e41ea166c2cd23a3262448451cf865a12c20acc12b06a501ce03981589367079432284c501ae05e44d951c387ca47060bb8ea6a37b00840c751979c020a347a146bf834a1afa8c7c969251d45fe243957ea0ef41dc88b517d890a52c28a7c8352b2129ae03d8a6aa2670a147df46d78372026438386d687bf4e5c1ef4e3583360dac71a51238096474a81bc1a5044640da890c9590ab144560d281070431441e0bb9135217e43626f3c07b0c86065c922881b21a1255e350962692a305e434c864312a2458440d8815037a379cacc495192a2255c3a785f5237943fe34c864523c20262845c7e527c2209428d908aa1fb06c43ff91cea1f703dc0f550f980f603dc92292150e8620ac3f690eba74a231433392c094d70fdc535460987ee05ec8ab458d8d36077c35685370b565324960858d0c12238c431897aa1b3191487f44a38d3205e422f962b0946275a868c0f70b5e13b40cb92492229426634f8232834f17140d3507b8c8a01ec92250478fe2411cac25055849a092c15f48c78bb2231a825c69b01ae077c985902ea08f06849d2502793ae128c48a49ad935a57e278cc3eb22c93c460ef89bc9dfb003cac994f69ccf11040f2930722ed39760ef85dd0e7e081a709c1df01ae1fd495981a108ce238c47288ad124a4fd48b88391073a0f1a701c5250bad37ee0ed84389bb33c4414f8efc896f11c425b4db1832e177485f81be9b57246446640ad87ca02b23fbc6a50bbe4f843f290a9104a1b3c25e87110096564c31387fd0ff257ac37a918d0fed369e1f293649a2b1b944048d1387060f62683c03d2469340e23295f2923b1f4c1f3891c99ff062c76e4cfba142096264ec3eb033632568c98c67a17e44421b3c36729fd306604d823c977b1fec8b64af9830e17ea0dac017004206d4a624aa19f260a6c7c44a6fabca382a536d18f28b529ae0bd922093af077c31d95e0815b119c3fa819b10620dac05649c58c824bca469c8d324cd087610f821d0c5e1a2c9a341f3803a00840f992e8938345dc0f28441126223748ac410182fe04024ddc5b7257925be34b896e936301e48ce41018d3204024cad2a70951260e11a934c929703dc9729530929301e44a0c1e72095245634c95de91871a6c95445778c7615da45bc7f50342116c21e883111530dac89140ad83ce02b2450c1df2665184e35585af00f6184a44fc6432749221e302912090d7191489e48338b5243ea409c6930d7520462769654901f1a6caf947f78ef221523e0c5ad200102b605691208f43014c283808313421d323cdc54d1bf51e5e2b491d28edf1a3441a907e8df71c4492640858e4a0a4c37d4029837600a404247478c9e4332393c8a101091c2639286fb80ae376236ac94d11520212364c6b51da91b0e3928dd88d7f026c823461f8456125220dc1a90835172603c8347037a453c254457788ae079cb3b45758ca2170497b929e8ae7259447191e48ac7512c64a455d8cae48a22a4c6570ffe4b1a280c70b09a2137e95d82588993157498944afa4a61a2c1794495820e52ba216c45b07d64d3a20ac69902f2115c21f882c882347cc31843878ffe196cb419178841b0d9c04d815683d706843fa84670419059e27685af0b1d056625d8707099e25144a489bb0fae1b543e1889d110d044e2418708820b116c2308d1e816f1a9c3d19146813305e48b9408f8d4a177c85487e527c221540258563256d016e02d8b55177a125404c8bbd011e343435080b719ea08d409891d5221e47d436393411a2633ec3198d070b4a171467f86991a064c4c262853709da25b44b989c1119e25544af87470b1655c48318c6701e201c4066836702ad02de0478d0d0d42026402d8b55177a02dc68a91d519f6041460c822b2afe47d49a084871a0e33fc673931320d6464a082c0b71a2a016c5aa8bbd14da29c408284531c7a344ca588c9d22d6341a082cbbd03be016c5aa808f1a1a1a8404c91d519f619141c39332816f2ef402d8b55011e343404c80b71832065c0ef845f040e2394874945d1a2652942e58cff0d3644ccb1540b7811e343404c822b26fd023e05b8cf5011e341c43f8d151102344c072c7e50c9a456a05bc08f1a0e016c5aa809914da29c407288d5212a) (q (ReplayFast.packedGroup 6 0x27e45638a0312d61ae42e98017003a045c55489ef0d72290c552823d116125ae0398a850d72174c00b801d022e2aa44f786ed0dce378c3de896b01ee290a4b5c5b11d42290c4b58ace94072b1c219c9f7140620ec0f6846d089a10d421986f10042450c1c04a0395322b1c501887f159d280eb3589f692d716c4434896b0f8127e605b89f780e62a124f5c453256125463519478811305e498a407380e602245634189846a4d02044c08912a206224f0c695227d276e32c84bd097e14a429580a12a1d254643d945f159d0626044807315522adc9e08a09145e102c25e80110042492435089db03122ac45678ffb148608b436392130b4a542c54e81791d5a3abc283895093b71a8435890e0929318749a448b18b5639f21eac223034a22c20c6c223034a449a044c94907aa2a6403980890dbe28bc2f084bf0ca206344ed8a0928ea1a424edc41510fa290c567880723d9063602d887d159e0634504819b24a5022655883d51532252403980110c9612f435285fb0042061c43e8acf0816022436f494980e62b1a463c4bd002200843528af89163123c92343d587aa01cc377ca990dbf2b1c23dc881156d0f560398a990dbe542c2058a9d158e022451781e5087e190c0088021141210149248ab103121a640bc847b0bda46041ea8aa50a0a141c4f785cb1df11b7e0398a99158e1a4643e8ace8b0b08ac9a0447b8d3613142f643d5880a01ec8ce43838d3648f20f5c647080e25220e8c22b0ddd063620580898d6a1a8441a915103e501ce51c802108161bc41c18aa900e607441ea847b00221b7c0448a0514b22ab42f3863b02f6063451581e5124611044d78a690fa21ffc24a9149104a45741304089955201cc0e883d508f62aa41ea85b103a212f49f0808913ee280c34889f303ca05fc220858481132aa41ea85b100e607ac4f0808914a2419450e40898b6212f49f088b12392263c3a788ad0c82008420586f10706022450981e5025e06e40bc9135019a1f445298451251902262d8864125220044010801d002e4194a3695cb141a231c0c9819b011211dc8e248c78fa247244c890e90c8212f4a4490d92212283cae18a1e91630044010801d002e28548328a5488f7282c55f85b114621a5423d43d587aa28e4567447ba0ca298a10ec47b0452041c10e44b786d63b4a24acf731fb60e341cb8eb887ab07ac54c84b707aa27bc521849500b516164589000896f276c517892314b90f564ed807315520f5402d84b713c21fd40cb846503ce20c43558aad0bb218ec92788e311ca23ac4bd88c513aa161443644b78fea065c23281e7106201cc55486ab0c82465447188eb13c2275443695e9118e1f021eac3d513de0d7c25b43d593b611c4101807303a208e41af924f11c624b43ff846503ce20c443084bd097e1b9c36f84b10876107c20e82c706d20f641ea861d04de20ac4f58341027a050c295876293d71bb437387bc93b728240e8c9f903a20894910947288c74f840c741d19486074451c846300e6276c0d08ab713d61f0251cd45f13f10ea67ee8a3707523d6a51bcfdd073e3d6a231c46108c629124fcc1eb153107460e8865b00e607ac554801d002e27e44f48a6728ee47f451b8117047a36ba4fcc073156e07ac2058a3900da1bc401089f8947311c40364a27a5164ac24fcc1a90ffe344a4fac3a11e3907460e887c093d74a6c0c841d18bce07ac54c822f002200844f5818f03a127ae0f58a990bce27ac37386df13e3026c87849eb845e00440108dd1031e4a5a4f0c9e114561a6455649e18d2a1a4492d49db83ce07945064833845e12f400886e70dbe4f848de9287252e07448788dd08d7b1a2c42a407383d62a649e0865303d601cc54c92490d7a38e451e46bd955201cc0f58a991066276c29b85470022492401081890d62102c355801d0bb21a5c651822d046a283407789e103ca05e42d580d7226a391c46a86bd12fa20bc0f949db8ca638e44fa483380e607ac54c88330d3e42041168a429067194c71c8a38894308ac651407383d62aa40398a9919461a8425e93e103ce080c358840b046a07cc4178835094220cc92d8b170d361232419c53703ce1aac34b8a27091a238c92789f0894314dc0f386ab1406276c5058a2711c65582246c1972a5101ce10186b103d6102c25e93e119461a84a528073091a172c4ed8b1703e6277c41a869913e21194b2889e2891b2a3c11a89ea80e752942d286a1097a4f840f382030d6220342058aa90d560044010801d002e12344ff8a9f032e176431d92c103e6288c47188e5105e1a6470e8179115a1d3c874913912f6026492581bf0a7200b4039448d83ce28240cb92c111ca43a451f87c121b205e451741eb897a12344198a4303ce12840f5926113f24f849138a03032627dc706843d11c622b48ac89f2a4c307ac25086b128ee016a0f5caa9091a20cc52184a114121ac40f3840b253a1a840f9883524c203dc55287c1159e28fc31b81eaa53b28bc3e08603087e1a6495489ee8943128455b4833894212345048833156d49864f790f315491afe11186be9067089c65144a19066290c930845703ce21fc94d87c10322064c2508acea5372aa42d285ad0b622a74a4089eea4c31234504483390fe47bc567448d9066498455b8833091a066c43f8acf2362016a246c48d24b612344199261155a) (ReplayFast.packedGroup 6 0x3d527b8cfbf05323dc251eca3d256546a611281a52c82471a4e9c59b0b3a1e9407889d310d9466e1bf93090f96457a288c5b7200205fc4c788ad0a21465632993c292c3035c46e8961244a45c28aec70310be433a8a1d56909512ed65da8443087a2f1a5dacbb5087e32aa674cce918361154614513f87c24932899c3471635449eb108f03072e3cba7e2c1df07ad3d5e31092ce9e9f3f147a78fbb07123d5a7a7c3a3071a3d3a7e2cfc51ea20e5c7db511f8d4a548283ad49320ea267a884c44321e305fc8ac90e1a0d64c4a867c7030066133a866c6ff05424092863cd75098a365285ac7dd0f9d15e63538578a13705fc9b5508187ee4702839c85b0d4e03ba832c07327121ef2826c12115e242cc1a6447588ea016a7f6d30f265618d431d8b8a9b8b0e6ca7d83a89b2f19249ca47659b8a1d92684cd091b4e365a316c8d50c0e18b27eed3a5258126c60bb83fb13613be677c8e0a9fb709d41ee4f9382fe05dc5b64f8d8016485a7b9c36b19e53d160bb84f780f613da3f3c64d1e8a1f9c4114ead87ca3ab27adc17b17a13b961ff817b0fa63b9279ecf3d22053d16388870f2199234e23088d32219298e0f2869b14c6235489c4f41801a029a64bc6951331301608d8e0a8def1bdc64b8c049e7b1c3c4154ef99df23e6a798d1d5046d06be38c81ae8c0b4bcc3028e3491a7234c4984f1b9c2e0a547e64ef985423d0a760c5e52cc13ae632d91029d5f26b41ee4ead86d63f52088c48302213a8659f8ba9190e24546004e7d842a050c11e4e498a3a4802723c345057d390e02d8b7107e635a26edc76b219d36fe6df829b1bb539061478898926b24d4a154e1b8ee6504c391890913121eaa70ac6832351383e152834a8c47177c2f286230c2a58fa3a5c6ff05121c943a54e0982a6052418545e18e5e17826e2c7110a5517862f185e10e1a4b326d7c0530242020a6b6c0432c01344e01d85e10bca02f4ab54ce18c2a539a669c72b281e56343d64c5f87463fb2200c40118bd2cee2dc8d6c933718dc88f439b93360e6c6e28ebb07463bca1d4c3a91eb63f7257cc13104790ea6b2683a88737266c6e2839b073e3b0255fc8fd13512aa612c8a0b201d13ce3b984f295431dcc05984f3a83242d412344e189c24a942794a9f8f5e4a1254ec6f90e46264c90e874a84ab073412a9218951321049c34a0f8d32594201cc039141d29ee32396148d23191434849bb8d2626ea45bc3e1116d140601c8500841b08bc10640998c76026253bc64921352246381889094a3129479847938e0a1e4a269c70b09a506e631d81b89087210c5284785a92201ca065c0cb0f09272635189c894eb466c0394a71acb24b62534c6452421299e25d92fe94c71aaca8b4a598c9e4ae2271d50709c52956320915694a3200c93e440388062cea522c69d2a5d28fe22f8ce089a700e42694a3d8e7e45c251cc7fd0e6a3742513c695144d28ae3d9878683a709e41ee40fd834a074c07e4a1f8342397250accd310f63332509c49f0695283e385936f04b1282e38290248fb31c1c3ec4a05940a282c82682a50546383a505ca051c123e241538f92940b2814505828d051e3892505ca051c2a0a547df4a0585160a4c1488e1a940728145018f1b05160a4c7aa4a05940a2a8414b829f1f1928167a08f3d054a3d12501c283051244ca4fdce431c920e3472049f98e0a50024fac39513e927de1a590c704d1279604d889a90f31eec0d2848f022a21e4110862b23e1256632d822524e1221e220836b08c2079c0d083e52be6228433088868fd711aca6546918b5e492a098c6a10d8e595c32a823680e727dc09880730d2211bc4f28ab68d2301cc0989495156d01ce4fb813100e61a44350880d15324f043f5407380e656044fb447b8c3646b2039c9f713f60f44538895902620fb403989f713f611ec4fc81dd205e116c3f881a111ca24941e389ff86d2563a4fdc9590d231a44098495992b22a624f2c88115312566098895910f627dc2378ace92b327dc226883b00e62adc35093c1046a21649248a09145e27bc3e88e1d156101ce0398a852c76290a458c0d71c911bb631792328cdb1fc40cd897888671a949144233890e07b48b6862f043504c62198a430cda1a8409886ed153104c6336823324922ac4517866d158e04c44f786990cda2b1c11986530d8216944588aa913ca27ec29b95a301ae25642ac8789228d27ee4ff92e11c392796554866d141218ec0bc924b147d22c63768ac70cda194c358843300e62aa453a8a1903be4f044fd924914f618ec34c81790d4204c40f986c113ca20bc2d2848d249629e48288a768ddb01cc3768a031162496454448b1940622c45674a03958e19b435886ed28ee124c219845f0f822824a528a030b9628bc52e8aa50d365942501c237194527e635884c10bc21a84a4146ed8022008400e80170dda498a458cbbd158d20ce0ef82088ddb2b1c51784bd27c22ac4a338a5c886710cc03986ed2c7629f2376c073150a1a84914466d88662ada333c69f04564202219cac7086627e45528ac71162199c0398bbd1509199e5548a4300e61bb437387bd150a2b3c43f8a990cce20cc504466790fe2a642d486930d5619040cb91c9131a42544e78a0300b6119c81687f50416199c336932d12f1280e1af8197145e077c10280f129b925ae04e90729163)))) (q (q (ReplayFast.packedGroup 6 0x253623591009283533c2e944d1800e1c0c4a684d08a5f2fac69c8b8313a614bc0f58d7f12824a1c8858229162e16dc8ee8cce9283274c0f58d7f1402250422993b8940307ac6bf91250d36333c62384411a0636724e9c1eb1afe1a6c2978b811a6e274ca378d9925fe34dca378d99221608a458b8ccd088232124e9cb8103d635fc34d8c45120a341493388e3115a44e466649598b4622f633a868710b114be45e852f1a6e34ec43d92f6917b486479e452f83d635fc29788bd142a51bc9dc845312822d1c5a949418d364a749a188e3115a44e466748bd8a5e2e046828ccd02ee248c4438d9928de3112297cd95224a2e1a0f5c547220607ac84c8d9483d72e0c5f592e103d6497c2a391031b36062c4ac817707fe3a9a0f5c1eb25c241446b941eb928207ac1168c4683d7250445e853b03d6151c8818c4503da11b441d844d227614ba4a0c8bd0a7607ac970869f046a4f0c58b861920b203c45c18197107633840ee820511ca43a486c932b17d522f6970822d188e4b8434f930f23f616943298235162e2e0c5538d8883d74b848288d7308a24b841168235140216f429d919527861864319905901e2517c5c18c47162e01ec0cb81eb117a34e40f3883108ca274a45ec7ef1b3507ae69e8d9f128207ac1f988bd1a1528069708235162e114411690510d4e151c8818073261e47ec2d28a01184647145978a3b00f64b7c624818b181211044918177182e37acad380aa940308d458b8a011706194c322807b032e2a9c5f18d331b16077c4188465249e238c4728e1919912a9e0cb86450d5e13b487c4a0180e608d458b92df154e2802987cd9b25c208d458b822d170636246f38c46a55b03dc27685af25594bfe682892319994b862a391031b2941ee1af9332954f01cc3fd865310561d0c83d8aa725bd32160f289231362341487e8c84991305dc86c48bdab4e32223b2cff3261e3fe2298c7650a6111ce23984b0826b07dc45e8134965f2e041168b2ea38b2fa41168b9aa20710645f54f3da8be2fba684c2d72bad106620c8d09260247bc9a34d099afe4bfc20c93010d6a102c353883503e61a9c3d19347106a215455796168833342497f84191afd24161ab93328833517c5c38419188e08944824419970e196c2058419035211c4aed87ff266647148818f3d07ba4b8485187c904f20c7c010903d0dea4634aeb4419999e11040f2869500b61184933836b11c622b449681fd08320334163835708a2546297ec92b2219342697f93491a124bf29a4d2ff1afe4bf45c18ccf23ba4ccc1af8b17269216e4ae08d72a66711c49e252fd97064a1e02d8da7199d34265c19301106a0bcc6679347260238f422992fc970f4ccc6ce4b858d4e11443d194de968f2d1c5c2946f124e2cba50ac6b9170e28546848da726b52e1e9438b86a69316c46c45347a68e35828e0c44f23814d1e4408d9aa6034c046ce533d8b4601ca999c87b1b354cb61e88ed49dbb05dc1fb8edca65705dc667530f8b063a4a89dd13b086a113418b84b0a60f11343d191c126b20d5c169908d06114bfe97f8d7ea60321fc6b052ff816e34e297ecd61188e2fac97dc44324954bdea2f8d3ca21706c423987ff07ba57fc10f41ef85a611ac9c9842f107621640f7905a8ddb1bb488552e990824b9a6f3c5af1bcd4b9e0f686b7090e48cc7ab9052a5c306a4a604963ac2e52a247cc1df07ee05dc3229332908b211447c44df80f60fdc4b1813489a7137c26952d98cae0292967d45b0ad24732966c303259a056c1c0c03f2c1903fe35b838106fa57143e680fea59b092c181938b02b54b1e1418f90a58b00fca794f93808a58121c7c25104960e3a65acbaf168a32c465a8caf196605e49084f5b9f263d6c59052c191ae10325a0c40108060fdc1fa8b408ac74b042b14a4d87ea0fa4526440188062d342008cb8a58701cc35992e898fb31f463d52c1910221f4647480b83be4ad23e2c7c51015226642b8898a57b051425c4437907610da3d0c02d0f414aee0a1833ea57355ec7c352a9855e1cd4ab752a7897e13042cd8072a547053425c529fa1ce20aa94ecc171812369c611529b865e12c24f5c197037225b4258909513d54a2e34b899a99a31a9441b87e110b1285650a8cd0a50f21ec5c2527d8fa24f22633c1df032e319c09748038d5614dc0f2883112f91bce1d28f0a86f31bcc401802306f21f3a937c177110d007e007801f031d498e00a8009031d49860bf8699290e4532929c17f02ee2d7a926d0e7104d256666a91f5199d241623b890512b200f40d29377043e580c0c7805d027e4f843f2882505761484a1051a988ee46a2925c6952be5491e2328914926b02cc49a9644a47b20c40f3846526f2493a913cd4510f6351a7dbc65b1d9b1f448814ecb884e4c945014eb59d6a3b2c76683951f6d3b2e1d083891d953ad67a893e51d69489600593b29b730e346dc52218352471290ccbed10f62fa290bcffd1dba0eb47b651ab83ce46ac9335211898a16cc93752018cb647c6881805a9e133e34af5933c8a7f1fec29f4dd99e1237647864f09a3e23cac1428f08a3e30a241498f0288f711ec88751ed9e4637d41548f36a38f065c3208a26a38320ec35395b09e3f2bb42db8c809e0f3c1c79483891e3d44761f3911ca37b1fd447289251c693dc636c86e327193d567b8829d0546) (q (ReplayFast.packedGroup 6 0x5fc86247578ea21d5c993918d0bc640e442a4b6796ce32b463783f71362071e03c81dd037a071c1104c17887e305a416d17903521ffc1ec83dd1d8209bc13c9327070d12668138499093b077c34c81fb11b243a431d882d093a455a834d22d20631f448a4502f8fa247c27dbc63727493cf6a338e390c59106e3ff841a9e7716f48f44a6780f6299a71ccfb700b5125e24484969603077c31d8443160124ce4999312908b06a43ff8844992b1fd435692b30342423a044c63b011111160cd83eb23b108ce0f684830435069e92c8e391e76069c119844522a2313a222c1a7088a40bc71c84431e7a05fc8188835189e351464a8c8520af1f445f150319e7a069c2228e39088640bc0bf8635106a08cc34c8c4f1a8a519c2ee84572792016c46a88d9115a39743e8952b119e25c44c7860f17c61e948b986bb1b0a49a426185a50b66363c6bb84ef28fd40be71c81a7088a124c627932d1e77519c02d4445888a3cec79e86351c7220d40d38c951a8a49f45f14f3d834e368279dc3d504653cc60d282231c46086433c81e910b2215404582fb02ad38e60d38cda9c3318dcab24c95963635146c281e5087e16dc06b93ba96a7265c3c64b018c1242fc8ac4233a4b208ca4e9d133192112be11584ae8467069c5c781a72bee05e4119869913a64c448889167119a1f4445690bd087607ec0ef8c4e93a7016c0d385e7031657dc0bc8ea7046608ac31d88350336459498a8c950fa2233445689d3176a2d4c58080d70d4221543d18d309c271d3c9894d9b8d3e16f48db42338466069c5c78d9b08a6367e8138c4e9b3744b411981a700b62e3c2168c4e9b1709042574233a362069c69d8493046534ee6a2805b193a2e3a69bcea91e6617a479d4d33a35a1e6488b4d258cea1e1a43bc87710ea18bcb164c59891e0d025a9c69916a5315e91984870c5e486a21cc48703da10e25a9c1f709ae05e45b24ae997fa2ba462b8c590fd716ac3f5456b83be4ab22b0c5610ad61a3227dc015034613ea2d6c5ad1e452cbe1849515061916b62538f168b33079488441a796a616b40d3859903be1fec41a8871177a2cbc3dd805b28ce32a4665843f11864ab46619051197d16662cc8a431482258a0d3c5990ff620d471e887108a61e940d3805b1d721f443018d0b95ce2bcc221862c834f33248798231034e4d14264903b28ce239c6618ccb231e32fa264cc0d187e310c61d817f0991329699389ac8c5b077c8ac862d137d19ce3dd80732161166632d87fb0d6a06942cc9649223619cc318932720f116b624985ad194a47bc11e8bbd1c7a4a14229848b0f76016c6648d0b181a59740bf83e12c41342ea3392e319953326573946715e5329e86e9282994b33548f78ca71895308e1f483e118b5305e0f28455182d0f067ea8f9107823fba2d6cb531992329471e848b1c7a114c9428bbd0d32016c3dd83230672308c68581df20760684a3388e3032232a466588ad0b4a16b426b8cbf019a02740ad4d0b80b61a646138c0d2cba30040f2843f02fe51c41f08c1711aa2364490891b230a0f0a664cb5307aa312c66a8ca7a8ce518c02d4ca5906a51943f186bf0cb61fec415818d251132160ef869903f655dc4d74c49887e110c6534c23a50a1eec0398e3d066a196c3fd809b104e0af41259616982f45648b195aa96a747bc5a94c098cae208a5f1c7a30bf12e1e084903096a7518c5c38b3316a638f25c3ce3d08a6409c02d9467169527462e589d096bf496402d4b538ff645b42458c27168f327402d4b2f8ff6122c43b87bb00e658c496b4ab180f616bc0994a158d56191c99f85af09da232c46793a30cd925261fb957c8f63151c9d543c99b3601b46b08ab10792252450a87b1188d28566cd806d1ac22854558c87d1b3928566b08d9b24b2016c3f883ed2076116c0d088e5124a0f1c1b48a152b1e34e250ac927199d14be6cd852f1ac1135e0f2843f03f9123629d95a90f661ee4aa486f5207a135a1e4c48d1b360f2443e8d9d088a20d4179805b1a7211546cd848f199e4e6488e444583da121c82d43c9891a2e0c6cd840512921a840368c4703be065c43e8d9d142a016c3f8902f08b623948748925088a0f240388263154e35cc8a7933f00fe2c5c643836305852a9e7989212942b366c43e92591b39274e0f6883b0906598c350922925ce2a243ce8854930704549c89056929312346cd852f91023652246c06d1ac107ae115910483830a0c7bc406d97d607040368aaf15624f04a378d9523522e1a036c1eb1afe0704249848d0a5e2c5c62393c11b2a24140368e13199d14beb0881c0891b517c6ce444d8b5236520e0cbeb091a14bc0e0844d17051fae06b869b0a6e568c890444d83d635fc297848d089a2c5c350846f08d6416c0ee8c471b3a065c2c68d892a7e35cc8838cce889b113411a87ea891b14bc246822d0d42484c8f381eb129228542e84949929238e2246c9d30a5e1a840f58d7f091a2a9c5af8c231a66260c0cb953f162e3494322807b194a494c8344aa79706123429781eb1306517c6238197162e35fc6ce8465265647924c1c6a113063622246cd391706274c0f58d7f154e2c5ca2f8d9d10621232553c52f147708d4a454a15845a11dc08a933494031104681448d8d36123462349d383be0794611452f8a5e58ec297844d13a608e4a3049d3889a) (ReplayFast.packedGroup 6 0x144e6458cd5156a45dc1b5808b125e3c046f88925050e0f0a272c9c3149a291a216c08901fa09240db87f6849321fc6ca40fd8942092404491ef01fa10b435287e50fee088c08391150d16296442c8855013a0bec1828156885b124c98040fd95661adc6cc8abd1b061f94854869b02ea13646a1843f218a23544568921127613940d286bf044633640c18eb9191e388c07e808b1a2210b4865845306d612a41e1828d1be113966c1869b215205d486288d921d2235449093e100961f94352864d0bbe2e3466c93950c0a05a468887ff10461f9c28984e489b31f9435284d88c0b11543024607abb651dc4e144158b3a01ca124c0890cce151c35b91ef0492272435187e515662f8c34584150b33088c88a4415907242a43f2864d0bbe4e54ac98169231a439c9928822811f1adc0f6883b011d092620c8d98838f1a6449941a7887e230a089c4891dcd0226089875701121a6451e81a70caa4544b2b84e10b4a27642c68d45189e2c6c21f8cdb02fe456446a88d9212a56fc4b885991c19069e0898089082a044c30383b7147a022434c85e70912069c6a28ac1158a2e3c58d81e5087e20c422c81790c76464c6fb88d51256273c20f80bb0492071c89e83f71362062c4e98611230209bc43684f31d8909266fb84591062079421f919311aa24ac20f8775137a10743e188d912e2273c34c863b0bda1c1c35687d70dae26dc3f987db10da092439481952ca5069e08986070362122451e81a701121d5c34c85d91a922e4c58f81e5087e464c4de88d50fa2299c6bd807b23020fdc66f4a678d4219444c190512cae364c6c385a50a6e1f549408382947b1d5c350962702261d5c04486070c3e105620a858d1b3e2e3a20ac089034e35245c9841518a5181e0448d3a822727643ab80890d321a8451e817f0886299c32a81132c4e595c6278b1b0b4a077c22f915911aa236484a95bf12e2081c2cccd8f0c0e4f0c2e091730b323612533c089171e1264b1d8c4e947b022466d49d98112069c6d2499b86d227623eac6ab25311d5e0d38089099118b633c90ee8b3313146bb458d88b2117c61444e183be079461444c989263b52251c32707b1127660c91a0893305e424c420f81ae083a216cc2318ca0fd464d43eb81ae40aa1e3c5b500fa4f1a107d0e103ed08168098f7905123e620f0c43f230651c20e3c4430d320fdc254893b127a22b43a790e9232645640fb81b9013244440de8a7f03c21f540cc8a668113069c34c85d9041e1ac432994a50112454430182050d5a071c02d81a91d7245e43e8836d105a114c68583c7088618b46138c6f03ca20c49e488d50c6e25f461d85c70b8230fc29b8c42878f1d0c2d28c0d195210fc642817503ae01c42928cbf0c6e25bc66185bd199656fc4a7916086db1ac48bc81a90ffe529423e841b07ba09e41c393270d0a416a0e3ccc9038e0db4a3389c1184d0db63fa8c0d1952077c81d81a1087e28f466185bd0b8e332c7db8cbe838f33242d286a10d3220ec0e3817f0886519c22780b7228e216461f87890fa2035c8fb81f71876236c2e0895f22de310a0e3c83b0d421a64606903b0342238c3a7844f016e216466187d10b1a266c66585c1197d022665186a1294a194c2f38493075e022411b8aa7160227442e281c700b61ffc270836d08860f1c23e83eb03be12745bc910916f50fae6138c3b0b3230fa1e3c36d08860ebc2f3818b078e117c24e8ef516722de21e3cc3b187e132426288691de90db65a584a31819071e2169467166630ec2228c3e81130ebc2f3818b294a169435086530d621a642508b670112016c3ff848921fa06c48fe95832c760db40e381e5087e20c422c90c51b662354318892b083a0da489b41c796c632a4636844307ee26c41a381c686db2b5c5798aff15da18ec9e491890fa22c443ab8822811358ec6568089138232745a5408988ba1fd435683af16c629fc5418ca90c7602241f5819b2caa110c46588cd21d22484456893d078e57d48ac81f7182e0db4396805903c603541a3889304d52d9e25083af294a169434c8b9119ba2c742218eab00b6122487e81b1192626c41a381dd03ca416c5b34eab993a58ec6a34cad95ae327457f420598a233740ef844328ce456402d88d51d7242543e889bf0c0e18dc1028d790b824782216cb4b085a30321d7c17f02f22d2a107c1a7041e0ebc656887f1896335422f84431e7932b66d18c5119ba18d40ef844328ce38e44df43af841e0ebc43f8cd5088658ec6564c1788ba56aa1d7c20f0d32368c66e863502fe110cb1d8d47279243143e888d511b23ae4490892b1236016c1b583e1182e115421883c3075e20bc1418be31926361c35f85111639083e1078b0110fe312c2518b8896032e446288b0119b9083e2f3818b0d32124c76e8ed910fe2e2469f8cd5189205e431d81e51062116489c89c1227a0fdc46a88ad00b6184449589cf1276122424b886d083e12a475587a5058e0d1410783409db33b7434c84931b462e4466e8d470c6a0fdc89c91dd1b4e4f2489e85ed230222b402d87d1032614144c787ff092e35e4342868b0cae46bc5f18ed91026361a76ec5e70316124c11984830362016c78c887f08ba2e2476e8cd49e3306c402d8b9120623c62656c1a51a7e33540f2883108b227048ac805b11aa1ffc244892b21e931be34c8c27181a))) (q (ReplayFast.packedGroup 6 0x16c627845b171e35dc3eb86451141120e0f080fd00b6412c62741e1811203f41e481e108321a7432480fd0906187c360911b20a24f0c8d885a51b1e2c6c35980fd176a35145c78cdb0fae16346bb81e507ee01ec30546b3ac76120a2c6cda508b23512241c1e108321a7432485df0d6203f424986c123ea274482893c30b4a313c11b807303be06a43ba83c71b1e03dc3d180b7176a163422995bf106615cc45d88e7125a25a45618da51a8a35dc41886b324ca059c20e841f02ea32443d28369058e267c88f92cf06aa51543f0830d10122124241458d81ee36946a28d770b1a20c4adf8573117624b4932841d133632421e3c1a9100e122c75741e1878e58ec07e8419078e46c46c2869d2236187c3f987570dae363c07e84190c921a7436085a51b4a14dc06b869b01fa35145c78cdb0fae079422c883109ae0fdc46a81e1233a233c3ea812129b51fce34e911b0c92231c24481b1022a260c84190411dfa365c85187e90fc21bd43d991372c311b5e07e8b1a8c1746740de865f1196233487488cf115a24f490281f7023a12a21e3c75701fa0f1c20c86d7092647d411b8775189e06a407e84190c9220ec848884315862b1c6c288c31b1e420c37a87b30a820b743cc8786878f1d5c92c80fd08321b5c24991f5046e1a746d280fd08321dd462781df0d5e16346c28d450d36230c8b888311b1e235446d953f212a24ac4e788c11aee5774706841d01e2182c308836912fa21b429a87a50b4618acadb89d3078e3242300c93b127e22b44b0860103ed1f6e0c194be8daf106434e962701fa1b5c07e92591b4a03f46c28c4f171e1a6cb1587d7971e05dc66d47c387ee06f23bac95716351aceab080f70b5e13b447188e7115a25a4862865f0b1513d6359880909e9106607e849308323b523abc0fd0daf110c66d4591897e130499e4419811203f41e485910c9e10646a286d719b51ca647287ed2c791b5e07e8da101120f2441a90910d4a2b0c36f94b106da122c627805b034240ecb2388e502ea249479290350fc21fb433991ac8c0b20d4a9588070352193c84885df235e1ebc3f086048d4720d4352911f2abe3c92333c6a520ed164607e84931daa199c2c880fd176a1a8c34a8c4f1a8a115c5c795f319b51a8e04480fd07922aec55c8b8b189a350466b8177110e52c42458d0e8ccf03f42498ed50833022407e83c9090a1062330cda700b5164607e84931daa022407e83c9091e106636f8ac329610db624794b084b71f441d940fd81fa106412d859106d9183634d923489f7267ca49804b0ca613ea303c7e51d7116463f28eb90fca1ffc3298493133e524c02584fba3ea473441182370b96474a226d07d1bf61bd21e6d4b502b50db620c825b01fa02241b683cd00b640ec84a89390f820394226868914b62b2c2218c16889b1a7422691cd068e1a2452d8acb14921f9445b908b23822a02226c69d2c4e27b434443cd9482290c344436d8fee096e20c86530d6203f404494a50d42169430387ff089a180c58b8c4703be333c22192591b3a18341b68d391062096c27d8d89278635fc34d80d722e2450c46a83f512560f3227dcd9d1a7220c407b8573132a24b41fa83cd883a0434643425b9d721f748bc94772bb61ffc1a3882d190e56dc2a492790ea63b04851825b079a20e427d85910d19183622b845f06da34f2226c6a1092611345538c4703be2e0c6678d73032e05dc1fb84432185181e20c80fd0112181c3018b17188e016c3068d9d0cc2110c6674661a09635fc05b8ccf116e34e2306caaf0f82258a303c4190d4203f40448493154e311c02d8b831ae6116c3228949199d1136347869b0d8a1b048cc8d7e886b3ff47b683971fad106604484192ba6124c6ca94632601106604480fd083242a40ba80e5086a21fc02d8c512c8e337221ac0e52152124c62584d9092210d402d8cd5116e34fa21ad0cb19b2344489f8d428833124c20c93011b29106694287a5086a10646238ccf00b6068481d88e511ce24944b48bbd0f7634e46c49035089a183221ace3d08a610d432d8aad155645ea21ac435188e333c97d8b82886b062c249823b199a34148e18b80885f10bc9aa843489071bd481e95d6821b0da4adb40fd811203f4086848322a21fda27bc92300b5120eb1d91ef162e4544a5286530d6e120c3ff81b121fa12240c58d9d1a7211645c18ccf190e05dc03c8db3232237b2241cd9d170634e402d8923199d0fae11391f4849335e406b84f6821b03f404483eb049221fc08684831b2a1f949004483892609043fb8ccd1702062c840410d9632312455683b71b2a42a486587f71a7e42a40ba8cd5156a45dc1b583e10cc2043449888dd03ee0474746424987d6022426c8248822307b4241966302210fae07e80892c76181c3f280e50fee199c9008695215205d4ae68d47218a115446a88db115a24ac4af898f13324f842618cdd1af24434aea866907d6361a333c60701ca368a330c3e108aa56ac0f089390cc24bf2303c49323de4c046cc451383ca26c2272d0db0ce504360c18185021903f625080fc885b08ac8fa40fd81fa0224124842d10fe144c85493e1097a05d43f284d90d6e2e240d286bf0446435c711860709ca449c64d451390fe42a426c83b7219611749f084bd0fee069435f82230306435c6118e230a2634fa302cbe314b1) (q (ReplayFast.packedGroup 6 0x2241088d8700ee096c0d480f303be0fe422181d10c921a742ef80fd118645c446a88d9212a254c6a38d791b22115caee8e0d0c8616d427a84a90c1e0d141a381210d8a324c286826f098642240e685fa842301dc34e80f32c4e074432482111a8e35e49e180890c86115c0ef820307f2110c6c891e10b5e13b4aee8573132a56fc47388ad125a253c4b494ef02ce19a432f8539083e07f470d812722c1096e04480f303a2351c0f8c92700b503ce0f880770d3a03cc124d62715cd07c634e81f12a7e01dc0f8905108860744324869d07d6310c61f8c2718a21a6c06b85ab09ae48ec46c88db0fa2246c4af8829098617ec0ba89a316bd07c604483f90886074403b86490d3a03f40f893c301e6290c61f8c3b184e3144520869b01ae20d48a784d70c0a296446a88d9115a016cb2e87d11242246c4c5893b08aa0f0c1d893dd2b56098c1298e47180107c608c8077092607c41f585d1026107c603980770d3a446c3248c51148220d48488be30fc219cc4388805222e40f468441d181e620ec03b86490d3a177c3588089016e21f436096272122074402d83d1108606a45678cdd15962c746288d8708860fe406b81e114b2174427a86f505ba15043d9868d0f0e07c442784dd1cc90746044887d0d3a01dcb1381d113da27bc8be8b1c83a302dc044887d03a2092412d8a5d14b645f212dc0b7011221f40e882490886412c5528aa322f9092666e8d870886412a0e8c08910fa03cc52181d0842301dc87984d283a33144520917c81e70fac03bc69d0926084455380772492296c306407784221a742498aa70d3a084478a808903a2230412480f310fa01da079c249118205dc04483f9236222a402d82512b2612dc540407782ee022432383f9088613f4324869d0bce2b345648d87163a351c34d80d703ca44e489e919d11aa236c3078195033201dc467895f0d8254fc2d28d910a6e5544a9e855901e61342124c8c101121a741088f1503a2492432486b125d221f40f681770112191c1fc844309b6177c5658d87163a035c0fb88d9123643a4979939f00b6064caa5847f108611341b4825b272d084612482110112191c20281d11dfa4924324869d01fa124c65f87af181a08c466e8835111a453c3609091046e05548be8ca908ae531c4508c5d02ea4feca2d47af8492074477e92490c1b0db440a42498f5e110c108817701120744124887d0c19092612487af0422022432381d10c921a7436085c511f220d4408805b2a5644b43d28453129230fc61d8c43184e1a6caad928e91f3074477e924922f918360448647080a31446c381df0c1909263d7821103a219240448493046e223412447af8c921ebc108808903a23bf4454824990fa0922454d24906d909262218177011210146c38249163908465a58231042202240e88efd24922ccc5c888a916c623764938b5e915320d432490911511084632482110f5f08ac887421183a23bf492486490d3a177c4548835111a1b0484885d120ea1f843d7887110ea18ac88b8211042a269a0e8c64913a2124c32481d111f1134e1188b1c83a3237426981d1249227b41b648dd81120744269887d1639134e82886490926046447c88dd2362134c40ac23119b9134e46e8089125e191c20291b10a8e192434e85e702ee110c36093c30b4a21f44988d9100f613b40de88cd11a224644aa914b0a1a45842698815076924c61188d78925f23748d888a891bb23743248493023223e611b910e91bb492432493c3016e230446e805b1022296c1b64811833602243f8864725e6232c49090351a6a204469448dd8112191c43e805b19ba534c6c888111af1230692488a9140e0db2454c08910fa2e42408c6ab102122466838a769113192434e938f01de3e345224255807609523ecc72b0f5900de01b87d8910f124c5a045ed8d3217b221cc841087121ae01590cc905b1544867480f8ff242d204cc69901311fce01688908faf556404447d580da2f423cbc0470f2d1dd6440808881fb203407e475788c222a2394c7e52c9d1b5e352908a8d6718ecb3a466d8c8e19b22f6c63b0bd9182e391921e8b1b2d0c7914483a052137220cc58319a508c643e808883c34144a9f8d8711863642044c08901fa07841e44227834243b481d41e18b1a10648fa80fd0c1608c40f08227176a351436b86b30906361236bc0fd189e40ec471892d1b4a45dc66d46b3883219249e1905101fa1634305823123ea078411384e11a8a20d407e8c4f1aee363c66d81a120761ca495641e18c16163407e81e1171e36946a2892319b507860f080fd092616341188119083247d411b8649118e182c359848f27321b5a359c2310232124c20c91f5046e1924463858d01fa1aca36bc48f06da44fc52f46b3950e0db2118c41923ea03f4118841923ea03f435986d704562c6a36bc58d01fa2ed420c849301fa182c997869d154e16340f08ce90dae1d5c34d87750fae22223bac0fd166a30f44358c0e8eaf03f46208b7d1ade23e466246d796ca34c4655880f18511ace20c91cd01fa172c58d460b83c2016a300c48f2231163620c91f50b1a182c11381e101fa016c62780b71b0a1d5c82544a981ae1a6c30084a88c17163420c8493023247d42e6d63b046d163607e841923ea1634118c2311635163607e8419239a2c6c0f0849301fa327c20c81eb0b9a) (ReplayFast.packedGroup 6 0x4634839499b9d2e3a7c74e870b284924f67c58f431f3a3a1449e89f8932b3a5c7458e9504b20b6c50944179f9e105c7e84983a7520c224b0ca13065a3e524abcf531eee3dac7408121005a20b4029890f114a02040dd8ebb1e0a010c0a680ee9293053473d893f1e2d24ce015900f1fe23f2474b8705094e24ca49fc259127b23bc486882c92770ee449cc4a71ff124ce09083b892630ca418440df804e037a408c525102124be09293f1069a22549f7491985061c14a1289a5135209f484f94090002282a47cc061056a21ba46ec33520c92306368826a9153146c856489f805a1bf46d789a128211ebe29287ae90df00ec0a4943c8073152c01c47d78fae210e2db8b3a8fb355ecac687d8905b04841a64829928623b412c48158066154441690a701c1204639782b923451f5ea668b128f5f054c2eb47ab8b062f92396cae117b601ec59240598e5a0164135475f9632551c6b246f7807653b2370c6a129bd1b7e7b98d1c8d1305ec31d93288c1b19cc191855a8bf717ec5e0846517b1181656e80f7179d17ee22f8457179117ae29b85ea8bdb17ec2f691d71ad517ee61a8c5108b2309a2f6c45f08ca347a25bc0771ad107fe0bc8699115a07fc25b43eb80f619144a990e907d517ae357897b11c6259493545cd80ee2b9406b8c2e870f28e41c345938fa2163675c8af68b0b05b410045419a9e13146aa444d86b20b4c23e95872a3a09e422644fba166383a26ec5512019120e2ef848289af51ac34444d38a8228aa268c8c31ab512de34c85d90e9e25ec04c8535255512a60f281c6893b1ffc3f284fa88ab1f940c543eba41e43620f0c179041d074e23b822d0969069e370907481fb20240e940f390123f6a03bc1a700ed022614d8f0480ef016c044888101fa01dc66a845501e6066c0448647206503f60448077110234fc1f58089110203f4227963b00ee03cc0db8493047602240f08c0a8933090478740f38eea03ca226c47d089e0b4c9ac905b06ee40e4597918a888b193c24e912a8887113c316905a81e703cc0d3d25907d503ce0d380f300b6022403b8d3f124e335221fcd09222d03ce03b80f31895069e079807718960fac07ec07701fa121436f8ab519aa52c40d343ed9c2e046c74540f38eea03ccb1d83ed23620faa1f6c3eb10f201cc03b808901fa016c66a8d3f156a0db448e83c887d703f424980771da90f0e08e858a87631dcc02a82dd8e5609acac687aa85a30f5c1e44231a56e0c42084c6b7097e130403994c50212168c437821e844f4c9c3af41e188861632079c08911022e2403bc07701fa078435080f32c4e08c2079c08910fa03ca0f1c6990d3635fa079c2d101e649640f140f383c2080c11380f30dee016c11381e101e640ec47188ad05ba1a6c06b84d719510b760f08089044e077c079807701fa0f246548cc3204e41445a5865505b9089e079822707a23372113c089044e0fb402d42d181e62bca113c22707a2078a113c1e101e6022466e805b0fe2116c4ff822684630f240798499169508463cc90390eaa13c20f0c23103c107ae952821083c31a840f0962703d50846aa1885483d707ac0798c0c83d71a840f08f15295a07ac108883505e608ac9a0847b0f4a1b1c2d2807701fa0f2434c86a10112016c64e8b7916fe2dec27684c50bd649fc4e342118d423c5403b80fd079216146c38b911af213142f641eb83c208ac0f5883505e645fc3508f1504564d0403b80fd07922d8c02d8d29088a34ba0f5cd4703d607860f1821105a203cc0f042d180ee03f41e482d124b22d1c0798b4a85a303cc654421181e607841084249889e451cab990388423124c0f185cd2b01078e0798cdc83a308ac37640f380ee03f407981a78fae0f22079c2310d42069c07991510491069e0d3808900ee03f41e4914d12ee237c2fa87d30c7203cc1fc93c918de0f240bf818b1a8e46c4753822b15a24bcc57a41a7811201dc07e83c902fe110c1fc818b089e3b6a079c08910fa03cc221808903a2069c0f186390fa64b6c9e480d722a230820d3c0f3088602240f192db01ae069c6c341e380ee03f41e441d181e60224221807701fa0f2431c87d3229a4b6c9e4897701ae17d46c381a716ba308497991b119c5069e35092e9187d03ce34f808900ee03f407983c90c721f4c9e480b72236309a079c54701120fe4221807701fa062c1e486390d3205fc3e9891f07ae4b6c99c93c90062078c1b487a304a63b6c77187050f2a26944d488ab213e0b445058ec7068e0b8475a4077811221f403b869d0422589c07981d1076254fc8288ca915e6330c0d38cca87631a7403b80f32c4e2bcc324869d00ee03cc36080890422589c0ef81d119520b741d88a5d14b6337430285d08763022432480f30422077c0e88ca905ba10fc661904b00b50b769e18cbf19ba332c41a825bacbe4ab4403805a842303cc03b81e1a2a23032079c08910fa022403b869d01e6589c0e8821103c241441d881d116be110c16e808883c3084403b869d01e6589c22181e11639084604480770d3a03ccb1381d10422096c1d8c8dd15fd096e324869d0d8220d403b96270bbe096c1d894752a56164c2e843b184b6110c0e8808900b60b76493904b1a5d096e0e880770c92177c35893c304b60f1c02d425b81121fc4493903b034234d444f8d28842301dc34e962709a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb2e0008045059603bc0098019003a02f417f8281286229c42388bd5068e2b822b2c1211be9105e06282a3077b3fe47d484e91d250bfe17f8e2d05463fd217fc2a7054a3882165c001008a0ba40778019015e02f45d480471766129c1a0826f17aa0d2c229805b08ee11e4235890b173e2fe45e2837d115620c48d5836b28563f8a062ce111c5e2bc46f240479c423a4c7fb904d1f5100d67d88e2d2036413474d4001800200d47a98047018a3e2c1428fbc808f011c01a8025062103160238061018a0c4401d80351b9a373c00082810612030412780a3014e196482895a900e6008c0d1951106520c9c78b9041291a08f2062c047006a0c4401283110302011e01a8f530002385c14e8fbc806b00041888309006a03b402380c51e860a661458f6a818b0a5c963404795c20c9c1a384b117a900d600083090622030401a80c51efa011c7a193d51ef64f6c7bb83bd05323de2023c035018a00040238f7b054a3daa023c3090652011a062c00106120c44060829b050603147cd8f9d27b63e5c1de8f990533152c5f040c5862200049d5829705363fd4023c061062200ec18480c1049e4f6c47c942f254e008c1698327208253a45f08bf9178a2e7c23294b6807300e470082a71ef500e614d82991c5900d600080351c020a8c7b5403580020a6414b8e208053465c14c82831c1500960a28f16800300047e78fd11ea61c143b580291c2e0c4401292a71f9600e42a3878f1352427c12c8a0b1f9200d42b285711d9e1eac188803b1b9a373c184824f00ba0cb40628fc70d1a21a441a8bf880733f3c7e8876b1ea60c449d58e8b08323e2c01c8fcd27b60ad47e4854b190100e67e78fd10e0a1c8c01c8fc9008e267416594111fa613f4b0f40479f9e1c144cb8416804b0c4401480011c2e00ec7e78fd10ed63d4c18480c1029203bc38285470ad21e3c67d8fc880030c441848025008e03b457080011ef2049449d8e8080030094023831101da2b841848001202e049449d8e9e80030094023831101da2b845d4830900520bfc2a388b52b662f9448c8705284a26944d4827d213e282c0009409122e3a140928f98922f0ad448b4919a02a049474e49178e0a50944d483cb122e04942d794111d35245e80984131fe522d649d830885ff151c7008e2b1c5e38c448c8e0b01da2b8409283291bc9011e01483110612011c700882d26c1011e023831105fe20b60a2870b897216b45ea42ff8622060601d898281f7284c7ca4047804a00a47158e2f1c62011c6f281250b060d34487890b213e22d45058001000603ea023c0291c5e38c402389311c1500e62818038808f1c143b5882d141600040c09408804b0c4401285470ad20bfc80f8f7f20221c1412c88f70856261c9f78047203a1d2440d8ff885ff0c4401285690a8e0c2417f8f7d1eee1dac381878f134a10ac13e891314263dd41968e81281e0c9c7a142ff804a0c442b4854700520c2448b893b0e1624f474e82ff1f391c2e47c870b20363fdc37f84128e171c1438589a9213e096480684131fe124f638589a5135209f484f825914163e5c00094089277473c49ccbd5093e129c1968fee9267503c74b49179c5e38a467d870a804b00a418483110182009471883bd8076052407740478f2e404412c88ef121a24e41a5402580520c44012814d029237d2012c02906120c4406080ef004a00ec0238e011c5e2aa43b587050779104e391881b094e1d24209834a85ff403ca0782ff04b1227e25390ae905b1dac1de4029805220b448b47ab9d1656cc3d5482d905a00a4188889f202e04b40768ae0913f20b401483110a8e03b4570812d1ef2227c80a482d805220b448bc5471ea63f3c7e8889f8ed6227a479c4bf2679227e38293ff13f120b601483110ad2151c416901f1efe40444fc88ed11ee09f421593ef113e3e7c498893f1d3d227e02a826a905b0c2444f8f7d1eee1dac381878f134a10ac13e89132af620b47a183291d01227e184802b155223b447b88ef04fa10ac486957b105a266c38583291f391c2e38294248377141c44f4029805201c41628ba880530c4401481bb06221c2c02a88f3203e405c7bf812d005627e447a8917114e1fcc041901109fa1bea479d57b11f609f4477890b069a04b47bc89f9202906ee0dd870b9ea63f3c8508fd083770c4401481bb127a23cc80f870b1efd23ce1888029061223cc499870b0df6405474e851f0f5523ce7b584a728762f52464c12d02423a62385c311061200ac499870513f21bec47a84fd114e36bc7498e99094e04b41dc41bb862200a40dd901f202e3dfc382812d005624ea16dc1391e1d06ee188802905b6428480a81bb1fed0b6e7b58f790377129c0968bd515c2014e09c84b8805300a402a879700a63d4c7e8802b155223b413e940880a706ec029870b1d3e3dfc416802b05b62aa2385d57b11f609f4477890b13f220b474041bba03e3df4abd802b05fe2aa2029c0531eee3dfc381876b2af606065a988fa80a70c240158aa911da23bc13e890d2af6284c19690088053258449e8797061203044ab8797018200ac55488f311ea23dc46488a7085624cc7e48e8b1f9e3f447de870b00a61dac4a4878f01de010c76783a1037600a42628180926724cc49f832713292586184896106523d0a4b0c797061200ac55488ef121a24c44b08f8a9343) (ReplayFast.packedGroup 6 0x2724a72803f05fd1c2e28f840d14821f945f58bb30fba1f8c5f88a2f0fa2535c38594df153e1a9c5f28be10b52523cae58b248e17147c2068a410fca2fac5f8800117f221fc5ea870b0962114c94d830d2b4e11d4235847700b605145e28b9f0472068457081e7014206442dc8bda94172eb45d249df965e10324b0c0a10471011e01a881b008d19c60e781cb0c61147e2068df929ae000439792f912c21f74339851f0d625294350885b0d06463483f801d002229d43c2859501de277c18891ff082d147e00092f929ae10344b087dd0fca203439787d11bf2284c51e8309061a216c8ff8a0b008a19c435382810eba291408c851f094e2f543ea834909724d44488822f130a06d44428be1164a2ecc3d98d712b95291642d86a720e6175c05e834315c1258697c80010e5e1034a6b903f14821a84a9f8960948350a4a2f8764947b28bc8c64a2ba87228ac440887f17f528ae5f9887d17e9284e3978a2f13b1147e28f830c94171cbc7c99605061a00444ec4a0797562e944408ba693ff3ce4799854b1e69276612787832581274e4e980ee8fbf1f7c367447388e645e411c4051880e01424e9c03b05791f063e08a5d141244bc52141b5a4f2208440f95a7036927264e48283051e3dea4e4cf4305363e6a4e3cf990a963e5a4dece8505063a02082c49f020a30d24abd00d1d2e4fcc7cb44118d6e10424a4d1f30441159679b828f1e1d11d6a2784b0880f04b40938e6e8687232471581251bc9095e2b28e7a8027096412b900e8003000412580131fa2101c1a1869f14ea0d1c5f2840d10b61c7441a8839231a2fe44348fc708ea194c87380a30ea620aa23ad05117b61d945fb9099031211dc23a8b248687101c2a380131f9e3f443b5800104960d0c4068a2f0d4e10343f187dd10b6028c41c918d050249e43908fcd0df21d2490e878a8687101c5fb834317e1101e0098fcf1fa22f842038001081a1f9493a8beb1f9215442628e5b17b654543ae8281153a3f3249dca99159e21fc55b4939807e51323aac5cf1f9635f42a58d80880f004c000876517ee24e45f886a12782216c592883710721d545d484071f791d56517824b1f7a12e440d82351f9a1d5415c872d1c2d24e60098fcf17ee28bc5f08001049621ec5fc8835081a46b4a6f871d222e19d4352878724ea0ba47e485511cb522ce2a8854f1f9222a47e5471fa1a22e7a009c00100261c7c051c6a7081a028c42d471f8002004c38f8a2f049622cc412871d0d4e216c41c918d04e624c2459ca2f04961c4c3a985338d4e14ca070c87f01c11c7e009876517ee0d0c5f8905121322f6c592834717ca1c2c11a822d08eb2b846f38b9e868f3cec30c93c2868721ec070cbf901bb1a9ca6f40a38d0e5454ab6406981ba000c0704065822e019403440138002004c051834308ea0d1c57088b317522f8401f870b045e08d45928bf10e3e2fdca7288248e3f21ec2038bf92932537c38f93d8868f004c1a18ba9061a0b1c1a38bd505a624e45e2475783421d5a49cd643096252345fc845308ee016c41891ab173d0d0e009830d127600040098475055a2f8418682c70686114c49c84a717aa569c23c847708d6016c5fc8b9f178a20c48d54939855a0a04a4c93f9129111d6051847512ad22ce5f08bd50eca10343f292852a0649d45f58bf91766205443f817b17e2180c59244758146004c186847528760b0a041c027010511d6009800108ea04643b28bd5094e10343f29275116511d6009830d12722b82051c00123fe11d202fc05f0146072c25c49a79aaa35846a792111ac9260e33a868710b511d600080131306046423a8be121ae2ea445982a3130d22ce7328e211ff23fdca4c8ff1004e038438188b30856376a40aceef1c8a154477444759306046400989a709fa1d744de84b917c211d47328ff7102a153c95f49bd934e1d743b2cbd50eca2fda4d3c001055e260c08c8013215a269c4de84b9046a08bc23a8be117b62fc459285b3081a1f943e88bb32b962faa23ac22f046a2fc45928bf710f60fcc23a8bf8937b004c4c1811900020abc85689a7094e2f524dbd1ad1da9269e7108e651ff252647c880272af6550407049a39f423e5c2f48ec2933749d428d91cc927324e420b4995aa0a3b5240ace651fee20547f849879bc238bc2a88e2880a3378409580509307004c1868ae11276105a4b0c0730a65105e20b8de1023a3792416c6190b45105e09081271c7d0b2e0938e3080270b2c41684170596000402282e901de4eac5708013067e0d041568ba92c6e0d1c5ea847108ee016c132827f173e418439e8be51ba203dc5fb83f11d2524c646b90e7105618643a04417859647fc0004063814e02ac32d806285970004165841705d224c44abc2ff175124c64988bd505020b0c385851f045e2c94137805b07ca2eca498c281094e147a3b2c88110fa2fc43708bf88a3f1c2c09c8046882f0b2c00082e912ae2ea4498800112ae2ea438987350ec60464385814d0272147c20b8be51156242c1a784a70ec9255e157870b02720cfa4a4cff91fee3e447498ff30ed61062165c001008a0ba416580ef017a0cfa49fc2a7051a3e6a032c065022d24c64988e0b127b0a2c7104931851a24661518f90922f2c6458d887b163923e60968f34916b38447188e0b0696243c48588fd1156425a3d5d0c92af5)) (q (ReplayFast.packedGroup 6 0x321a208c411047100ae01591de92330cbc7e8428f9f360a947c8428b851e0a2c7fa4821828a3ce2031c81f1042018a3c5c78b1ea5018e8d38062851b3c6c147828d1c5915ee7c589191c150a6614c857b127a382c00e8f8b1f220a948ff8f9a927b00742bd89191f1515ee14c801d0af60a46148828d12790a4670b82911f790a6600e82991f163d0c14b8f90853300743c582991ea51e2e14282831f791dd60148a5f1ea5020e02a80828cef1c74206457b807e1476a72840c8a2f0a4c3d78254803b0d5c00e44d3842650a406b89168633168c2ea42df8312084e6c28d8110f6361a0a9c2130475051e32686572139010633b9242803b00741258147081a1c740a980a321ae098416f8011007e0d6402043159eb62d12171c07716490a565f08d550eea3602020c0410ba629fc46b918d09a505566c38d5510fe36020a9c01d028e3b544ca883510b619d435286a724ea010414a815302aa47b455542958ba61eeca67832123b501060c48294803b051c0208ab3003a1a9c42d8687154615e200ec01d052b1d045f040a7932a0a545034041881a051c187824f155e0b5c18a831715560c642c8804123b63b543f287e32582439c17140418d4e4da434385790af614740208aa5014d0b8e28b82e30f161d0603b8d548a2f175c3d785170e811e2e1718be0852b0a540a7878a94b719e494a42e383120b8c70392ea864704fc14942e394b6451417182871efa153c72842e39c5e153c6f0414b8d0e15e20a3c2e306460d94191814702960bd453a8ab398f201dc5d443e99aca01dc5f8432386ae0c8a1e0cc5d1752322c0bf86990c6a07dc83585ee86470bd45558aaf064602f41928a29275656a4039803b081a41cc41c88351daa095453792d286470bd45558255132a2ab42068ed50fba37e417a8aaf1556207c5378ab30646416ca75805b06fe0f041f183e9196d2ace2c8840d103e1f8c01d8ab320e62684341867d0ea2018a559c40d0fc6030c75b8751258246343c34aaf85262aae5058aad140f2aac5034aada50a0c8c71e4a0b94162aae03b8c788bd317a47784aa58baa53842eb4aa382aa054c53a4a9d947220ac32b80aa803b095414987af27b600745414a8799062bb407b8c0093070c7c18e898312812a0ea898ff294ff175c3a8852c94b7296c7154a759e1e37d41438f0494df2ad454a887f15950a4e1498a6f1f210a4e14982872bca3daa149ce01050a3882087d079021d095612a82931fea0a147bd4a5b9ef20a1c7cc4a599c56378408f8de4947b206c0424a2389d23a023c2d01d09d23a6a28fc51f1c61007600e900f003a1e12026c04d1446047c74d82891d01288e72882891ce1252e8098f79054238aa3c5cf051e1e0a2479b42938526095214fc29f1ef638041548f6a853f1e2c14e829f1c592526201888707f62dca3c5cff505423882149c29305123daa2b1c56318f9062600e9015031239ca3c2c54d1ce51d5608d8e008a971c9437f8749270a4ff214ac2951df1141ead0831b1ee209fa14ac50705120a54700451f9c2213a46f245079ef638b41438f9a84ab3e6c7a1829f1f2106262a6900e809b395c08f8e84803b54ec2a7854b1cd900063aa801d000206244e886530ec9000628f8fcf0002535c3aa86a110b6007453a8a711f9a37e46e68dcf0d0e103412a871d24561ee45f2873b1f161c848288bdb0f4a2b842d785070af6013494987e523ea252c3b245078df2151c1748fa30eda1e2c4d483cb1f7a206c149874884ab1d54350885b1076000428f94d7003a29d45388bc5106a2fe46fc830906220304198832f147a25247e3401d8002147c3aa86a110b620dc2068fcf29ae29fc38e801d1f9a2f8412a91d517b642b47e4854b0a0e15447e58e170292396a12ac51f00021d54350885b081a29fc38e94d71f9e20dc00e8fcd145e463439d8f8b0e422f8457082550ca2595c3c28e5b061a15441988fc91d164fe452d478594b2299a12acbe117b642b47e484c50a0e15445f58e171cb647d4324825513950076a2c801d14461e144598e5a94ff000428f87550d42216c41a883b1bf2535c184831101820cc41978fc70f0a29c45fc8bc5147a25262328949173d29c641b92f928b11e16008878501dd299e02282e901de3e8c05e876d16ea3a2a4a5cae120a24264116872d12962e7a51ec03b06560b04aae4a13865e44623aac51f14ce284c3fd8755081a1f945f58dd11505284e533880d0a3e3f3c00087551f9a1be45f88bf910fe2f5453f84b1066a29c23aaca6700021d5450989de8eab00043978a670a3e3f3ca6b875d0eb210343f287dd142628f4184885b213a1a9c7e487550f6628bc37a4a8397662c940c5817b1d9d2a067e68a7f9f7a12c414983351f1529de11d8f1694e30ce474587091f15299ea148765081a299c28f94df224a1a948468fb900b629c47e68bf710363ef2538d505055e3ef41dd8f8a94cf0004184929b0ec9297e1438e1687db0fb472d4a5b8236385a52cc2931f7929367de8f8b148f0eec7dc4a459f7a12c440d8335010a3e2a520c2ad08e91dfe0918e8a8e170e54767451fa9ae0004206851f0e161a8442d877f14821f8c3298a2f253d290638586a110b620d441d882f00021e945e28bf90eca2fdc3f793c1164a074c5cf8465259221b2385c51f081a00045178a410e162ea44ef89d90e76) (q (ReplayFast.packedGroup 6 0xa0413585d5010e16544c3426b8a8e0a0419c85b2824304847e78fa313b23a2a090c0550696243c48688fd132e09ac36893ef0241031601a801d005a2ad415e8045058648dc17484b9000201dc14083c10232053409c80c512890f0600e802d156a0af402282c3246e0ba43ae800100ee0a0407785d7017a25141a180c4805b00d455a800100ee535c00e8281005a00ec1e08419158212e4258814505d2039c51e805d1b920854ad3964308d608e40e795bb039610346fc950d2612553220cc3c1005a00d455a94d7003a0ae4208c309018200ec25c8145096210348398b850d0619f43e384112b4e11dc31293b1047214949508670882312f429084e7159217cc95087310ce210421e0c02d006a2ad40008077003a0a0405f89ff156a007401a802d057e02fe15c8309097203040a2935e805b2ad400e82c3005a00d455a92a3005a03b40168035156a007455d84b902721c4c0228119000201dca6b828105d203147e78fcb1f462514745876d097a112420c80bf1fa103161a9890f121623f445580c500aa09ac36586d102433ecc1e08e9c817f1a94538885a805b2ad400e82c3003a0a0455a800100ee00d455d8045097212c417480bf0f2e00b407385470e26535c55e80870f5624bc39790890b7601cc4d040879f9e3e8c42f89d906723a2a016c0ef0bae02bc05e84fd08ee08e40db8abd00aa00b41a5890f121623f445288ab04d6021c3688121048e3a22016c0551f463f24745802d12861c9a05fc0bf156a00d400e8abb096212e4022800100ee0a0455e85710e5e4224353931d09aa1896353938110b5188e25e89a08ae3151c2d985710c461eac80b812d29be245a311cfcf1f463f443b6872b120210ac3c845b380aa16cc23b87ab0472407c8089017036e00b43f985050da902fe55a8035003a2aec25884b90e260114000807705020ba407780bf003202f40618abd08ee08e4311833f0e5e422431284490ede0d0c48b86a529bd1dbe7e58e8b0246590c48b46258cb214ac31284ef24f61dbc35282009593135484949d98eda250c5ba89a527dd261e3d5892fa03e40447da87030eda22561a588950f1d217e7e78fc91f463f44381876d28322afc3c745b39f9e3f2c7e48fa30e061fcc3b6885e806b2ad4000801d006a0c4426585b307d21da420683e900ee35543f28d6124ea32dc0bf8511102a297c04d818a8b6700d42658ab50002535c00e85b30586208603b8a990ea61d642994769959210322d9c03509962ad400e82c3000201dc6aa8311061a535c3a9875d215a06244c385cf0afe000403b8a99081a1f944ec92c11ac21da42a08fc90fb24042265cab50622000476a883510b61a9c352927500ee35540c485a507d20f2420687d124da01dc76a883510b61a941e4817f196d00d601a8ab5000201dc00e828107d2132c04f8137029205140128d4f104239ec79a85b3125d132e00e8ab50002132c1f4803500ee0a040c082bf081a27fc564c7d100ee1f94353885b1ac232dc41d86352792347a4ffc2e9275628f20c0ca5f019a535c00082b91192060201ac03501da132c00e8ab500020b0c3ae8753057a01dc54c803529ae0ba44ff85cf02760cfc3d992c093ff000403b8d5507d21d7437d8d4f0b66402c2a093e11ac100d626580cd156a000403b94d7003a297c01a82c311930fa434a807715321d4c3ac875d1a9e325c4c788ad03fa079468f907d228100d652f82811aaa0af402282e901de2af405e80350eba48dc2eb88c92971132e55a800100ee3b5441a840d10b61a9c35283cf1592132c0a4814513fe3552265cab5003a0b0c5648ab500023b5441a885b0d4a0f24353840d079e19d400e8281120640fc2658acb9bf220d442d82e90d4a1034846843700020f2406680770eca133668f81e524c232da265c7d100020464066807707d2355431a8acb0b4a05342e18d59255e132c2668f0507723c5a565c0cd159604e44ff4acb8c6a13f408c920d1ab216a49578e2b1ef20154a224ac99daa20d442d86a7156a000435283c914eb01dc1f48d5514be144465b485790ae29d2563c6cb203d29d66f0957b1ce91c267388e731c7e4f3437c87088d873f3c7de8fcd0d863a2a26ed4991036406c26e8e7094cf01ec6fa46cb8d9609aa4a2cfcf1c2e3a2c7d18fcb1f92250c4a287f2947b28f41a5890f121623f44558a6712863a7474d942b0e4a00141354a679f6239047444035808a2af401a8fcf1d163e8c7e68a670df2250c3b690d4806b29d401a4a679f9e299c3928fcc958b2ad4161801c95832ad415f801c957b385c7178e110696243c485890d11fa22ac4cb80c5285602f400280ef04d6151c9f7477f8efe3f2a385cfb90e163d4a55dc01d156a0af212bc2571e2d1d9625b8764957320d49b4499d8e9226744cb87948d871be402b86c290ef21dc11e4ab586aa0072557ce4d023639ea552caa51cde046c74c4aa58252048c71f4a5f95c201dc58443c1824236f214cd0c91c81007600e82990782297a551c03f29c928f67e78f8b1f9a3ef474586f9147929d686483708d87206c3614a5f853200740008077127b31e4a2f960e80573e2c7ce802b1e850f06000807718f2322c20687e50fa2317464384b902fe18d41e08229135e077c60043c18002103462e87d10fca322c34a83c1019a4f5c0518310878310343f287d10782) (ReplayFast.packedGroup 6 0xc2400989950e6a093416b92c0825b0cd42584123866612c2090ce171d163ef47e48fcd10361e8207dc677008a098207cc32b0611021e1a1877f1c2d009e0098313004d00b65528a5880571cd49de402780260c7c013802b203600b47398fb30166004c80f87730636091c1669006804f004c18f8359004d00d6a01882a804f00b4013801306360c741ab8a5f154a2abc43b8086804f004c016830f004e00fc155851c804f009c009831b063a00d2013c357004d03860318eb8805b0d5c009831f005903168ed8ed4805b00ac1aa8013049a00b49768061063a16442838ed5017f45e451c827e805b0d640098a5f05ea0c6c18e8aab005a252c8ed808787d23b544c1876901c22f5201ace111c5a147c7188e270eda0b32016c02d02463a6c1508e80805b37947088e2d0a3e38c48e8942280570d5c013831f0025009e009831d0b220acc39a824d132a4be48c692c11a4a216a00ec42b2089004e00e8281156a000403b80131f3a3e2c013880d005600b47cd82bf006a0c3472b91cf1d0a03144dc40359f361be415f84b11f223e2c14080f8805b00ac55a801d0962114c25c80131f3a3e2c0008077050202fc066802d008a0ae4705808701e202f409c821501de0ba42a38f870eda00d458c8ae70d2a077c9858832805b007455a8013005602fc01384b109723e444068f8b000201dc1408f43057a051423b834b0472243c0db81cd125210241d08ec28057009c40680131f3a2ad47c5800100ee0074140802d0622395c0158f9b018a05644dc8f991d0a3c3c73e80fa818b1be4090402b802600b472b8ab50622009c7ce800100ee535c00e875d104200ac6aa402d804e004c7ce8ab5000201dc00e8281018a04b41f482bf05d200b43b493aa825b2b14062c02700263e7455a800100ee0074062803b030205240768188818b004c00e8ab50002009ca6b82bd008a031405e82db025906266aa9237138d04b60668a5f119203ba062c01d156a00040098f9d057a01dc043c2810189009e0098f9d156a3e2c0008077003a0a040138087061a0c4472b80bf1f361be47c891cf10363a144dc8121921e24341e589970e9a1d2427e802b27dd02fe7ce8f8b1cae0c44000807705020ae4705812706a624344cb80e7228a15440158f990a363e5a043c02700263e7455a8f8b000201dc00e8281010e3e6c37c80bf1f2212c407cc2e9005a0ce42098f9e817f2b04043c087004e2ad4a6b801d0572104405f4087956a007416180131c16009c7ce8ab5000201dc00e8281057a12e40438139018b0ba40164087808a3e747c582e91f0e00b43b680bd01de151c0628035825a3e643cb8f970e062252016cf8b1f0e3a141648af0804f132c01380131f3a2ad40008077003a3b5441a840d10b61a9c3528d5507920f3c7cb89c70a8205240508498804f009c265402b8a8e15448568f96804f004c7058ab5000201dc00e82811daa20d442d86a515961a9c1e4802b023229d2009cab500260c4401a801d01f2009c15c88250e3a00b425c81510962027c01f8453045208bc0008087215a06245bd8d81187e492c66140f9805a2ad40098311006a0074013803f013e12e42588151081a1c74043847901f1021e043857c81f342b416f4027956a004c186803509620cb401340e78f221b343ca4087829602069ec885a804f007455a8013061a00b401a84b102b60cbc2d284530232000403b8281004e0d4448788fd010e015c7c08ac6804f00046e58fcf1c2e396c7458fd10162009c02a8281281e1dac47f8cd305ba229c45c85870106020407c8645238e3254ad38d0c810f37943d58e9e805b00d455a801d005a12c425c801306220c3414080e70572473c239882502421c2402d8087023a3a4c1dd8e8f08524c22043c01d156a535c01a8013005a039c18882b90962209438e84b913de0f040438477047237443fe85328783007455a803501ce12c425c80a104d711dc11c40e7806a2ad400e802d0962004c18682c30ea61d643ae832d0622535c06e89ef0a66021e2eb8b13215a0622016cab500260c3401a91cf005a2ad40098035003a0a040438547018a0484073870882430a0436140878002021c0908709023a035c74d8e9310363612090cfbd1f9a396c40d80d71b09039e08e8e9b1d3a3a4c392881b0df22672016cab500260c441868035003a0ae4258802d018a0cb406ec41707d9031606e8916805b0c341888087065a105c0164087a8be245a016cfcf1c2e396c74588b302362c4a009c035156a000403b94d7003a0a04016880d097212c4043814500260ae42399079104a27fc38e805b018a02f402e8215022e11ac11c853b263e56ec6e8826b0ad225443fe834b00da2444299898511062a144e08a5c818b2ad400e808700260ae4174800100ee0a0451e4013810e00ec01a8ab5003a00b425c81450612030415f87590ea6535c3118087006a2ad400e802d0972051418482bf017e473c258880d000201dc14080c508ee0d2c0098239121e073484f89512c6601b4554817f1d75004e23b834b0472243c0db909f1252004c2048f6a818b0c2425882811ea63a2c7e4825911da09f4a078918810f031407680c50a8e00b400e8035156a0b0c3a982bd0e26011425884b9000201dca6b828105d2039c55e81210c46021a135cfbd0962569c235805b2336291a043c5470eba)))) (q (q (ReplayFast.packedGroup 6 0xb7418c82f485bb0a3419142cd9f160a34069c2c32c1d014e02983210026073c16680530522092c0008a07106a240c84483c10b8601cc0164053859a04640e780011daa0cfc02982dd061e3b5424982f506a250a445a890f12161e8c47e88ab04260c4c0698f9f1f6a091c02a88c0861f073c14842dd839e3b54166833f00a63e2c7d18fd11c2e396c059829109e50b361668321061d0b36166830f10c20d4c14081cf05ba045c17f81271c42129c45a43c184964a9c01642cb859639d2187c3c10026073c48b835306e2014414080010f463b5424989170ba615fc187812711690f0600981cf06a60dc414083a79f163e8c7e88e171542396a1b8c30300010d4e0e795051daa124c148893c8687054425c4323927e382a190c1cf05b50c6e0598e1a86330d4c45a890f11fa0c4c7cf837120390c4e9fb92b885230a442bd428f9cea39b47388e650dfa104a145c28b051d0c3e73a8e571cb237843b987d880a3014470b8e5b02523f2a17fce751cae39641d88de085bb0b747c542f59cb6215c72b42cd80020c0c00941cf80260bdc0004013859a073c1838013067e04dc15e42dfaa4618ac30d962e85bb3e8c7e883b11c2d0b6e23c833c859b00043d18013039e0c1c19f80bd13a50b26ae88b18839f0d54009411796122c6c4408b188027045c0e783070026014c19f4117839e045c009849300020cf4238846b08ee24f43d1879f08a60aae6458a4b1492016c6368c011e3e1ca40d081e70322321a143c7151fc9045e0e783070052062400981cf060e00a4061941d10de045a0e7c3570025072e99d8b8e8383235c8384189828a05ce1d38f04822f0cfc19e8477283a02f451481170a4e1464ad4962e8027004c5059285140d004e0098307067e00a4a0e8137018600044ca928502b3030c014886f01f6043c3af95d10b6e1e8c0aa410f8f163e2a07dcfcb03823e62061c9c91f164f547e640298eea00a47c5402d8f3e34ca009caab00260c8c19091db155600043d1802d0a2e2a0a016c0010f461694953802d010302041f440a391ae482a040c5b702a9004e55580131d0a3a041428e92808b322c43f8c928027004c12a402d8f3e009a009c01307d201dc43f804717f1009e58c89ed004d004e12a80131f3e3dfc1428ff88027000402282fd02321c34016966f00261ebc292855f0631004e2d08013150500b608c802d014602043aa8e508147301472b40818e560a1c708851f0ee624244c487ad0afe1e8c2e940458002164438683590089011e5569504808b279c58380279a665742009c5831ab1000600080a3004e073a000c04501f6028c0618119004e0004009830d05560a0415782ad104a12e41178139029a043c3f2806d031642741d781211d923bbc6f5904d1cf101160098027014650ec07d840d004e0c34a8a80a30186009c00980fb097208a4117830d027212c415682af05020114206871d0fa20464000824d04e60cd42358591231a216c04086a5024201b47f68047075e13844d740fb8026009c184943b014503e695e80388147030c013800100ee004c6b280a302b203e43fd80fb055e14fc20690791ba220ac3e88b710c9a35840bc8f1124da269c61a8b8718a903ee05180f90ff6009c00980fb061a0cac8d640fb81f6056207cc1590146009c000807700261d942068df9106a216c35386a524ea35541e4908d01f20abc26e8077019a0ba421b84cc81f3056420680a3106a216c352908d00264fac6fc8027000201dc54c80c318f22654a818173031203e41864189849a52d403082a882b3009c18480a300260cac0ac8327161d05660098027061203e619583270189028e013800100ee359406180131daa10343f287d11ac232dc0bf932312ee237c2ee8c3501f2565c186832b01460a0415782ad0d7e2dc40c595cb1dde3bc46f58e451dda153c284860a8147009c00080771aca3b5420687e51ac232dc0bf87d1264625dc46f80f92b2e028ca8190d7102a055207cd5970621030e009802701860c34a1d8027000203e441a885b01860c44353840d0e3a01dc009824d15322c246aa80d71c9a180411e40f9804e004c061830d000250ec0c440c3804e004c061812d004e056400980f9055e0ab40e5800100ee2c2416487fb0a7e37446a7824114ce2dc2164c027002603e40008077081a1c7454c80450396030c39d80cd049a1d944d094c30792095e96d8cb681f3030c01380f90025072e00980c302b2009c000832b06120abc520818980ee2c2403b8d6503123b52061c1590396030c23c92ca8187072c009815904e6009c126943b0612011415782ad097212c423b83330472164406188251ba2196c38e862f03ae1f9491289a0818716440ac8013055a0114013824d122e103438e89a10a6646340618213128202041a194b88397004c0ac8273004e000403b824d15322c240e5832706660c2402282ad04ae1034120823d0e3a069462c8ed50fca2684912889a82b3056401380130656277a155c02713bd0aa617f8fcd1f7a0aa470b415981f605640138309039f50ec009403980723d4c70b82a11f99072e03b8d65018a2c3c0c4c40d0ed21f940aa8181996e14446b04159804e000403b8a9918f20c240608013049a056414f8eff1b6e018401d91b503964f4411e8023039e17948f1951106ea0f4c8bc89b682b3009c00080771532) (ReplayFast.packedGroup 6 0x18a040c2550002282c04082cd818603ee38c82b681030b2412a80130002020418180dd102200da040c00100261ddc39787bd217241741648a0b04aa00a4701808101f509561ab82cd0002095450542cd8002004c3bb872f21721ef4ae08357141600041ac835705920bdc28b808115050a2e00080132956583c166828b1da90b36b0794ab04ab0bdc12a413d897204f4161412b806657ec2a68faf12863e6208fce8b1f9a3f2437e8a44806f00dc095811e85333cdc73d8f1705323c3a165c0d70a850ade06180d3007e0982149c33909610a2e1458a8080af3e6c8068fe11dda091402b940d097600cc0b288928253396c72b81291ce10a0e1658e5a83574014735854d200505860d59622824b12fc2608414806f049471f4013806e004c8ed832d006e00040098591049e00b208fce8b023e3f2a01bc00100260bac01b410f86d648f201bc161006e0afc01b8161018600dcb0780010026093c3be8a4b021d049672d81251cdd073e0928e7a82c3058400082eb002505860b0835b02c2004c00083170b2200dc3be824f021e124c12a893c82c3004c00083170b2200dc3be824f1daa043e143810e8253226471f410f9262209201bc01300020bac00087a3006e073c094810f0972004c8e7828100020bc424993db02c204640a882930505058609493db00021c34009877d039e00dc08791cf0b2212c425c82f10926093c701828302c21d4c87388d722be09aa0b0c917042604ac165410f80021e8c0008013025200dc0e782f1056e05841a193db00021c3400982f10232124c12791cf097212c4141822f0452114c08782f482c34f6ca808160856f04a49ed80010e1a004c3be8037039e0bc47018161254e093c87391cf09720adc32b875111e10ade3b180ab0e6608942d08b1501f62a1c74c4161ac1e084c0b080fb0a9a58d2149c293069e243c84f88fd056e09647a18f7f281e3a0215bcf9712664042149cf5305963a2c7e4803104b24cdcafd412b8256047474c410f81f658d42a680330926473c087834f121a1b4cafd89bc8507396c73a8e5702c23e0471f40378252000438680130efa093c76a87a327b60a0c149875d0ea6026c01b85cf02820bfa01bc7530eba4f8440680010e1a4a9c873927911ae46340aa87bf104e216430c86750b360fa40c58d7126023bac1cd900b2032131401b4293850604a400087a327b6004c17282f1141658d40b0829302a205ca149c0fb0a9a0552141c12900021e8c9ed801305ca380c164808101f63de47e5900b04b223bc44f8ff282c3396c72b82831ca104a60e782bd0526073c01481290002004c3be824f05e20adc3d1816100021c3425c822f02861644873872900da0b3441386190a4625642e742cd8b4a1f446458c5d2b962cfa15bc00105e22bb48e780dc82c3322c0528aed02c2056c117822901e22cfc5d48c0103be47e447188ad0bba27840ba90a9190d0a4e0e78029057a282a10bcf5b1969073e00082e5002504a60948029057a583a094ced506b60a4cb0740a5814a04a47e584071c5504a6094812b1c2d029672d84071bc1014e4b085d6804f3744a3480a48027004c00081cf05ee00fc01380530e32092c15b94f30f461e64258882520f21f44423884d12624b0c260807311e6085c9f18ab70a9202843e0805a856f004c8ff81cf804e073c15b835b05850ade0298027039e0a04249800100261c6412582b70eba1d4c25c82cd045e1e8c3cc90ad0fee01b40c582dd0b9e050c17fc591231a235c8738859104e19d441642dda54e235ca5d89a3116a1eac18742cd839e014c3ae8013056e000418187a3215a175c9f0805116322c5c5888b130fae4b720e7c0270926014c00980010606073c86b82f70f46034c16e811905990b76296805115d9073e0e782ff05b90c3e80885e920410bfe00080130e32009c029824b052212e4258822f0452114c95d82f5a54e1ca475042dd839e000400980530f461e6400083030e32092c1488aed00a222a4b0e8a7f05b6209ca79801111ad0b6e52590e6859b0bd406983a6806b00fc01a428d9a6e2c5a013c0530002004c38c824b250a009c4128799127624c210ac0510591034e14682dd1f15009e0299285039e004c000833f0f46034c15c875d0ea6009c10a810b0b9d085600981cf00a64a1419f80d305721d743a9802700021e64181871904964a9c0b090e711ae457c083823a804f00043d183030e3208542eb86f100a2009a069c01323fe034a165cfc90a9a3f2a147c5cf1cda39bc6be90c6842b0c0c12582c91276014481e85d681a7073c02992850522282a029c1cf00a60b6c02980130002034612586ef0059014e02981cf1daa0cfca1380010026073c02980d31daa0cfc1818493122e0b2c14084b90962085416687a3042603449fc84d3051d034617f812b01a23ebc8098ff3202e13eca0942ff9ce239bc9e685b71b410b362298ed51f163f447e68fbd103611c4235805b1b4a351462783bb077e218c0f39379040d0b2e0008013039e014c181838081a7014c8ff801280a7073c009800100a6034c43082cd0596046417f849306060bd217fc053039e034c43082cd05ba0b0c50342cb839e034c16d8053039e034c43082cd05ba004c0008303022e0bfc16581271c220c6c71642cd9f163e8c7e88e17051a0ec2069c053039e0b3416e80d285eb)) (q (ReplayFast.packedGroup 6 0x2a243398601222e0ce424585e319a201cc3d185cf013e0b0c04f815709fa1e8c93a825d0e32092c08c8281044e145402e9579047601bc0d18023015e015402d8a4d094e554c6b440559f223b6c7108ff11faa39941228055010600bc0b284bb1115015e009800b0f7601cc3db883500a21ad4000877723de1fec5de8e3d06720cbc245830704961c6433980a311ae178c668880f0d4e49d4865837d02de015c01b805915f20a3202cc9e50476057202bc5cf264e0aaa029c2bf057a1cbca924051a8be002a022c307066200da01fc77704961c64832400b80a6014401f80a5008a002c00080130eee0a1c16182bf104a4154058808d013e025442688470fca427417580630f461cdc41586150c2e187402b815505061b9c08c82810f720d34147890b121a1b4c02c8339020e031c07981ab02c6041402d405992ae15340958e9880af014c0008051014a002c1618045104a1e8c0098777109a0a1c82a8063007e027c14c4053814a00fc022800b00a2000414380130eee415409e84b90586054409290e71056193415f81470502124c0a28119025208bc1b38825101a235c0c587210f4612c414095a708d6047c984895700ae1e6c37e8f991d3202147f94051807e0294005800100a612e402c814500a10166029803f014a011400584b9045e000400984b108ee0cbcad384930eee1cbc3de810b0eba502c08c880d05020c1c12582b902b616942df88a927c201b40c580590fba06d202ccb772976268c1a4890f122223f44c280590bb2016c44288830d5240043fa898d12f206840cd8b3280bb05bc1be405380ba0004009803f0eee1cbc3de810b001601143ae80a504aa026c046809505720c1c127832f00a6561c3d182d50de21fe43ef87dd106e203c1bc938b219641041cd823b0b5a32d212ac05d0002004c01f87770e5e1ef4085800b008a1d74052815b2c2616fc36b80530ff21f748af810f87d2043c040c0770101043e10b89a6810321fc5fc405d8002004c01f87770e5e1ef408580a5008a002c028814905e20cec02e862b103e22f498f405d808a00040098777014a1cbc01f87bd02160cec092870d14de020446b8675104e186498f403f814a01140058013007e12c425c833908ee0cbc02e830704aa0b0c25c84b1067211dc197830704aa2094125846b00020a1cad387770fca1e8c13585d7014251a48738a8514862974504805b021e2b3a135c4b108a600041438125006e439c58b8b1915fe2b9c02d94690fae51ea12ac24b00020a1c3bb872f057203744f781598dea439c3ee915f04710176000800b014a02c4000800b014a014402e856d1c05017600080130eee1cbc0058045014a00fc028875d09620ce409287a3050e0562028c303057900fe052804500160004009877705920954198826b060e092c38c805100ba00fc15c8825109a018c39b882b1ba24b62028c77700a216549b187bd0baa159c397865709e109ae12a80010f464eac0008303014a0af4005425585920294022800100261ddc12a80dd006e1e7c3d1855b1c0658742e987b91276461a12ac0a5008a002c00080130eee0a1c058872f0eba1e8c18185d7057a04940acc2cf0cb64d7c00d80fb91ae4932058c303057d02961aa800a810329bc031c93b0145014e49d9278808b014c02280631da9014e76a80450016020405884b9096200fc05284930502004c000832f01f6014c08c809f02a204a43d195350426047c1a88957121e153447e8f991d323904809405381f63b54022800b010212c423b84b90002245c01b87a300a503ee1b880b1814a011415f800a814b02040228ed500160004009872f2a4612c425c80a1013e09aa040c0450016004c00080810585015e74d80b100ae3a6a040c7770e5e1ef4a9182bd06060374ade8916808b3b541ad800b808a002c12a80638526004a022c00b04aa004c0008a0b008a03ec00083030eee1cbc3de810b0b2a0b248ff80a4808b282c3bb80c300521cbc02e83310f7a0c1c085815880170954145800100261ddc0318081008a092ca7990d705d61e8c005800d002200fc96688250aba235c14cc7b90b9d011616d8a0b00c60954022807105320d0c0ae8c8b18ba08bc1148b3f1752300432081771b610a6616d8a0b00c6095495e404585b6282c12a8045060e4a6c009415f9916300462e8c81167e2ea434986410d7605dc986404585b600043d18a0b01020114031825505e2057c0a6829885bb1f942b7415f82be08bc1148c8b180231746408b3f17521a4caf9845306750b6e0408255059b0b3400042b7a31a1f3c81c42ab80e6173c8738c088103018c12a828b0002004c3bb870d0e5e42e43de865721ee170c90681250cea1a1c42c80a30fca003c2ad94b3028a12e4537406384aa0004040830300c62bb496280dc80c70004040871900c6095415b408180c60954145800100261ddc06182ab0f3e1e8c2e9961d0102156c3dc82db1046292c46b408180c60954061808100010aae12a800115da00dc040c28b01020bc43d1879f26660aaa148c00101ba021c2b6852d1c6e15ba031c08104aa0a2c00080130eee502c39790b90f7a13bc82e806305220004009877705160954040940b0e5e1ef485c84ef20ba1c34031890515da037417882ab8676114c23b846b0555018e3868e03024a167433a86810d0e028c42c800f00be) (q (ReplayFast.packedGroup 6 0x4ed49db84e12775022604380578ada175a02ac5910016000438687350012004e126879902b10026000800905fa004a012c8d71179004e000801300120c0c01280378d6a002ca2f883527d600dc70a95a1250a46b450389950c3600e40309510806f20d4a2f800b00021ddc19a804d1c7a21cc97c8a07100e510401c40258012000417880130606002c01b8591068200ac012805501f2583a02ac00100561e643cf824d21ce0152012ca0b007200940a280891e6d0156074800106064ccc2358dd104ca016c02a803900c20524a0180a910460b742944055991631b459f8c5d1b4e2ea2015c7990f3e00d4015403780021e643cf800901d2004c181800b0e760cd43de8055006e3b54b0784b5028a00e201bc00b0e7600043cc879f049a00dc49d8a0b230e00e40309402806f1cec3cc879f049a4ccca1f81ef002a005c1be803680ab1cec12694ab014e42e201fcd6b00ee2fe2004c359001100d612687350ec6195c07d40098002002c01f80550012004c5058ed5007e1644005824d00020a1c058882520f20aa455183070efa439c415865705521e8c01a81511dfd00d601a85a100ad02c614380a58b22011e12687350ec6195c3cc80fa806b3f2c7bc829b2025002600087a30962002c1938307002611c413284790972124c01f8119001209ec39a873d00b600d4b0782a902a216840238e8b1f7a3f2c7e8858307e2363a023c34f121622ac02382a5077900d625c822f045200d40ad82a90b4a057a004c0010e32004c005827f0012098201fc03f063e002a01fc00b00260004052832b060e1c6439d8777049a0cd4026803f1daa029c85c80af927600a2053c5c3241a195c092867503810296096800a80270d74009406f921e242c84f88ab00de09648088e9709d23eb2037cf7f14463d2a023c7851f61004e000800b0026011c02ac24d00a31644016404d8e7609343dd88dc808f004c005873b00021ddc12687bb066a1e7c8324037a1ce235c15b4013801609cc1378271049a000400980ed01d2038c17880370b220d04a5a80471daa1e643cf918d2072235c0518cd1101e452433c93d906f60e1424889e5043205340a288a3021d011e000801305e200dc1a0800b04e611dc23584930b220004178830305020464005824d0f321e7c8c6903919a25424036822f008e50a40c583af1de23b2476794071cf1011e46b880f03160da41cd8cdd181a32a491e8b4a806f004c005827300021ddc19a87bd09623b548dd893b01d2000407692b727c21e7c17880e3001609cc138824d296a235c8c69039014641048a4880f27260e144f2823b14ee3aa452882168027002c139824d0002004c183877d06560c9c2c884b11daa235c3cf918d229221648738679044200a415a915f0476055a009c00b04e6093400082af0026164401b8ed5008b1e64014403780020bac0058013055e0ab412e82730502046410685910016093400087990f4640e4668871700da062c090834d121622ac28f802928520ebc7788e791dd206ec776402991ae2092009c2af0e3209cc126877714823b54412884d00c5002e0228051000200dc181800b132a281c17e80c280170004009800b00a2011401b8aad0052029418191ef15662be40b94029805201440228001006e0c0c0058aad01862aca014c00b155a38f400983390002004c0288045006e0134092803700021e8c009872f0e1a011418180cd00a2002c3bb87890f76011c0c48028808f29245d480a300ee1a94023404da1720c0c06687890ada05243cb85c300524f845d48077008f31c463b8c73263631d201bc00b008a01440098001006e0bdc02a8aab0f76011c55683250f46174c08b804d040901560008051008a00dc17b80a7006e2ab400540378016004c00080af00aa0144037803714bd01be009800100161e8c0378055808a014402a8995059a281a02ac0010026002c05780b10002004c00586b500a201143fd8e3d02b604940ae80550ab6585c41240558e1a1cbc85c89f10a4e14642ad85e100a902c602280510016000400980b1132a281c06180d3028205443d182eb0f760cec24785cf013a159453b40b180021e8c00080130016011405887770f3e156c71e87bb0c1a1f7415540b18eee1cbc85c85c30a4601cc2ad967c815f1eec3db8339066200fc18340a58ada01ba041cd6900b301dc5fb404586aa002c00987b7008a1e8c00040538f7601cc1278a12808b00040228303057e004c00587bb00a600040288835008a0c0c02c82f101060ce471e82df10e5020e140833b091e020c3ae8117010e028411f8f35039e3c5a041c6fb162a3e648058f791d3220a47d740538002004c0058045060601643dd80530582027c0a280571e69014e0098001008a0c0c0418052811b35a461a8d1f124e32da041c0450026002c3dd805900a21d7415e81450b5a3cd462a8d6480b30004022856d0016004c02c806f8f76174a02cc001008a0c0c0a482bc80af35f46ba8d810b4e363202ac1530c610116028800b002600043dd87b700ae015408b87a30ba6011401b8339007d0156009800b0f7601cc3db883500a2000402a805910e600fc4008307049e40e202cc48f06720574a23815a80ab004c00587b70f7600043bb8055060e093c19790650f3a525c0d7405580ae004c00587bb00e61edc02886b500021ddc1258719007e) (ReplayFast.packedGroup 6 0x8dc35881b1016e2f1422c84890ffe2ecc0538beb0bbe1f944d683de814f179c0bd8cfe814b36ac1d940a3902e00aa044c4510d3e02242de93c30d8e2be430c811520b10226051807716e2028c03b80a5046e47d4004905102f202240518077014a08dc8fa800920a201dc52f80a71a9d0296051807716e2297c05184b7014602948d880af00ee3564a99805b0d5616bc27680a70fe202a2057c0a5106a46c4051807700e641445458ced07e602bc1b68008815f415c8b240a5a0a2028c05280771ad6356435687ef0b5e13b4053804d015301dc54b8a9300f6191c2a3843b016e347c0f28cb702ee150c0de919d019e035446588d10cba25e44aa81950332143c28680070e8a17fa053c07b00ee05e40289223196d029603b8d4e81472f5459280a320a22b84041840517b61c7c5f240a38146020c3248013106a42440398a2d0c01028e5928ae10146020c03d801323622f945f5805b0d5613b42ec866d1196481a051d05117b50246276807b0b5e43fa044cb0b1aa2356c3488c36810f20c420f406f8c7605e40df406b951a01dc5104067986201dc5cd406395fa01dc56d405f95ca01dc56c4057985a01dc5cc4055960601dc56f405196e201366b483ff196d011e0ef8c1e808b2fec5e38465174100e60f390fa805300a461c8cf8806f30c42328d1a805328fc0144035858a0af428d8735212500ae0cb81df0d3205e486091108053501460a40278fe246ca009c077001721f45fc400987921f52000c00b00120c74013800b0012004c19b83290666048c0008307018a04dc37b824d1a2600ec6e48029035203848bc4029826e1bdc51c956e8003004c00092c5004f002c0048337066600ac062800b005209e40098001004e0c0c0158009066e568450580390e1a1d8c32b87ff049a209c426879900c500a60008013004e0c0c0058009066600ac033824d2ade50c436c86e7007244645054027801600241948337060e009cad0802b12760004015801300163b545058719008e0aa2013c0010012002c19483070e32093419980132ade1b9c88c8067286200ac00982a91415004e004800b049a000419b833304e6004c15a84b1018a2c3c412893b004d004e004800b066e0ccc01580c5001600241998337161e00ac01483290002004c16283070eba015c16492a7006a06ccaf38e2b11f23f2a01ac00900160004143802904e60ccc12680350dd640e201ac273049a028c46b90e702b219e48a4915f0435004e00582af104a002419b8333161e00ac0148273049a000449d87e506061f7481e8013042900ae0058123001100a60058009065200ac085807306660934000802922321c64a7e40298016002401481231da900ae09b82ad060d00a6005800906660cdc5878123021601cc139824d00020114083810b04de0ccc19492a90eba0c1c09d81390366016c6b28d6b186a31542339004802f064c916401389c614b2004c00b00260c7c126803505621644030850700563b54009800b006a0ac418f8591002e00240008799005100d60158013002e00041aa8aab05ee0a7a015c3570027004c01580510016000476a80370e321e6402680d08057124c0288013002e0024005800128be24f448b803500c200ac181803b236a0154a68805f0cb201ac981951080d736fc6e6402b8016000400b80510926004ca2f893d0012245c01a802b258a0002028c00b04e6004c126800100a23b540358591235a200481c406b9daa09343bb804d0dde1b7481c40518016014415682730502005c1268001092612c419a8327060e164481c87bf19a215bc037834b1fa23f347a98fbd1f923e8c39182430dfe206c25d877324050146009800900160934000806b1daa045c04380dd0ada174c3dd805080d7004c00b80090002517c48b80dd06060b1202acddd1b9e0a6c6e0402583ca0e0a009c00b0012005c009802500c2015405f91b480ab00040058009002e004c01292c500aa1644183877d00530934143802921ce2a7202ac061065650fc8bc91b512720c1a01ac0dd060600e2012c017000200d406e83030072009201ac017002600241548aec804b004c00b800905222bb2009c017001620940008273049a004c0128591004f1f7481c4025850e09343bb804d015d004e00b800b00260004156827304e2002412684b1066a0c9c2c883070076024401340138026002c1398009049a000401a92850592021c01280dc806b002c19a8013002e002471e82910591004e0058273002e11d425884770b2212e400082870012004c005402ba8760c1a00bc05500021c340058735084a005c18f80a4802f000402a800b002e00d42c8802a804b16442b689410f32009201ac735084a1c343bb804d127600d200bc00b0002015498180170e6a02c42124017a862005c39a84250e1a1d8c32b824d0eee1784a0590e700d5015602a800b049a00040538591011200b476a40898b22002c15a82b300021c3439a8009049a1d7465382c901120372053c05500160ad415980010e1a1cd4004824d0eee013449d8ed5059203ec05180870d4e587202ac00b056609bc2588335064e11e4235847700160acc1578307019a164425c82b50502000438687350012093402a89172a46021c2d2856d27a6146c291894104221a0445e8cd10f9201bc3e282270972124c11c806d03920d2c7dc870b262e))))) (q (q (q (ReplayFast.packedGroup 6 0xffc450402588a2020c0098d6b0026009432a843b0fde4544b2b85a517aa01d401c8c351186077c65b917111aa236484a892b139e254c2278d1f0bda2a5c5498d4f106210c420f92b1041221b4321836f017213a4307819f120e24244478989098e410c2854087839a272a03ac01300e9013660392db00cd00e62e08c3511863562012c08300722dc40438039089e10ec5ea80d7017600240128cb7009a3d146a74025a39a169405d80d70d361a8427e953f004a32ec6918d5d02ee0ffc89c81e52476236446d89b10fa2246c4af83b50a02418a012c0d70d3632dc0268d1f1ab205dc89c8543106214dc91d8a6311b201e401287d1123642841da40bb81ae095a051cd1f10063562043c03900eb001c6aa400d8bbe1a843588d97133e215400687991e1100e60098082805f424483a40078d3e001cb1390990caa4f0c03980a3007201dc017807513ce258c5854075805e00e403b80a3000e19549e18073213201d46ad8a9112c501d6017803900ea1fec04381df01c600bc03a80070caa00e403b93c300e642648288a8b12c5021e03a802f007201dc0038655278601cc34f911b213228d44b1407580ea00bc01c807701461a7c00386550d8216949e1911b213241443588d2109c2354461b80f7017e33dc933846111c6239c4968969240a19a48868cb880eb00bc01c80770146001c34f90992c4e01d45de8b0a80eb414400390990d3e446c32a93c3014600e4017884100ee35a461a8d4f1ab21fec2b5402f800e1a7c84c962714be10ec828800721321a7c88d865527861b042d280a3007202ec03b8d691ad630d45498a971a9e356468f85ed03be13b407b88312ac256fc2b988e511ce22ec46a892d12d2021c20e8167240a0b1c1b487a50f4e197c29c81fb03fa091c0178165120e223c03a819f112e04cc1318345067a12443ff81a907b502ee01c807701461a7c003865527864264b139051087603540ef80bb00aa2c1458689e7161613b426b8aef162e176431b9485192a164a05dc03900ee001c32a93c32132356406a803903be01dc0518007213241446b48d6b152a353c05d805b21f618dc26b8d6081ab00e403b869f000e446c84c8c348073028c003865527861a7c36085a52132589c82880d5007203845eb8add17962f3c30287fb01ba2f040f380e3906a4ab206ec3d1108203745dc40e18072028c0038655278601cc34f962701c227744b18ae281c300e405180070caa4f0c03980e117ce28944b140e181aa03dc07080390146001c32a93c300e61a7c36085a5213241440418a2d17b62f143fd81e719d64ab445d883d107e49944a392791751038601c80a30d3e001cb1380e1177a2b8a070c0390146001c32a93c301c22ef45f340e180720354051869f000e195436085a52132414407b884107a2020c5ed805b0ff603760d092ad0cd648c201cc00721322f54003869f2132589c52f869f000e426488d86552786028c06a80b70d821694828843b0bf62fe40418a2d17b62f945e284d701ee56fc0f3883117d615cc45d8637125a499401c841d17521ffc08640d5800e1a7c88d8b9e81771ffc0d4841b08fa0e1c1ee40a38176028c06a800720a21a7cb1390990caa4f0c36085a500ee077c41a8a5f1a9e356406e80f707a2034402d40dd94be353c6ac825b1a3d035605d80a300ee001c32a93c300e61a7c88d9099087628d441a8c07016e307c5f181e507ae30c484887e10f4620d4339843f235902ee05190510d3e001cb139099223619549e180c503be01dc36085a50876297c6b58a93152e353c6ac87ef0c8603dc2768fdd033e067465b80af11aa02dc2f68d1f106615cc41888e7125a25a420f858f240a02ec3b8865f048e51c4483817d111d028e003909901462f52069c1e71781034627686430d5e06843f890eb242902fe40383c70d064ab2051c69f000e19549e1911b2132589c828800b106a297c5cf8bdb17ca028c02d880707a24ab40f38bc48147190c07b9046800f001c9a089d1046a194c05180bf164e01dc5b940bf8146001c4e88653268208ac11a85cb239a10ec05f807707922cb4067cfc5168902fe59280a3800e028c4e88653268208d404140a3800e274432985cb239a02fc1e49341045608d421d80a3018b01dc61a40bf800e2744329861b268208ac2e591cd20a202dc3d180ed0afa052c84e8be30e36033c06280090bb202fa062c87d0189033e07687a3235a0d64029830a818b2f245f78ba30aee2eda051c0a31e21030e92c8bb8817f4d041158235172e065c357905117962f044e886330bf62f64a2487ef1062239447588c513aa13b44368bcf0f4a0d1a058c48b223100a66098028800f114400340afa5ca21a4adf403997ca2fe45cf8bc50072016a044ccb71a3e4f246b040078112001c34f86530d8a02a68f78236800f001c053c2e316e1001e04480a70d7201dc34f86530d8216949e1880d20a2297c6b58d4f1ab222144c28937122202dc03b8cb702ee13b403d86ad152e2a4c21d8d1f0f46079441880a9000e02bc1a583fb1362150c32f83c2815f01dc4b2896703fe254c8748a691ac1001e03d8135019e0354003819901ea436445f8ab0815306541b790d9113a2332053cbd5011241445ed8bf90e5a2ecc32280a700b61fd4904845d119602dc4908e351789029e5d983f720a2194c9e1869f0d8a) (ReplayFast.packedGroup 6 0xac250860301ca38f4229807703c6496402f80c52be603845b6405f80ee033c659402b81861ac4350800b106a10ec003800d0056454422781f3250601dc02f87bb12c62a4451a88c313cd017e03b8a8f00d6258a015c0a919450036061800b00ee00348a892590056015e046805a8057001c006800b0d42589c32a965700ce1a8421d800b0186015c006802b2c4e017a02bc00d01864544062402b8876001c00580c3106a00348a886a12c4e1954015925900ae424403b8a8f00d6355c6778c2f124e2a2468c40578186013603b8cb6805701dc1e4802b03be038c1eb8cb6805701dc61b85cd0099003635080c3001620d403b8007087600348ea802b23ea1924848822b20ea1f4492c8e43089e32dc052869b00ae33dc61b8b7324de348202bc07700ae191c0bb92451869015e5ad8b51124e2cb2015c6a123aa20d403b83c90316035402b80f5269602fc01584c501fe390c0f58ede81ff03541e8912d08a6033c3e98077135e4f24023402b80ee00ac61740cf80ee301c48a8b4480af1a84358822b03a212bca56888d08f6390c30a861d1c46016c3c0868d03d203fc769810f196d003606180770016001c21d800d046e47d4abf83c908a6015c07a8915019d0036061844f0d42002c41a8077000e1ac421d82f31c86041432490910906003444890750fa24c2408580a5021a045406b8a5e822b397c087c36b1a3d043603b8b5119da444c57b410b80ee32c45778b45222632ba006c6490d621a8441a8483118e424417980771c8654fc00687d12612042c052810d021e2c2cafe8d20821f1a6c03b810f022a035c0318ad3227242fc53d411580ee07dc72f88d906d643a453d8b5a821f473403b817502ee516c5ad8ad30a360dac331410d80ee299430040a580ee2dac6ab8cef1a32191c0bb92f306d60292085c077149e1802082c0c30792062c00381e30016113c21d848f01aa20d417980771c861a843588e3b23b64e647ab8ed303ba07ec46c90e912e204148a68cf706d63482082cc99197229ec5a240e183be01dc06a80e103f62d4496a88d480cf019c2e840e383be01dc6ab8b0b01c645c446a909500ce5764690926719ed03869288f1080bf01dc52f88c31ab21eec2ba402b80ee2dac015891507e6038202bc05f00ee30bc11b8b2d03c2015c328888c81f3077c8ac873f106503d603b8cb9186e2dcc507802b08a644b464f40e380ee134458540e1a37233ba061c00b0186113c07086b10d4220d40f98bf7145a258a070d1ef17ed030e228844f0016001c0708bcd175e2f040718b97124e030a071cbaf23622ee48a88b210336286c50e916906da1f52070c00b089e038492c8bb3173e07c45e240e1889e002c8d8848f27322ecc02d913f178902ee315861b0a61019e24293a08073065c32281df0d361ab429b84ed12fe19bc43388eb2685002e228800a806f1d748d24025997e248c694400b804a002c017c0771ad5002e00586a1004a001c01780390176589c3a0803727c21f94854849d00964adc42a883b01d100de34d80770876113c0708b6d00ce32cc01b95f281c31a6c03b80d5186a077c0e38b691a2e340c65740bb807200bc0058ca3000e08dc05d84d70fca069a05dc00b004a00bc01c80bb00ee10ec070805f15de2c5c02a81df21e103860058025005e00e405d807701ae32dc61a8d4f1016358205dcca3046e01dc003843b00d630bc6a584d703be35fc6589159290a23543e890951d724acc6774039805e009400586a123aa297c21d8007294a01dc01c8740805f002c012915101c61fdc25091510ca610ec070844f01ea02ec87e802e81eb035407a80d500ee083c5b48caf1a2e18ec49193c91d9a33b207ac06309520152071d15100161fdc00584a114be0094005800703c6454421d844f01c603a603b8cb716e213dc68f40e38a9201dc65b8b711a3e144c63c40e1800e1d0205dc07719e232cc5b68b171a9a0f9403d82ca805f01dc6598b6d162e2b5463a80d707f6150a012cbf917aa002c01286530942180c35091d5000e02ec5f08b2517662e7c02d8bdb116e028c5e28beb10761f9401740bb800e12745f08b2517662e7c5ed80a317d500960128bf8817305d48549574804b2f5452f800b294a1694012865301722c94516915109ae2e7c5f585d90d2e2ecc2278bc51062079c45b805b22f23ae43ff81a90e861f442f58be50b822f6c4b7807100fa075c5d4826d28a902e600594a50d42009400381b701722f942e0872d17b6113c5d98bc507ee29ac22c8beb0fca42a483a81750fce06f43f687ff119602ec02d40b9836e002ca528653000e10ec2bf80730ba228b45d9844f178a02e45f593e10fca136c006851b20be208a05cc45907ee18ec0bd85c91752152405c805a81bb23eca0740bb924238d205cc7f5262a4bbc71a40a38c8a02ea012c00717c1002e228808308a21a840058077000e0094b1380a3079247d41158d550d3601dc21d8b71186a191c65b805102ee4912051c025001601dc00387411ad61a642ec86a123aa589c03b800716e2150404c896d196e45ac61a94ad0172028a06ac5e700ee05e418a40bf80ee2da402b916b195d00960128a5e8017002c5fb40bb8d2e05ec2628e050c11002e228800a817308ac887861d1c461a8436391f503da20ec67094f10db61dec42a400b80162f5203ac64702ee)) (q (ReplayFast.packedGroup 6 0x1ae4a2f8121011e14440ef821301aa047c1eb8ac31b4a1ae40908511042605fc012808f0c6a1a5408f92270bba491c7339291115a072c02d8d8f131e013c4cc8d7681ab11ac983404f8b76276c0d48659009d023e0478c50816b00547a04097a2be025c20640a981c600cc03686350d7202a428880b501b624148cd845106ae0004258844108a6035432d915f104a1ff420683a925f21e8c3cc824b14f203ea06dc0b500da02a4019863501b61f4470e93c916c5036e35c8025006604640c5823901b503ae0758b6281b7114457540b5a8be01b40548025016a1f4406d8eb900ff314403f8c2681b701b4054945f02fe009434a890501b6043ca388c2681b72cdc59589c1165103563e88da90342016a05ac635004a4f2461340a9815200cc036863519521144482835700b612c40d0846125c6289c2db85b91986332c8428cbe81530094606403381c600ca049c39f26e1023e43d8c4e8113599c837928a8067517c0198aff195258440128c2716c601b45078453277d01561d18ea2806701b434a808f0066337458e817f28e2235484a9267011100ce04781e50bb21a54354883108ca21ec0198cdb023e05fca3880f91cba235445680f10c22273c4be898f10da14d480087a50b0216942cf8d8e806718d401980552792270471c4033811e1a540198a0101d641ec56b403380662d2a047c0250d72040c6064089a0f6016a02ad61115e500ce232883103ca18d42ec86950d5205e49278197238e238c472936b115a1d3c4bd90e9025e026405a81bf0066141406d88af214a06e438384ce809f1a9c054402b8c5646b2012c055021a009435b8077005e00ac04981ed090e210402785df0c9e476c91990910866199a027c0890126013c0868077079235a465b817f0fa649b42db80b71aa9022601780250126043435c919f009e045a031c6b91da9013e031966b005f013c086802e80c70154086804f00ee47bc691404f821a01dc43d8d69004a018c352808f009e043402a81a527c242a425e8183011220ec088408f80ee043402a887b00c635a40478d1e80c7018c06a810d00ee060206ac09310c2043435c80b702a9024e02a810d011301dc68f406390c2043403b95d1152a009408680550d7240dc03b94530126018a02ac07700aa043454a405582120224086805501ca079403b8cb7088203546aa9171115a263c939863f15360db206ac077021a022402a883505e6039465b805b06d6110434a8be30fa20354223817528e2236448d83b32cb60db206ac10901121ae4086805501ca1a5403b95e701aa325c35d863f1aa1035603b810d0112015465b86a50d2a263c456947101aa0db2084c0890d72043402a80e5004a193c0d281170446388c08489c28113009402a864f0bbe1ae4086840b034a1adc34a80771daa1a9485487e527c232dc0ba81831d7212f4220837d19ea000405f808928e2399c456898f192e354c26d804d0c79022616485990d16049442a405580aa022441a810d00ee47bc1e48cb70c6a4f2428887d117c63552044c6b9021a3b54086802500ee4c0404487d11d7233d465b89c11ad502269808635081601dc04440558d72043401280550252063408b4129a3de04a202ac10d00ee04a441a82f300aa20341e4805b123a32da02ac129004a0f54094883505e60434012807716162c5c577805515ee38f43fd845322be4a143d2817f00ee27a43e887e30fba4c8c54f896d160a24ac46785970cd24432094c6b9021a3b54012809305910496164884f060a041c54c8f30824716c46ac40938cb6088c0d2927103aa024c010949d03d21662010c021097a118a08fc1230241043623b8025044a1144259410b88820002026c7fd237d0096085811f0d720134012824102520494376810c8253042c35c804d004a362a085c6b9004a3b5408f81250c821ae40268077004a04a41648cf525e643a44c89625021602dc0864129824a047c35c804d004a090434a807709020b2468f81e523ba1104af389b10a92282a092c025014d047e03b8cb7004b51bcb1d811f004a2414320804d0d2a0494087913900b6066c97983e521d24cc44c891c92c4a16c46978d29260a34d2087c64111b243a408741258cc22bfa012c04d023e2414579805b004a11441b0807988ee12c2012ccdd0d2a317403c89cd137616e42d88cc3004a4c1466541238882489a090c6b92631047e08f846d03da416a08fcb630d722d2c081c44108a20002075cb9100ff270402d404d80fe01340838c56809b03ac026810300fe20d4179810d80ee198468f410381d601dc5b8404d809a03ae10e807f8d2a1ae403b80eb021a3b5465b8d6b00fe33d4074819b07ca08cc26c9069260101fe083810d01d601dc65b817715322a5435c8ed50d2a43f483384971416347c0ee81e907f64774220919d0b4a01c403f8d4f06b2040c1e6411580ee32dc087d2f300b5043607580a682171ae40aa4105a15a08c2043c64f010d03fe144854a81eb0a044a440e388a24f3a070d4f51c91035603b89fc804f0fcc01340cfabee390a062c99b2159030e00381d2817f20dc40740b1800e42f2054c5bb091902962a8915c811b016c92a8d6880d730cc03b8b9c80cf01dc5cf405f8c6a507a015c251049e10e4539400d81625764039400b83361fc43094007800e517c00540078186002c003843b001a) (q (ReplayFast.packedGroup 6 0xfbc64d4073825a31aa038c0ed0f464a3484e8310806b003c22880210002009ca2f894d023d00ce65e8cc11c26238a013c02100361144007836501c60004b08948b096208a45d88bc31646114c5ce81e72892238c3a78027022e18ec0bd86b3073e17c434484c317be03b43d1804126d1009ea149125012d008651d800e8037003c228961100361ae4013803328be008200dc01b08de009c01995e30241009e00d8bb2804300043fb811e8037008401280330d72114400783650036009c25887f708a6000408f8441224a309c67381df025e472a013c01b004200cc35c8451001e0d94af1846f096211a4229808f0206016c0bb83e501b5008635c8451001e0d9400d8021022e522c258822908a600040138b9f164a065c01a817b178a11a402d87f5225e0f941c992f114a9009e35c84510036008408b8001001e0d942588453291608a4013912508d22e7c59280351791009e00d8021022e003ca458229004e2c940bd805b173e38cc5e2403582f6079c86f839f294d009e0108de317f1008635c84512c8650a200fd395272e06b41ec401bac22003e1ab800f08a201e2008c1530fae2c62007c027003e194c35093c108a20444036945f06ae241407184b10292114c05f801100362d2c9a98179001e01cc4f18a33232a4794529400fa6a6009c22880210fa21f8c4f59167001e300c1f7814117f90086412882725f21ff4007401b80fe283c075401188a20d5c0718027120a517c00f93c1022201b45d98653029202fc088818b0022050400d89f31462283450b8a190c7602b200dc6a100361f8c007401180421f44412814700364be4008826080432c945cf8bf91bde016a00dc6530d4220948a48859071e4be400d400f8152003c0ac401f804e11441ab84b90962007c3f2840d00421e8c007401f88a2038c01a8071004e24141ab84b9047212c4229800100da00cc66a919b017e11040bf8a7d19ca309400f81a10fa21f8c8f28da91a5a18dc05481391a4d00d62288357097208e425880e3004e24145cf8bb3006a1f94010824b028d00d60138357120a038c22884b117e201b48cd80bf145e057c3f187d115c22ecc32d8001006a2ea40a080a9001e04248c6903902b21bd4936867505ae1e1c1ce83910f66174c7ec40a98d4e1e8ca6b8158806b114c971815f015200d44c69095026e016a054c7e305021e8c9b49367165e1a0c33e8687049e0c9c196832f245604ec39985a317c901c60008af308822bfa022cfbd10363f3201ac1092001009e1ab80e328be009c02284510962114c09284b9045a00d4a4684e100e2306c6148c0f1246314a038d34311c6239445690e919b605dc0389135015205749378cfd20a23402038caff163e248c57d403581c6517c013804508a212c42298125097208b49e08b93166a2d945a68035291a2d5a01ac83111d24aca013c035024a01140718451097208b40708ca9181a523422884b9045a4f04a2f8b4b26a632843e884b10c8e079422980c50d424d0c70e813311ca01b44c590e9124a492466887e900e20434a0d805b103a071497a802680e332843238b5914c2318440e81c502b21d0c03895c881c3049422884b9045a12c42298045006a517c071948d2782114498480e1166604a427b8c26825330ac0a58c1c81c34f0403a8b55124e2d8a062cad715ce01d4579404581c6517c2288125097208b49e08bb3291a0112061c6a52a3500d6228840d0f4604949e086a1016243941ab948d0962030c229812919522ecc579803500da058c6078cc5169a065c09e4035881a1e8c00786a110b220dc34186b10f3e1e2432491cd2492524c9ce899f20ea056407081692a7e031401a8ecb15d1058e0b28cc701ae30445a78b5918cd04a62288357024a1a848728859106e52341bf80c3081a1e8c00780b12782051c1818045018a01b40c59275025205fc2208edb1fbe3bca094c18b15fe494c09489fb01ae34c2062c6a110b220dc20687a30f3e19248e692492926056406290d701c25722094c06d0316058a022cbc502522c9c0228bbe825304a402d410d981a2d2c0868c5c82cb30347fd8b4a82c705fc77287d311622d72092c4510002517c0719429023f4c6408f84411a7d025e5f9805b024a2f0a010c40d0f46452445e88250472196c8af80970c5600440398021263e380c0eb401b8d0619f4992918c801f006c00780ef0ab5007e04b801f14ad057e04b8a11003f007c1c7415d9a564144698415b96462d840858b4882b346349cd41558c9e435c9d394e50e8d054e4218d750b6a36020a6c19b0385052e2208eac82930dfc984840e828f0ea4865839a82831d4c63f413d82f2479209dc825140a2a8c501404d8cae013209cc7fd0cae571a09bd267178904d63cc903921ce4eba099c19722aa4124103412f91ca43a44e28b62825b3394612943716c104ae41887f50ead01165d0804517f646f49334129924e2e7a092c927173904462ef864d0d4a1f949f090a919a2231c088411788a201b492d85df0c9a1a943f293e121523344088c859081a4e54ac9804b207219f43d192b702d20132087c0010882302a086d24f032e538a084c5b717c1041602581048207072c5c440f9991a00945d5408f804a023a06dc64111410356ab982d8816b09b485180b503ad02a60cb8c88809f3c041c58f02806702a4019806d004a) (ReplayFast.packedGroup 6 0x2f5401f808300ea35542e385bd1a9e356403d800b0cbe14d4a508d1f01ba23644a990e90229037689c807880171a7488d91cd0b4a029c2e38d4f0b7a3564005807b000e03a408a894f119e0764078848901b904562768647239a16948b0850d1036130c53640dd8362001c06e40e98362232c46781d901e2122406ed3670441002e276807b0c8e2a5c549805b2a664cfc50a819b0016232c46886650bb6248446789550b12452c8b088690f521e9c3a295f51302037203ac0a30d3a446c05380830c8e001c66891cd0b4a19242ef8bd5004604b46a7869b01ae446c00386b102a605640748115107607b4466868d12b601d20acc1b12a95054e0038136825b2f542a380a3000e3344041869d2236029c8e686490bbe008c08c84fd0ba22224448812d036213d409b412daa66444a051c0071c0e1fa4a4940758a6a1a1c8ba4039801e052c01c8a5f007e01d40518c35085a0552051c5d90d5a01d45ea8c35045652b4b1493411ab2353c2a084ed0942020c8a880a70132187c4b6866d00b501d603b887d173e12840414039807e297c096865313a201d40aa85d90406180c35094a5014e2a9c2e28079014601dc5078d4f1aaa3564432803881472f545f080a317b504b603a815501061a8443e962717aa2dc48b5807880eb008c34e9627014e054c041887d17aa47342e58d550d36001c66891f5028601e450080751a3e114c41d82d3025a10ba0a9c69d2c4e080c553865313a2054a0aacbeb00ee35820a9c0070fca4f84703907482a345445cf414b801e0fa20a4c79f0269051e22e9372827b1a343bc854482770c9c1b940c397860dac5dd409d813a3d1c7a6838d1e91019603280c2826f01940ac413580ca04d2099c0650a0d04be032918681f7019407d412d80ca1132094c065049104960328600824301941b6402d80ca00b208fc0652581047603290e6822f019488c411180ca2a22087c06529f10436032922a82170194b0b410980ca4632045c0650115041603288d68207019488b40fd80ca26d2079c065207903ae032903881c7019437a40e185423c0a06dc1870316012c83640d59406281a065c3e307fa33da062c9f103ae068c0d493e6818308f401ac03501820e8437940c19e5e0eb4781404f818227d402740c19d4a3a9c1c48ea2806b00d475940bd8806221c63d40b5816a36e46e340b587120e8c6ea40ad815a39a41cb8e5e815b0e241d18e6281531b3c8af818a813b02747d583891f4d02761d183971f49025e7b08f85071a3dba047c00721750136032804d11ad0086010807f801e2a5203cc00f196e01dc5d9407380ca103414386a10ca641c2038c6a12a7d01b60bd87c280cb003c51780771531011640381a9297a20d43279091001900de6908077178d009e352951e80472a54010c0771459004e009847d006d004e00981a90042008c0c184711a29008e0d4912b095a03f2010c5df0c9e06a4010954b0d6a1ac43038ed48043193c0d486e50046009c022806500da00840d4864f0bbe1f6c23e883b10121b9c06a84f912ea18c2036c045004e008c32781a90dca113c032d4fb016a17f202acbd5176610f45e24045901206a413c83da806f06a407e402786aa004a011c01306be1a9432785df0c0e589c76a880928ea1ce48d6401b97fe01dc5ca401384f2004c003864f03522024372802107ba0f6c21094fb0bfa075c895884f0956006c35b867b286a08f432786a5013a0544013401b802620240d483dd0dca0f6c21094fb225612ac32790a9000e177c3188739136d004e40486e50352193c35285df006e004c82785fd10ba53ec33e842707b5004e01b86a528a200842ef864f0352552c404863109f2109c99280370dd21b9c352801306220c2406080230fb6060cac580ed0352193c1ed92d10035004e2ef864f035220243188739084e4c9427a86a502aa03cc161809b00260ba419f80bd09120192009c64f0352177c99284270586026c40483db01e60a0431887390fca00dc27a87210dd21b9c1db830d085209b4351832d0912003c02280130106297c40d80551d063a4c25289f680ab478408e887d13ee3952009c00f0106297c009800f13ee30d46ac80f71d0d0116041804500da07d476880551f7d01b640d8f891f823f0c1348abf132501561ce8bb2806f003c32785df0352202437280210d4a1e8c01b8155060609d403683db0fca01c4aa593252b1656eca7d91f5265900de3d180210352193c35285df006e0bc4039874700aa54d2039c0370f46202437486e7004206a432786a50bbe1f9442380712052552c318958b09f2060ca5a902280e3003c03840378f46003c01086a5060e01b43f28847006e01c635886c880db1e8c0d4864f0d4a177c2fe8747020a0156a21954a806f193c2ef81a909ea032c40486e90dce552c318868d2b1613e40649130804306a43528020806b01547534033872e3c0a013c5792b15008632781852a89006ead680b4801f038c007948b0452009c010801b08a201fc0138035001e58443fb806d08a2006c01080e302b601c41b289eb006e00ca038c03501c62414007836508a212c4229948b04525844013802100361fdc0ad806d00f2043c0394033804e00d400796110fee01b41b284510962114c010801b13d600cc3e88070806705e45078033268501fe605810b184901e650789d718b6)))) (q (q (ReplayFast.packedGroup 6 0x3b5201cc175224d004e0208007002649642644013a8c6013400b803900f20fdc009845721be21fc03b80b8809b00e4010804b0cb600fc0404013809a01041e8849300250106020805a809b01dc5e2404180820204020807907c201dc003843b17ea04ac02a404180ee01e4003804d00822fcc4938055889e2f0a020c041009b013441a81a108b601dc2498021000e113c0728bc517d649dc08581e717ca2f8c0c885a9052901363fd807900ee008400380e517d2113c5e185770216457c591404b807201064408058807f042c8ad4039800e052a017cd1d00ee2f0a011c1610115007e371853d0219005e00b8b9105c6517c5b8401790c2002e007803f00162f5465b80131a3e20c422081e5002e1ae434a802f186a234c5008ed500b62dc475c86070fa259ec6b04013801632dc5ea803f1076004c02d87f5004600bc61a81df034240b4233887b11c623946b488ad124a007c6b086351b52024c8ac401f8d4a42a43f2817510b210ec50f4013801600fc01c800b196e2f540098b71004600bc00f8c3508a6283c3fb8d60803f1ffc0058bd5002600fc35c802f047630d402086a50fca193400f404196e22f5465b8d610316283c0bb844f26b2416c1bb867910d202dc31681291d6235543e887b929aa572a009c00b196e2f540d4847d00821f4400987e50ffe196c8bc92210fc621146b0802307ba0dd40bf93230d7200bc51c8977047a30d446f80c503be45642c2818f08760124ab3404180463ae403140139daa1ae400940399ad221ec011400b807e002c43f8038801700fc43f800b0295008e00780178296004e01c800b801600fc00b82030232001c09885a5008235542de8d59015e25b400987a30819004e08c8203026216f46ac80f720a2353c2d286a10046001c025815523ea1f9466880a3046e020c02a80d110b6016c00980f280971f445ea86990c6e17bc0bf807880830464005820302621694350803f002e2f540ef800701ae1a6c02087d1009605542ec804d0f12216c41785eb1ab217046a792b500f1013606b85a50fd647dcaa78d588097080c5ea81df0fa2012c08c81310d42008c00387e50146015442d8789009a1faca964055907604240098056809b080c5ea81df0fa2012c35085472252021c08c81310fca020c05186550b4a008c00386b10f12211c2418d4f0c861fbc06b86ad00ca004c02d9553256606846ef8dad11c62394462895b09fe155a025c119014e08dc225804a80830464101813117aa001c047840d10761e2468f87eb1ab217046a78041014e08dc4d9804ba3ea0552020cbd501ae0104041808f1076347c003840d106e1a0c358865500f2015c6e2844103520c0c38c8b3d1ced0106011800700e5005e1018023023201dc43e845f0106328c025823702aa01045f0801700f10106a5285a50ca61a8403b800720a216f45ed8be501ee56fc45d92651752050403981051072505200bd4a50b4a194c3508077000e005c5ed804100b645e475c87430e1e1f443ee896f00fa2ea40a081368083131434b8077116e2f1441d885910b61f443c4928b12da25cc84a895f205a19ac2a94017a94a1694350845f00ee001c2e08be50a6e03dc00b89250082016c3fa81a107c240d40a395852bea48bc5e2836911ce098c2759147017e25a4075935d0ffa1d443ad4041a2f23ae409c870f0fba04da00bc0f711ca259caf7820a801700fc01180070d62002c03b887d01061a840a894a50ca6012c05385a502aa010402a905100e22f845f286970a6e01e41fb817b00da25742ac878910b6103434188390fa2005c026406d8c7601dc87480dd262a2ea42a4805a80ab0104011803f001621f4041804b02aa01dc0a880a7173e2f6c02a8be114d601e202ac07717b621f404194a50b4a008c02580070b7a2f94276807902aa1764053863b02f6062c26f8075093e1294089805a8083008c01f800b10fa020c025815500ee054405386a1000e010442d807900aa2f6c53587a317c101560058077007e0544053887d0106001c350804110b201e41fb87d10046012c0aa94a50b4a41440388be117ca1a5c3448537245a25b44bb860f119e17d42c5811b00d901060118653000e20e402080550272047a02ac837108e0522020c0cd0046012c0038041108e01ca020c07702321cb45ed883b02aa029c206807903160154535817b1bd62f8402087672481002e0038bd5186a002c0379151014e01ec06680d71aaa41449b487a31a9e366c0208d590986024203dc00717aa1a848a880a7011a05e434c81f900f62362046c5e703ba079468f883b10b2216c3e88715037225dc2fa808d08fe536203dcbd5010625c48a6807880df01bc8a88b7080df194c5ea800b0d32176401f86ad0c7605e403d8d4f20a235540388d590b5614dc074875d0a92016c3fa819b01e243a44b888c500de48fc04c40f181ae001c46c895d226a15640f287891a3e1a8492e40e997aa05e434c8ab301ba236489a81e52c76347a06ec63b21d225c40a6902f0bdd01ee0bc86530d3213f403d8d59278635542a080d71c3216d41f5866b12ba155203dc07b02f218ec2ec85af09da01d402d87ff104e1f440dc897312aa42dc8b040758d5a1fd40cd90e321b1002e01181550016012e8e68649000e42a43f293e119a2028c206804b0ace04d495b400b8d3a446c05391cd0bbe) (q (ReplayFast.packedGroup 6 0xaa02ac079000e03bc11e853b0ac23c1c02a814a805f2124428870f089e002400a8021005e1a1433f8099010e05ac09280408133003c0038ed510920262017c849005e010404cc90306aa108a04bc70f009f0084092402f8012113c1368015001e01e4185802f0c52189c02786b50d6e505c2488098805f00bc020404f89460f6a017c84910a21c3c01080c90c42076c0814009800e018c004400d80ee01944408be88013003400a80412bda0024007800d089e00cc00a8041106a17e4003802f17ae02042708d570182035c4b5804e805f003c5ea8079089e003c003843b02fe45344bb88df012e00bc01285dd183d025e03c87d30c724f22027c07902fe10ec1eb81c7012d01060078040801b001c0078ed5089e0034984804e801b0084387800c809f01e400a870f0fa2003c0038835120621448a3806301061d840a58bd50c7e0094027809300ae08ec22283c881b301e40038241009d031e5b780131661030603c80070181021e81480c70615017632c864b031500ce03c849500ba021c0d480d6800b22040354003806600140018f0a81af01e4003823b006901965f680771ac5004603c80070bae004403240d1892200a421a40cd849e042a002c3a3071a0012065c1030193014c43840c78192421a062c02500ee30dc67b80b5143d02fe63b8077174d02f682988730eee040a05cc0b907ea0fe41f08c688173032c63d83e718c502de11e8085810a31da05ac0b519d230dc2308cf6816b33a469040b3815a20d401086530ff620ac470928312061ddc07d40ad800e1b82052c76d014900167ac8dbb0009027618f809c814f4ee450340638926018a04ec24d0265025e6a8807717b9007e00f8400810b00945d2408197ae00946b3407b87f20f9c034ccf3004a2ee200fc0f50179001651b801f01020bb404e82f91e9e12540018f69002a3d94380800f000e00141fa82a31bfa01a41a7811900f501a63b6890b121a22ac4cb8af10f1e1ec473f4005946e0bb404e82f91e9e3da400a8f650e02001479f80151eca01a44d2842b1156244c578834b1cfe126c1998f5c800b00547b2876d00d22694215827d1156244c123834b000a0f841334069802a41147b2401f800601a404e801f1ece28dc00a8f651ed202cc3809045134a22aca09401f80063da400f8f63103228dc00a8f6500d203341858701010a0c9473f4085810a0c7c79f407b80fa3c0200fc003146e00547b2807b00d20274059876d001e001c05a8021012e504c7b380a7015a1cbc0668015001e355452d857d00161c4486d801f01c5029e0018a37002a3d947b4870100d202743b6807b0f1e26ac8558007019a0c2c05980a7015f002c41a8be2815b0fdc1f0801700b63ae403140a7801e35543d7807701be37f203dc4950a8e154403d40979ed21c0424a890908561e3c869854700f7153c7af9123012d01a651b82e11e9e000c7b48495094e205c0078d69015200c63fd800a8007000c0408a37002a317c382800f07120e8c24a80311f760b8404e80691d22029c03d8e1f053a27e400ec01d11ed01ee0078389074604fc05682bb05622c2403d8f8f07f203fa056c13f07120e8c18e8f8f050a2bb2053c3890746001c08c80a704823c82053cf21039a387c14e893480d30e8c1c4801518be00c47dd800f000e01a408c811b015901a6007806906c62acc1fd83f507c60ff400b805b1d7235a2034c00f126a0fec1fa83e307fa2c2c2c68ad2806300c4382800f052e4ff447a90ab014e02bc1dc806900ee036474840af800e049c056cf2100fa387a034c705052e4ff447a90ab0062003c00383b900ee126c0348f211fce153c73e8fe8814f1c1414b93fd11ea42ac0188119077201dc03480d91e42153c74881431fd1000e1d18389146e005462f82f91e9e0bb404e82970006029c3b687050f19029e38289a5135222ac84f8af128023a449d58e1e800728dc00a8c5f05da02743b682f91e9e0a5c38285470f2626944d488ab213e40940018246810302b404040a38042044204ccdc31ba60e246eb409380ee01e421d93c9008e26fa048c14f028a0c2a046c013173d022e010810b0015021e0d8805c8103393c1c68e5280fb0734120407b87120e8c7f54075972a004c5d24073878a01c46f48dfe80e33d5403882a11ea101be027807880673cbc0198f1c80c7052c4408082802b1e8c00a401980323afc7c283a51edd006600c8efb07463b8200cc3a1075a3ffa00ac021002a213c03780630602001c0078ed500321ffc75c823b00e501be3cf84e5005900663cc879f089e213c177830105f6008403c8007001e00a42488ed5017e0474075806f003201d4411864d0cb6062a03ac72f0e6a0cf2037c06f1f060e647ae406f875a0e547f340199dae3af41cb8ef6802b00842278ec1002a0df41bf801902e21f34429806f0015005600a83010042001c007884f0f3e043c0068ed500e701e4054803480db00d403c401580c601b400a4071854e3d52036c007001e213c425823b24ae3ae476a4015889e3b0403182ef05f60084003800f06fa432c1bf805d002a00640b886dd0dca1bac3e68853047a08ec037849100da279432d827f025e0cec19e940b018d01be35a802d0f7604f2036c00727323b52032cfd91ede0e5c7ff40638f3e008402cc125001501560918b08809b004c5e94041800e) (ReplayFast.packedGroup 6 0x24540044003802a000c00695ed0e3a0084092800700c6113c92c8056801b001c0318bd50792113c041800d0c7201e43e993c9012646c4673400d8006094c03c843b07ce247a004c00700ba357a002c0310035000e005801306b2003400c8011000a20d435a8003002a003c0048007061635b4af6818b24c6008c0d18a07008e280a00cc44f001600641ac801280330034007801901ae00c4009801500120c2c0148e3b235a0014001800f000e0cd406a4019801a01e424a802100321b7402c401981860dfa009c013001a02ba009c00d001e01e40058013092a03048d8844f091e4e62009c007001e002c001800d002a00240088005140e57b4912926320460c2c04e8041047a3762008c7fb0151000e0068003000a00c43ac800f0042002c3fd80a9024a035a001c051001a209400a800f001201e40038003012201f412080a10016018c41a95b50bf2175c00c4003801a005403c8035000600f40b68011031d003600a800f0012001c0458005001a002c031801d05020d8c009830b1c12024404a809f013603b48f5801f0bce01240348f2b1e4e140c794401d8116003c0038a0710920034005800500f20d6492c8a0301720074a168805018d0076038802a801b00ec01c8033003a022c3e8800f000e08f4031844f00ae001c031804300f2454c022802f1ace003401b806500be4f2201dc039006600740458005034a20d401d4041800e018c5ea8025029500ee00a800900420d54247830b057e0b1443a803b066e09c407e40398066022c0078021000e00e4227812100c602040178bd503ca347a01cc08b006601040078007047a001477f8dd9001e01e402980b90072018404e4053906a201c13b4041801e001c50340338116010200ec08b001e001c76a801d01160014019805186aa0b12019c00f0116001c1208063003e179c00e8281006617dc68384fd00d2012692c80ce803f01e40c58f5b00a23a9a00ec08b003a010435a8547001e007c0028015000e21241208f2b1e5a3c0c6da80e71352427c1e5886b1be602ac27e874b1e1a01849f58047a7d2186c4039510803b022c020801d04be00ce0079259016a036200ec08b001e007c0028033003900e679580e11be5007600a800f0012001c1208f2b1e5a37cc7898f031e4e1bf400e886a8067022c007801f002a00240039637015613f4120935f1e5a392c78980a51e4d00a630d862f28664a5a011c009040201240c7401b818a57b40c5401386c60b12006cba100262f5a004c00b001200c417382e1000e008c01c801b057e280c07c800f00360b9c01c82e10046002400681a500520afc1118007140602dc44080be80530cc4197821e803700e401986d90052008c17382e1008e280c00d40478072008c17382e1057d00e6195800c8067014c006401b801200c400780790876006c03a801303be31ec1eb8c74805300343c18015004201ecaf64023801200c41738004801b20d443a8327001200c41738005001200c417382e1001e001c50180228013002400582e705c2001c24791ef23b60cac0028028801300240c5800b002a008441a95ed0fd20b5c0654009801e0b9c004800b019a035a004c033001a001c007823b05ce0b840048eff24b20b9c170800f000e4b442b1400d889e0b9c984800c8067001c007823b05ce01ba014ca03057e029a011c2bf140d00362278079001a008c014849506fe1b743e58837010d00a603c90cb00a9008e069800f00f2001c011849506fe1b743e5883701923b52011c01503160046af6800a801b034c00282e1001e01e416280b9001a0044019803900d9003600782e1000a0b141768015000e003404c8a06801b003c03c80b9001a432c9cc8029242d003600780790172001400a800701a23d3c21a95ed093e00341e28a0680230bb417080210046003c03c80d305c2001416280b9000e0044865837f00e61f2c91c85628023003c03c8005058a02e4003801100ee009404080471cc100460078021000e28ac41a923910f204945f185d301760042019c00f01a60b8400282c5000e08ec019832906e62aca019c2e101a60014162800f000e00cc1b980bf01f22204042403385a600540078007012e0c9c10d90410c3a036c01940d3801638f441a832f2505031e50193e9001503160188454818746c400540b5889e4c2204cc13b0615025e33c86bc806300c432d808b104d021e064800a80f71f843f480e280d33c0c2808f26809b001c026806a80bb004c622404b800e031a024c0490615011e03c80070dbd00ae71293211bfd008e0d281070446388c0118156801b02d43e9959518610016227800902ea003c003843b008220d4002804b1ace2f5c92b80c4800b00540158041106a215434795ed089e00240ba800f00f2001c21d8743000a46c403d804700ee003444087d30c72030c99c4047801e001c03c91b100f601a43f8804680ab0734001404780f22f5408083c8805f01e421d82d117a90016227800f000a00bc021c04303ca011a021c0d3172d00160038004805f003c020802b002a57b40178079000e10ec1eb8bd5000b004c002402f800e14ba015c00f000e3b54004802f1ada010c17c884910a2113c136870f001e001c35a89032052025c0b5868d00c640fc211805d00aa027c07682bd04be4fac01585c3194a201c02b402b80ba00842958117066a))) (q (ReplayFast.packedGroup 3 0x52c000800a8007002c0a580090003000400180788013002c000814b00c6003c072807717c205545ed801700f1000e007883500422f546aa8441004a347c61a83d103be004484a898d21363584072800d0d4a000c0418009002618fc01687b510263562008c05b03424ac422982d30022110a00bc0890756484200ac8410179000e00180268027000c09b401180064f2a006c00319a10026001885a800f000c55c800a800b000c42086a1011e537c38a80a280030004001c00b001e000c71e848f000638f42298015000a001c0468bd4800f00c4854800700f210ec03b8695002e57cc61a4007800e10ec026806b0096) (q (ReplayFast.packedGroup 2 0xe0058001000a01fc059800324b2003a002c00b24b2000400580b30012003403b8005178a016c4938078801b019c006400580160014000400f801e015a006c00f186900260078082800f02c40568715009d000e24280ad01621c5400a4001800e002c00180010cae0022000c06300010026010803e8003) (ReplayFast.packedGroup 0 0x400180070015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37081 : (runProg 6 (evenMask 217) (s37081,get4 s37081 0) p37081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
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
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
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
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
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
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h86 h87 h90 h92 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37081 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u107 Z3037 107),(R Z7761 u92 92),(R u1 Z3 1)⟩,⟨(R Z697 u16 16),Z4098,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1430,(R (R Z5204 u56 56) u120 120),Z1430,Z1430⟩,⟨Z2206,Z6784,Z2206,Z2206⟩⟩,⟨⟨Z162,(R u64 Z3283 64),Z162,Z162⟩,⟨Z989,(R (R Z4538 u56 56) u120 120),Z989,Z989⟩,⟨Z1611,(R (R Z5393 u56 56) u120 120),Z1611,Z1611⟩,⟨(R u109 Z2322 109),Z7073,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z331,Z3506,Z331,Z331⟩,⟨(R u86 Z1139 86),Z4856,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1844,Z5684,Z1844,Z1844⟩,⟨(R u49 Z2527 49),(R Z7296 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z485,Z3724,Z485,Z485⟩,⟨(R Z1304 u90 90),Z5042,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z1999,(R (R Z5828 u56 56) u120 120),Z1999,Z1999⟩,⟨(R u113 Z2719 113),Z7459,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3092,Z7794,(R u65 Z32 65)⟩,⟨Z776,(R Z4158 u78 78),Z776,Z776⟩,⟨Z1493,Z5260,Z1493,Z1493⟩,⟨(R u107 Z2233 107),(R Z6839 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z187,Z3351,Z187,Z187⟩,⟨Z1005,Z4628,Z1005,Z1005⟩,⟨Z1636,(R Z5597 u90 90),Z1636,Z1636⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7160,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z359,Z3572,Z359,Z359⟩,⟨(R u87 Z1182 87),(R Z4911 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1879,Z5714,Z1879,Z1879⟩,⟨Z2575,(R Z7351 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R u43 Z531 43),Z3799,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1321,(R Z5070 u78 78),Z1321,Z1321⟩,⟨Z2047,(R (R Z5863 u56 56) u120 120),Z2047,Z2047⟩,⟨(R u86 Z2779 86),Z7537,(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u109 Z3147 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z829 u78 78),(R (R Z4238 u56 56) u120 120),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1525,Z5289,Z1525,Z1525⟩,⟨(R u43 Z2249 43),Z6906,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u65 Z226 65),Z3395,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1038,(R (R Z4709 u56 56) u120 120),Z1038,Z1038⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5627 u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2482 u128 128),Z7200,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z386,Z3619,Z386,Z386⟩,⟨(R u87 Z1198 87),Z4949,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u109 Z1930 109),Z5744,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2626,(R Z7401 u92 92),Z2626,Z2626⟩⟩,⟨⟨(R Z588 u16 16),Z3859,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1371,(R Z5138 u78 78),Z1371,Z1371⟩,⟨Z2080,Z6316,Z2080,Z2080⟩,⟨(R u49 Z2898 49),(R Z7648 u92 92),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3211,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z933 u90 90),(R Z4466 u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1584,(R Z5351 u90 90),Z1584,Z1584⟩,⟨(R u45 Z2300 45),Z6987,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z273 u22 22),Z3460,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u86 Z1123 86),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1778,Z5653,Z1778,Z1778⟩,⟨(R u113 Z2510 113),(R Z7251 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z405,Z3677,Z405,Z405⟩,⟨(R u86 Z1238 86),Z5007,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z1973,(R (R Z5775 u56 56) u120 120),Z1973,Z1973⟩,⟨(R Z2676 u120 120),Z7438,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u45 Z625 45),Z3984,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1414,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1414,Z1414⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6722,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 Z2978 126),Z7700,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u107 Z3045 107),Z7773,(R u65 Z19 65)⟩,⟨(R Z748 u16 16),(R (R Z4108 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1439,(R Z5241 u90 90),Z1439,Z1439⟩,⟨(R u43 Z2216 43),(R Z6796 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z167,Z3318,Z167,Z167⟩,⟨Z993,Z4552,Z993,Z993⟩,⟨(R u87 Z1615 87),Z5407,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2326 109),Z7098,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z335,Z3525,Z335,Z335⟩,⟨(R u86 Z1143 86),(R (R Z4864 u56 56) u120 120),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1856,Z5695,Z1856,Z1856⟩,⟨(R u49 Z2531 49),(R Z7302 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3741,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1309,(R (R Z5047 u56 56) u120 120),Z1309,Z1309⟩,⟨Z2017,(R (R Z5839 u56 56) u120 120),Z2017,Z2017⟩,⟨Z2734,(R Z7502 u92 92),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3102 u92 92),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,(R Z4168 u78 78),Z811,Z811⟩,⟨Z1503,Z5265,Z1503,Z1503⟩,⟨(R u107 Z2237 107),Z6849,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z191,Z3359,Z191,Z191⟩,⟨Z1009,(R (R Z4660 u56 56) u120 120),Z1009,Z1009⟩,⟨(R Z1646 u16 16),(R (R (R Z5604 u56 56) u90 90) u120 120),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7179 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z366,Z3583,Z366,Z366⟩,⟨(R u87 Z1186 87),Z4925,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1884,(R (R Z5721 u56 56) u120 120),Z1884,Z1884⟩,⟨(R u49 Z2587 49),(R (R Z7356 u16 16) u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3813,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1325,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1325,Z1325⟩,⟨Z2051,Z6006,Z2051,Z2051⟩,⟨Z2804,(R Z7588 u92 92),Z2804,Z2804⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 Z3191 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4298 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1545 u22 22) u62 62),Z5302,(R (R Z1545 u22 22) u62 62),(R (R Z1545 u22 22) u62 62)⟩,⟨(R u107 Z2269 107),Z6915,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3417,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1062,(R (R Z4717 u56 56) u120 120),Z1062,Z1062⟩,⟨Z1746,(R Z5632 u90 90),Z1746,Z1746⟩,⟨(R Z2486 u128 128),Z7218,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z392,Z3637,Z392,Z392⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z4986 u90 90),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z1950,Z5751,Z1950,Z1950⟩,⟨(R Z2650 u56 56),(R Z7413 u92 92),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z592,Z3867,Z592,Z592⟩,⟨Z1385,(R Z5147 u78 78),Z1385,Z1385⟩,⟨Z2088,(R Z6456 u92 92),Z2088,Z2088⟩,⟨(R u113 Z2928 113),Z7653,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 Z3220 64),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z958 u23 23),Z4496,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1599,Z5360,Z1599,Z1599⟩,⟨(R u45 Z2309 45),(R Z6999 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u86 Z285 86),Z3465,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u86 Z1127 86),(R Z4786 u90 90),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1782,Z5660,Z1782,Z1782⟩,⟨(R u113 Z2514 113),Z7258,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3684,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,Z5012,Z1254,Z1254⟩,⟨Z1982,(R (R Z5783 u56 56) u120 120),Z1982,Z1982⟩,⟨Z2681,Z7442,Z2681,Z2681⟩⟩,⟨⟨(R u109 Z657 109),Z4012,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1418,(R Z5178 u78 78),Z1418,Z1418⟩,⟨Z2175,(R Z6754 u92 92),Z2175,Z2175⟩,⟨(R u126 Z2989 126),Z7721,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3059 64),Z7779,(R u65 Z23 65)⟩,⟨Z753,(R (R Z4138 u78 78) u90 90),Z753,Z753⟩,⟨Z1470,(R Z5246 u90 90),Z1470,Z1470⟩,⟨(R u43 Z2224 43),Z6809,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z176,Z3322,Z176,Z176⟩,⟨Z997,Z4562,Z997,Z997⟩,⟨Z1621,(R (R Z5412 u56 56) u120 120),Z1621,Z1621⟩,⟨(R u45 Z2330 45),Z7126,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u87 Z343 87),Z3548,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u86 Z1147 86),(R (R Z4872 u56 56) u120 120),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z1863,Z5701,Z1863,Z1863⟩,⟨(R u113 Z2551 113),(R Z7315 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z3760,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1313,(R (R Z5053 u56 56) u120 120),Z1313,Z1313⟩,⟨Z2023,(R (R Z5849 u56 56) u120 120),Z2023,Z2023⟩,⟨(R (R (R Z2758 u22 22) u56 56) u62 62),(R Z7522 u92 92),(R (R (R Z2758 u22 22) u56 56) u62 62),(R (R (R Z2758 u22 22) u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u45 Z3121 45),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z821,(R Z4188 u78 78),Z821,Z821⟩,⟨Z1514,Z5271,Z1514,Z1514⟩,⟨(R u107 Z2241 107),Z6853,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3378,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1021,(R (R Z4680 u56 56) u120 120),Z1021,Z1021⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z5609 u90 90),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7185 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z375 u16 16),Z3595,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u87 Z1190 87),Z4932,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1888,Z5729,Z1888,Z1888⟩,⟨(R u113 Z2603 113),(R Z7362 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3823,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1329,(R (R Z5122 u78 78) u90 90),Z1329,Z1329⟩,⟨Z2058,(R Z6170 u16 16),Z2058,Z2058⟩,⟨(R u87 Z2828 87),Z7600,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩⟩,⟨⟨⟨Z88,(R u126 Z3203 126),Z88,Z88⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4432 u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u126 (R u86 Z1560 86) 126),(R (R Z5309 u56 56) u120 120),(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,⟨(R u107 Z2273 107),Z6937,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z251,Z3436,Z251,Z251⟩,⟨(R Z1067 u22 22),Z4740,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1755,(R Z5640 u90 90),Z1755,Z1755⟩,⟨(R u49 Z2495 49),Z7233,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z397,Z3653,Z397,Z397⟩,⟨(R (R Z1226 u23 23) u56 56),Z4992,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z1962,Z5758,Z1962,Z1962⟩,⟨Z2662,(R Z7424 u92 92),Z2662,Z2662⟩⟩,⟨⟨(R Z612 u92 92),Z3881,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1400,(R Z5151 u78 78),Z1400,Z1400⟩,⟨(R Z2098 u120 120),Z6476,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2946,Z7657,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z141,(R Z3258 u128 128),Z141,Z141⟩,⟨(R u87 Z968 87),(R (R Z4500 u56 56) u120 120),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u87 Z1603 87),Z5374,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2313 109),Z7004,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z300,Z3491,Z300,Z300⟩,⟨(R u86 Z1131 86),(R Z4830 u90 90),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨(R u107 Z1818 107),Z5666,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2518 113),Z7262,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3710,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1276,(R (R Z5017 u56 56) u120 120),Z1276,Z1276⟩,⟨Z1987,(R (R Z5798 u56 56) u120 120),Z1987,Z1987⟩,⟨(R u49 Z2693 49),(R Z7448 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u109 Z664 109),Z4048,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1422,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1422,Z1422⟩,⟨Z2179,(R Z6768 u16 16),Z2179,Z2179⟩,⟨(R u43 Z3009 43),(R Z7734 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3067,Z7785,(R u65 Z28 65)⟩,⟨Z772,(R Z4148 u78 78),Z772,Z772⟩,⟨Z1487,(R (R Z5254 u56 56) u120 120),Z1487,Z1487⟩,⟨(R u107 Z2228 107),Z6823,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z183,Z3328,Z183,Z183⟩,⟨Z1001,(R (R Z4576 u56 56) u120 120),Z1001,Z1001⟩,⟨(R u64 Z1629 64),(R Z5588 u90 90),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u45 Z2336 45),Z7139,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z353,Z3564,Z353,Z353⟩,⟨(R u87 Z1178 87),(R (R Z4894 u56 56) u120 120),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1873,Z5709,Z1873,Z1873⟩,⟨(R u113 Z2555 113),(R Z7335 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u43 Z521 43),Z3767,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1317,(R Z5064 u78 78),Z1317,Z1317⟩,⟨Z2041,Z5856,Z2041,Z2041⟩,⟨(R u126 (R u86 Z2769 86) 126),Z7533,(R u126 (R u86 Z2769 86) 126),(R u126 (R u86 Z2769 86) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u126 (R u109 Z3139 109) 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z825 u78 78),Z4224,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1518,Z5276,Z1518,Z1518⟩,⟨(R u43 Z2245 43),Z6870,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3388,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1031,Z4698,Z1031,Z1031⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5614 u90 90),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨Z2435,(R Z7192 u92 92),Z2435,Z2435⟩⟩,⟨⟨Z381,Z3614,Z381,Z381⟩,⟨(R u87 Z1194 87),(R Z4939 u90 90),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 Z1905 45),(R (R Z5739 u56 56) u120 120),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2613 113),(R Z7366 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z573,Z3845,Z573,Z573⟩,⟨Z1361,(R Z5128 u78 78),Z1361,Z1361⟩,⟨Z2067,Z6306,Z2067,Z2067⟩,⟨(R u87 Z2832 87),Z7634,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R u126 Z3207 126) u128 128),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z906 u22 22),(R Z4452 u90 90),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1576,(R Z5345 u90 90),Z1576,Z1576⟩,⟨(R u107 Z2277 107),Z6962,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R Z268 u22 22),Z3454,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1076 86),(R Z4751 u78 78),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1770,(R Z5646 u90 90),Z1770,Z1770⟩,⟨(R u113 Z2506 113),Z7246,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z401,Z3671,Z401,Z401⟩,⟨(R u87 (R u86 Z1230 86) 87),Z5001,(R u87 (R u86 Z1230 86) 87),(R u87 (R u86 Z1230 86) 87)⟩,⟨Z1967,(R (R Z5770 u56 56) u120 120),Z1967,Z1967⟩,⟨Z2669,(R Z7434 u92 92),Z2669,Z2669⟩⟩,⟨⟨(R Z616 u92 92),Z3892,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1409 u92 92),(R Z5156 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6552 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2970,(R Z7691 u92 92),Z2970,Z2970⟩⟩⟩,⟨⟨⟨Z158,Z3263,Z158,Z158⟩,⟨(R u87 Z980 87),Z4524,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u87 Z1607 87),(R (R Z5378 u56 56) u120 120),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2317 109),Z7044,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z321 u23 23),Z3498,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u86 Z1135 86),(R (R Z4845 u56 56) u120 120),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u107 Z1830 107),Z5671,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2523 49),Z7278,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z472,Z3716,Z472,Z472⟩,⟨Z1296,(R (R Z5025 u56 56) u120 120),Z1296,Z1296⟩,⟨Z1993,(R (R Z5813 u56 56) u120 120),Z1993,Z1993⟩,⟨(R u113 Z2712 113),Z7455,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z693 u16 16),Z4076,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1426,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1426,Z1426⟩,⟨Z2202,Z6779,Z2202,Z2202⟩,⟨(R u107 Z3028 107),(R Z7738 u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u107 Z3041 107),Z7769,(R u1 Z4 1)⟩,⟨Z724,Z4100,Z724,Z724⟩,⟨Z1431,(R Z5235 u90 90),Z1431,Z1431⟩,⟨(R u43 Z2212 43),Z6787,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z164,(R u64 (R (R Z3286 u56 56) u62 62) 64),Z164,Z164⟩,⟨Z990,(R (R Z4539 u56 56) u120 120),Z990,Z990⟩,⟨(R u87 Z1612 87),(R (R Z5399 u56 56) u120 120),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2323 109),(R Z7085 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u87 Z332 87),Z3517,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u86 Z1140 86),Z4859,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1849,(R (R Z5689 u56 56) u120 120),Z1849,Z1849⟩,⟨(R u49 Z2528 49),(R (R Z7297 u16 16) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z489,Z3733,Z489,Z489⟩,⟨(R Z1305 u90 90),(R (R Z5043 u56 56) u120 120),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2006,Z5831,Z2006,Z2006⟩,⟨(R u113 Z2720 113),Z7466,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3099 u128 128),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z808,(R Z4160 u78 78),Z808,Z808⟩,⟨Z1497,Z5262,Z1497,Z1497⟩,⟨(R u107 Z2234 107),(R Z6842 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z188,Z3352,Z188,Z188⟩,⟨Z1006,(R (R Z4634 u56 56) u120 120),Z1006,Z1006⟩,⟨(R u64 Z1638 64),(R Z5600 u90 90),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u109 Z2360 109),(R Z7173 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z360,Z3574,Z360,Z360⟩,⟨(R u87 Z1183 87),(R Z4916 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1880,Z5716,Z1880,Z1880⟩,⟨(R u49 Z2576 49),(R (R Z7353 u16 16) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3800,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1322,(R Z5072 u78 78),Z1322,Z1322⟩,⟨Z2048,(R (R Z5865 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u126 (R u86 Z2780 86) 126),Z7569,(R u126 (R u86 Z2780 86) 126),(R u126 (R u86 Z2780 86) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u109 Z3150 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4240 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1531,(R (R Z5294 u56 56) u120 120),Z1531,Z1531⟩,⟨(R u43 Z2250 43),(R Z6907 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R u65 Z227 65),Z3399,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1040 u92 92),(R (R Z4710 u56 56) u120 120),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1731,(R (R (R Z5628 u56 56) u90 90) u120 120),Z1731,Z1731⟩,⟨Z2483,Z7206,Z2483,Z2483⟩⟩,⟨⟨Z388,Z3620,Z388,Z388⟩,⟨(R u87 Z1199 87),(R Z4979 u90 90),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u109 Z1931 109),Z5746,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2628,Z7402,Z2628,Z2628⟩⟩,⟨⟨Z589,Z3860,Z589,Z589⟩,⟨Z1381,(R Z5143 u78 78),Z1381,Z1381⟩,⟨Z2082,Z6320,Z2082,Z2082⟩,⟨(R u49 Z2902 49),(R Z7649 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u64 Z3213 64),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z936,(R Z4468 u90 90),Z936,Z936⟩,⟨Z1585,Z5353,Z1585,Z1585⟩,⟨(R u45 Z2301 45),Z6990,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u86 Z276 86),Z3462,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u86 Z1124 86),(R Z4765 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1779,Z5655,Z1779,Z1779⟩,⟨(R u113 Z2511 113),(R Z7253 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z406,Z3680,Z406,Z406⟩,⟨(R u86 Z1239 86),(R (R Z5008 u56 56) u120 120),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨Z1975,Z5776,Z1975,Z1975⟩,⟨(R Z2677 u120 120),Z7439,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4000 u90 90),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1415,(R Z5172 u78 78),Z1415,Z1415⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6725,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z2983 126),Z7701,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3047,Z7776,(R u65 Z20 65)⟩,⟨(R Z749 u16 16),Z4120,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1466,(R Z5242 u90 90),Z1466,Z1466⟩,⟨(R u43 Z2218 43),Z6797,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z172,Z3319,Z172,Z172⟩,⟨Z994,Z4554,Z994,Z994⟩,⟨(R u87 Z1616 87),(R (R Z5408 u56 56) u120 120),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2327 109),Z7109,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u87 Z336 87),Z3545,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u86 Z1144 86),Z4865,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1858,Z5697,Z1858,Z1858⟩,⟨(R u49 Z2532 49),(R Z7305 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z3756,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1310,Z5048,Z1310,Z1310⟩,⟨Z2018,Z5842,Z2018,Z2018⟩,⟨(R (R Z2755 u56 56) u62 62),Z7503,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3103 u92 92) u128 128),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z812,(R Z4172 u78 78),Z812,Z812⟩,⟨Z1509,Z5267,Z1509,Z1509⟩,⟨(R u107 Z2238 107),Z6850,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z192,Z3372,Z192,Z192⟩,⟨Z1016,Z4674,Z1016,Z1016⟩,⟨Z1654,(R Z5605 u90 90),Z1654,Z1654⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7180 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z369,Z3589,Z369,Z369⟩,⟨(R u87 Z1187 87),Z4926,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1885,Z5722,Z1885,Z1885⟩,⟨(R u49 Z2588 49),(R (R Z7357 u16 16) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3816,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1326,(R Z5085 u78 78),Z1326,Z1326⟩,⟨Z2053,Z6008,Z2053,Z2053⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7595 u92 92),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 Z3193 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4300 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u86 Z1547 86),(R (R Z5303 u56 56) u120 120),(R u86 Z1547 86),(R u86 Z1547 86)⟩,⟨(R u107 Z2270 107),(R (R Z6922 u16 16) u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3432,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z4718 u56 56) u120 120),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1748,(R (R (R Z5634 u56 56) u90 90) u120 120),Z1748,Z1748⟩,⟨(R u49 Z2490 49),Z7227,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z393,Z3639,Z393,Z393⟩,⟨(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z4987 u56 56) u90 90) u120 120),(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z1223 u22 22) u23 23) u56 56)⟩,⟨Z1955,Z5753,Z1955,Z1955⟩,⟨(R Z2651 u56 56),Z7414,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z596,Z3868,Z596,Z596⟩,⟨Z1397,(R Z5148 u78 78),Z1397,Z1397⟩,⟨Z2090,Z6457,Z2090,Z2090⟩,⟨(R u113 Z2934 113),Z7654,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3222,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z959 u23 23),(R (R Z4497 u56 56) u120 120),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u87 Z1600 87),Z5368,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2310 45),Z7001,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z286,Z3467,Z286,Z286⟩,⟨(R u86 Z1128 86),Z4793,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1784,Z5662,Z1784,Z1784⟩,⟨(R u113 Z2515 113),Z7259,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3688,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1255,Z5013,Z1255,Z1255⟩,⟨Z1984,(R (R Z5785 u56 56) u120 120),Z1984,Z1984⟩,⟨(R u49 Z2682 49),(R Z7444 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u109 Z659 109),Z4020,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1419,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1419,Z1419⟩,⟨Z2176,Z6755,Z2176,Z2176⟩,⟨(R Z2996 u90 90),Z7725,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3061,Z7782,(R u65 Z24 65)⟩,⟨Z756,(R (R Z4140 u78 78) u90 90),Z756,Z756⟩,⟨Z1471,Z5247,Z1471,Z1471⟩,⟨(R u43 Z2225 43),Z6812,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z178,Z3325,Z178,Z178⟩,⟨Z998,(R (R Z4573 u56 56) u120 120),Z998,Z998⟩,⟨Z1625,(R (R Z5414 u56 56) u120 120),Z1625,Z1625⟩,⟨(R u45 Z2331 45),(R Z7128 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z344,Z3551,Z344,Z344⟩,⟨(R u87 Z1175 87),(R (R Z4879 u56 56) u120 120),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1866,(R (R Z5702 u56 56) u120 120),Z1866,Z1866⟩,⟨(R u113 Z2552 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z512,Z3763,Z512,Z512⟩,⟨Z1314,Z5055,Z1314,Z1314⟩,⟨Z2028,Z5851,Z2028,Z2028⟩,⟨(R (R Z2759 u22 22) u62 62),(R Z7526 u92 92),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3127 u62 62),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z822,(R Z4204 u90 90),Z822,Z822⟩,⟨Z1515,Z5272,Z1515,Z1515⟩,⟨Z2242,Z6857,Z2242,Z2242⟩⟩,⟨⟨(R u1 Z200 1),Z3380,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1022,Z4692,Z1022,Z1022⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5611 u90 90),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7186 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z378 u16 16),Z3598,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1191 87),(R (R Z4933 u56 56) u120 120),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1889,Z5732,Z1889,Z1889⟩,⟨(R u113 Z2604 113),(R Z7363 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3825,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1330,(R (R (R (R Z5123 u56 56) u78 78) u90 90) u120 120),Z1330,Z1330⟩,⟨Z2060,Z6202,Z2060,Z2060⟩,⟨(R u87 Z2829 87),Z7601,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u126 Z3204 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z883,(R Z4440 u90 90),Z883,Z883⟩,⟨Z1572,Z5311,Z1572,Z1572⟩,⟨(R u107 Z2274 107),Z6944,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z256,Z3439,Z256,Z256⟩,⟨(R u87 (R u86 Z1070 86) 87),Z4741,(R u87 (R u86 Z1070 86) 87),(R u87 (R u86 Z1070 86) 87)⟩,⟨Z1756,(R Z5642 u90 90),Z1756,Z1756⟩,⟨(R u49 Z2497 49),(R Z7238 u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z398,Z3654,Z398,Z398⟩,⟨(R (R Z1227 u22 22) u56 56),Z4996,(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨Z1964,Z5760,Z1964,Z1964⟩,⟨Z2663,Z7425,Z2663,Z2663⟩⟩,⟨⟨Z613,Z3885,Z613,Z613⟩,⟨Z1401,(R Z5152 u78 78),Z1401,Z1401⟩,⟨(R Z2099 u120 120),Z6504,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2962,Z7658,Z2962,Z2962⟩⟩⟩,⟨⟨⟨Z146,(R Z3260 u128 128),Z146,Z146⟩,⟨(R u87 Z969 87),Z4514,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1604,Z5375,Z1604,Z1604⟩,⟨(R u109 Z2314 109),Z7005,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z304,Z3493,Z304,Z304⟩,⟨(R u86 Z1132 86),(R (R (R Z4834 u56 56) u90 90) u120 120),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u107 Z1819 107),Z5667,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2519 113),Z7263,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z455,Z3712,Z455,Z455⟩,⟨Z1278,Z5018,Z1278,Z1278⟩,⟨Z1988,(R (R Z5803 u56 56) u120 120),Z1988,Z1988⟩,⟨(R u49 Z2694 49),(R Z7451 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4052 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1423,(R Z5184 u78 78),Z1423,Z1423⟩,⟨Z2195,(R (R Z6769 u16 16) u92 92),Z2195,Z2195⟩,⟨(R u43 Z3016 43),(R Z7735 u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u64 Z3070 64),Z7787,(R u65 Z29 65)⟩,⟨Z773,(R Z4150 u78 78),Z773,Z773⟩,⟨Z1488,Z5255,Z1488,Z1488⟩,⟨(R u107 Z2229 107),Z6824,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z184,Z3339,Z184,Z184⟩,⟨Z1002,Z4580,Z1002,Z1002⟩,⟨Z1630,(R Z5593 u90 90),Z1630,Z1630⟩,⟨(R u45 Z2338 45),Z7140,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z354,Z3566,Z354,Z354⟩,⟨(R u87 Z1179 87),(R (R Z4898 u56 56) u120 120),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1875,Z5711,Z1875,Z1875⟩,⟨(R u113 Z2556 113),(R Z7338 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3773,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1318,(R Z5067 u78 78),Z1318,Z1318⟩,⟨Z2043,(R (R Z5857 u56 56) u120 120),Z2043,Z2043⟩,⟨(R u86 Z2770 86),Z7534,(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u126 (R u109 Z3141 109) 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z826 u78 78),Z4230,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1519,(R (R Z5281 u56 56) u120 120),Z1519,Z1519⟩,⟨(R u43 Z2246 43),Z6871,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u1 Z213 1),Z3392,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1034,Z4700,Z1034,Z1034⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5616 u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2457 u16 16),Z7193,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z383,Z3615,Z383,Z383⟩,⟨(R u87 Z1195 87),Z4942,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 Z1918 109),Z5740,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2614 113),(R Z7368 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z579,Z3847,Z579,Z579⟩,⟨Z1362,(R Z5133 u78 78),Z1362,Z1362⟩,⟨Z2076,Z6308,Z2076,Z2076⟩,⟨(R u87 Z2833 87),Z7641,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩⟩,⟨⟨⟨Z113,(R (R u126 Z3208 126) u128 128),Z113,Z113⟩,⟨(R Z908 u22 22),(R (R (R Z4454 u56 56) u90 90) u120 120),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1578,(R Z5347 u90 90),Z1578,Z1578⟩,⟨(R u107 Z2278 107),Z6973,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨(R Z270 u22 22),Z3455,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u86 Z1077 86),(R Z4757 u78 78),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1771,(R (R (R Z5647 u56 56) u90 90) u120 120),Z1771,Z1771⟩,⟨(R u113 Z2507 113),(R Z7248 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z402,Z3672,Z402,Z402⟩,⟨(R u87 Z1232 87),Z5002,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z1969,Z5771,Z1969,Z1969⟩,⟨Z2670,Z7435,Z2670,Z2670⟩⟩,⟨⟨(R Z617 u92 92),Z3976,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1410 u92 92),(R (R (R Z5161 u56 56) u78 78) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6582,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2972 u62 62),(R Z7692 u92 92),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨Z159,(R u64 Z3270 64),Z159,Z159⟩,⟨(R u87 Z981 87),Z4532,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1608,Z5379,Z1608,Z1608⟩,⟨(R u109 Z2319 109),(R Z7059 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z323 u23 23),Z3500,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u86 Z1136 86),Z4846,(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1833,(R (R Z5676 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2524 49),Z7281,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z475,Z3718,Z475,Z475⟩,⟨Z1299,(R (R Z5032 u56 56) u120 120),Z1299,Z1299⟩,⟨Z1994,Z5815,Z1994,Z1994⟩,⟨(R u113 Z2713 113),Z7456,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4080,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1427,(R Z5191 u78 78),Z1427,Z1427⟩,⟨Z2203,Z6781,Z2203,Z2203⟩,⟨(R u107 Z3031 107),(R Z7739 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u107 Z3042 107),Z7770,(R u1 Z8 1)⟩,⟨(R Z746 u16 16),Z4104,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1432,(R Z5236 u90 90),Z1432,Z1432⟩,⟨(R u43 Z2213 43),Z6788,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z165,(R u64 (R (R Z3290 u56 56) u62 62) 64),Z165,Z165⟩,⟨Z991,(R (R Z4540 u56 56) u120 120),Z991,Z991⟩,⟨(R u87 Z1613 87),Z5403,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2324 109),Z7086,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z333,Z3519,Z333,Z333⟩,⟨(R u86 Z1141 86),Z4861,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1850,Z5693,Z1850,Z1850⟩,⟨(R u49 Z2529 49),(R Z7298 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z500,Z3735,Z500,Z500⟩,⟨Z1306,Z5044,Z1306,Z1306⟩,⟨Z2008,(R (R Z5832 u56 56) u120 120),Z2008,Z2008⟩,⟨(R u113 Z2726 113),Z7477,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3100 u92 92) u128 128),Z35,Z35⟩,⟨Z809,(R Z4162 u78 78),Z809,Z809⟩,⟨Z1498,Z5263,Z1498,Z1498⟩,⟨(R u107 Z2235 107),(R Z6843 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z189,Z3353,Z189,Z189⟩,⟨Z1007,(R (R Z4636 u56 56) u120 120),Z1007,Z1007⟩,⟨(R u64 Z1640 64),(R Z5602 u90 90),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7177 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z363,Z3575,Z363,Z363⟩,⟨(R u87 Z1184 87),(R (R (R Z4917 u56 56) u78 78) u120 120),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1882,Z5719,Z1882,Z1882⟩,⟨(R u49 Z2579 49),(R (R Z7354 u16 16) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3810,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1323,(R Z5078 u78 78),Z1323,Z1323⟩,⟨Z2049,(R (R Z5870 u56 56) u120 120),Z2049,Z2049⟩,⟨Z2787,(R Z7578 u92 92),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u109 Z3151 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4252,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1540 u22 22),Z5298,(R Z1540 u22 22),(R Z1540 u22 22)⟩,⟨(R u43 Z2251 43),Z6908,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u65 Z231 65),Z3403,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1041 u92 92),(R (R Z4711 u56 56) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1742,(R Z5629 u90 90),Z1742,Z1742⟩,⟨(R Z2484 u128 128),Z7207,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z390,Z3632,Z390,Z390⟩,⟨Z1201,(R Z4981 u90 90),Z1201,Z1201⟩,⟨Z1939,(R (R Z5747 u56 56) u120 120),Z1939,Z1939⟩,⟨Z2642,Z7406,Z2642,Z2642⟩⟩,⟨⟨(R Z590 u16 16),Z3861,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1382,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1382,Z1382⟩,⟨Z2084,Z6332,Z2084,Z2084⟩,⟨(R u113 Z2921 113),(R Z7650 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 Z3215 64),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z956,Z4474,Z956,Z956⟩,⟨Z1588,Z5358,Z1588,Z1588⟩,⟨(R u45 Z2306 45),(R Z6992 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z277,Z3463,Z277,Z277⟩,⟨(R u86 Z1125 86),Z4774,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1780,Z5658,Z1780,Z1780⟩,⟨(R u113 Z2512 113),(R Z7255 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3682,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u86 Z1241 86),Z5009,(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨Z1976,(R (R Z5779 u56 56) u120 120),Z1976,Z1976⟩,⟨(R Z2679 u120 120),Z7440,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u45 Z628 45),Z4008,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1416,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1416,Z1416⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6739,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 Z2984 126),Z7703,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3052,Z7777,(R u65 Z21 65)⟩,⟨Z750,(R Z4124 u78 78),Z750,Z750⟩,⟨Z1467,(R (R (R Z5243 u56 56) u90 90) u120 120),Z1467,Z1467⟩,⟨(R u43 Z2222 43),Z6800,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z173,Z3320,Z173,Z173⟩,⟨Z995,Z4558,Z995,Z995⟩,⟨Z1617,Z5409,Z1617,Z1617⟩,⟨(R u109 Z2328 109),(R Z7118 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u87 Z340 87),Z3546,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u86 Z1145 86),Z4867,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1859,(R (R Z5698 u56 56) u120 120),Z1859,Z1859⟩,⟨(R u113 Z2549 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3758,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1311,Z5050,Z1311,Z1311⟩,⟨Z2020,(R (R Z5843 u56 56) u120 120),Z2020,Z2020⟩,⟨(R (R (R Z2756 u22 22) u56 56) u62 62),Z7507,(R (R (R Z2756 u22 22) u56 56) u62 62),(R (R (R Z2756 u22 22) u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3104 u92 92) u128 128),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z813,(R (R (R Z4174 u56 56) u78 78) u120 120),Z813,Z813⟩,⟨Z1510,Z5268,Z1510,Z1510⟩,⟨(R u107 Z2239 107),Z6851,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z193,Z3373,Z193,Z193⟩,⟨Z1018,Z4676,Z1018,Z1018⟩,⟨Z1659,(R Z5607 u90 90),Z1659,Z1659⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7181 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z372,Z3591,Z372,Z372⟩,⟨(R u87 Z1188 87),Z4927,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1886,Z5727,Z1886,Z1886⟩,⟨(R u49 Z2591 49),(R (R Z7358 u16 16) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3817,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1327,(R Z5087 u78 78),Z1327,Z1327⟩,⟨Z2054,(R Z6061 u92 92),Z2054,Z2054⟩,⟨(R (R Z2810 u23 23) u56 56),Z7598,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u126 Z3201 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4422 u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u126 Z1549 126),Z5304,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u107 Z2271 107),(R Z6923 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z247,Z3433,Z247,Z247⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z4719 u56 56) u120 120),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1749,(R Z5638 u90 90),Z1749,Z1749⟩,⟨(R u49 Z2491 49),(R Z7228 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z394,Z3641,Z394,Z394⟩,⟨(R (R (R Z1224 u22 22) u23 23) u56 56),(R Z4988 u90 90),(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z1224 u22 22) u23 23) u56 56)⟩,⟨Z1956,Z5755,Z1956,Z1956⟩,⟨(R Z2653 u56 56),Z7421,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z602,Z3875,Z602,Z602⟩,⟨Z1398,(R Z5149 u78 78),Z1398,Z1398⟩,⟨Z2093,Z6458,Z2093,Z2093⟩,⟨(R u113 Z2937 113),Z7655,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3237,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z962 u23 23),(R (R Z4498 u56 56) u120 120),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1601,(R (R Z5369 u56 56) u120 120),Z1601,Z1601⟩,⟨(R u45 Z2311 45),Z7002,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u86 Z289 86),Z3488,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u86 Z1129 86),(R (R Z4795 u56 56) u120 120),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨(R u43 Z1789 43),Z5663,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2516 113),Z7260,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3707,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1257,Z5015,Z1257,Z1257⟩,⟨Z1985,(R (R Z5792 u56 56) u120 120),Z1985,Z1985⟩,⟨(R u49 Z2688 49),(R Z7445 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4034 u56 56) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1420,(R Z5180 u78 78),Z1420,Z1420⟩,⟨Z2177,Z6756,Z2177,Z2177⟩,⟨Z2999,Z7728,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3063 64),Z7783,(R u65 Z25 65)⟩,⟨Z758,(R Z4142 u78 78),Z758,Z758⟩,⟨Z1473,Z5248,Z1473,Z1473⟩,⟨(R u107 Z2226 107),(R Z6819 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z179,Z3326,Z179,Z179⟩,⟨Z999,(R (R Z4574 u56 56) u120 120),Z999,Z999⟩,⟨Z1626,Z5416,Z1626,Z1626⟩,⟨(R u45 Z2333 45),Z7137,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u87 Z346 87),Z3553,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1176 87),(R (R Z4885 u56 56) u120 120),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1869,(R (R Z5704 u56 56) u120 120),Z1869,Z1869⟩,⟨(R u113 Z2553 113),(R (R Z7333 u16 16) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u43 Z516 43),Z3764,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1315,(R Z5057 u78 78),Z1315,Z1315⟩,⟨Z2032,(R (R Z5853 u56 56) u120 120),Z2032,Z2032⟩,⟨(R (R (R Z2760 u22 22) u56 56) u62 62),Z7531,(R (R (R Z2760 u22 22) u56 56) u62 62),(R (R (R Z2760 u22 22) u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 (R u109 Z3134 109) 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z823,Z4214,Z823,Z823⟩,⟨Z1516,(R (R Z5273 u56 56) u120 120),Z1516,Z1516⟩,⟨(R u43 Z2243 43),Z6863,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u1 Z201 1),Z3382,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1025,(R (R Z4694 u56 56) u120 120),Z1025,Z1025⟩,⟨(R Z1675 u128 128),(R Z5612 u90 90),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7190,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z379 u16 16),Z3601,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1192 87),Z4934,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1890,(R (R Z5734 u56 56) u120 120),Z1890,Z1890⟩,⟨(R u113 Z2605 113),(R Z7364 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z559,Z3830,Z559,Z559⟩,⟨Z1333,(R (R Z5124 u78 78) u90 90),Z1333,Z1333⟩,⟨Z2062,(R (R Z6254 u16 16) u92 92),Z2062,Z2062⟩,⟨Z2830,Z7602,Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R u126 Z3205 126) u128 128),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z904 u22 22),(R Z4448 u90 90),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1573,(R Z5342 u90 90),Z1573,Z1573⟩,⟨(R u107 Z2275 107),(R Z6949 u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z258,Z3451,Z258,Z258⟩,⟨(R u87 (R u86 Z1071 86) 87),Z4745,(R u87 (R u86 Z1071 86) 87),(R u87 (R u86 Z1071 86) 87)⟩,⟨Z1768,(R (R (R Z5643 u56 56) u90 90) u120 120),Z1768,Z1768⟩,⟨(R u49 Z2503 49),Z7239,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z399,Z3656,Z399,Z399⟩,⟨(R u87 (R u86 Z1228 86) 87),(R (R Z4998 u56 56) u120 120),(R u87 (R u86 Z1228 86) 87),(R u87 (R u86 Z1228 86) 87)⟩,⟨Z1965,(R (R Z5764 u56 56) u120 120),Z1965,Z1965⟩,⟨Z2664,Z7429,Z2664,Z2664⟩⟩,⟨⟨(R Z614 u92 92),Z3886,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1407 u92 92),(R (R (R Z5153 u56 56) u78 78) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2100 u120 120),Z6526,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2966,(R Z7688 u92 92),Z2966,Z2966⟩⟩⟩,⟨⟨⟨Z148,(R Z3261 u128 128),Z148,Z148⟩,⟨Z971,Z4516,Z971,Z971⟩,⟨Z1605,Z5376,Z1605,Z1605⟩,⟨(R u109 Z2315 109),Z7006,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z307,Z3495,Z307,Z307⟩,⟨(R u86 Z1133 86),Z4838,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u107 Z1827 107),(R (R Z5668 u56 56) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),Z7265,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z459,Z3713,Z459,Z459⟩,⟨Z1292,Z5023,Z1292,Z1292⟩,⟨Z1990,(R (R Z5807 u56 56) u120 120),Z1990,Z1990⟩,⟨(R u49 Z2700 49),Z7453,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z688,Z4056,Z688,Z688⟩,⟨Z1424,(R Z5186 u78 78),Z1424,Z1424⟩,⟨Z2200,(R Z6770 u16 16),Z2200,Z2200⟩,⟨(R u43 Z3018 43),(R Z7736 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3076,Z7788,(R u65 Z30 65)⟩,⟨Z774,(R Z4152 u78 78),Z774,Z774⟩,⟨Z1489,Z5257,Z1489,Z1489⟩,⟨(R u107 Z2230 107),Z6833,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z185,Z3343,Z185,Z185⟩,⟨Z1003,(R (R Z4608 u56 56) u120 120),Z1003,Z1003⟩,⟨(R u64 Z1632 64),(R (R (R Z5594 u56 56) u90 90) u120 120),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u109 Z2356 109),Z7141,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z356,Z3569,Z356,Z356⟩,⟨(R u87 Z1180 87),(R (R Z4900 u56 56) u120 120),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1876,Z5712,Z1876,Z1876⟩,⟨(R u113 Z2557 113),(R (R Z7343 u16 16) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u43 Z525 43),Z3794,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1319,(R Z5068 u78 78),Z1319,Z1319⟩,⟨Z2044,(R (R Z5859 u56 56) u120 120),Z2044,Z2044⟩,⟨(R u126 Z2777 126),Z7535,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 Z3143 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z827 u78 78),Z4232,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1520,Z5282,Z1520,Z1520⟩,⟨(R u43 Z2247 43),Z6872,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3393,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1036 u92 92),Z4706,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5620 u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2476,Z7194,Z2476,Z2476⟩⟩,⟨⟨Z384,Z3616,Z384,Z384⟩,⟨(R u87 Z1196 87),Z4946,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 Z1924 109),Z5742,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2616 113),Z7399,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z586 u16 16),Z3852,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1365,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1365,Z1365⟩,⟨Z2077,(R Z6312 u92 92),Z2077,Z2077⟩,⟨(R Z2834 u120 120),(R Z7643 u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u126 Z3209 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z921 86),(R (R (R Z4456 u56 56) u90 90) u120 120),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1579,(R (R (R Z5348 u56 56) u90 90) u120 120),Z1579,Z1579⟩,⟨(R u45 Z2298 45),Z6977,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z271 u22 22),Z3456,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u87 Z1083 87),(R Z4758 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1772,(R (R (R Z5649 u56 56) u90 90) u120 120),Z1772,Z1772⟩,⟨(R u113 Z2508 113),(R Z7249 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z403,Z3674,Z403,Z403⟩,⟨(R u87 Z1233 87),Z5004,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z1970,Z5773,Z1970,Z1970⟩,⟨Z2674,Z7436,Z2674,Z2674⟩⟩,⟨⟨Z618,(R Z3978 u78 78),Z618,Z618⟩,⟨(R Z1411 u92 92),(R Z5162 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6584,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u126 Z2973 126),(R Z7695 u92 92),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩⟩,⟨⟨⟨Z160,(R u64 Z3271 64),Z160,Z160⟩,⟨Z982,Z4536,Z982,Z982⟩,⟨(R u87 Z1609 87),Z5381,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2320 109),(R Z7062 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z328,Z3501,Z328,Z328⟩,⟨(R u86 Z1137 86),Z4849,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1837,Z5677,Z1837,Z1837⟩,⟨(R u49 Z2525 49),(R Z7293 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z476,Z3719,Z476,Z476⟩,⟨(R Z1301 u90 90),Z5033,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z1995,(R (R Z5819 u56 56) u120 120),Z1995,Z1995⟩,⟨(R u113 Z2714 113),Z7457,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z695 u16 16),Z4084,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1428,(R Z5195 u90 90),Z1428,Z1428⟩,⟨Z2204,Z6782,Z2204,Z2204⟩,⟨(R u107 Z3033 107),(R Z7746 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u107 Z3044 107),Z7772,(R u1 Z18 1)⟩,⟨(R Z747 u16 16),(R (R Z4106 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1433,(R Z5237 u90 90),Z1433,Z1433⟩,⟨(R u43 Z2214 43),Z6794,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z166,Z3317,Z166,Z166⟩,⟨Z992,Z4542,Z992,Z992⟩,⟨Z1614,(R (R Z5404 u56 56) u120 120),Z1614,Z1614⟩,⟨(R u109 Z2325 109),Z7090,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u87 Z334 87),Z3521,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u86 Z1142 86),Z4863,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1853,(R (R Z5694 u56 56) u120 120),Z1853,Z1853⟩,⟨(R u49 Z2530 49),(R Z7301 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z3737,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1308,Z5046,Z1308,Z1308⟩,⟨Z2015,(R (R Z5834 u56 56) u120 120),Z2015,Z2015⟩,⟨Z2731,Z7492,Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3101 u92 92) u128 128),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z810,(R Z4166 u78 78),Z810,Z810⟩,⟨Z1499,(R (R Z5264 u56 56) u120 120),Z1499,Z1499⟩,⟨(R u107 Z2236 107),Z6848,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z190,Z3357,Z190,Z190⟩,⟨Z1008,Z4650,Z1008,Z1008⟩,⟨(R u64 Z1643 64),(R Z5603 u90 90),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7178 u16 16) u92 92),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z365,Z3578,Z365,Z365⟩,⟨(R u87 Z1185 87),(R Z4918 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1883,Z5720,Z1883,Z1883⟩,⟨(R u49 Z2586 49),(R (R Z7355 u16 16) u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3811,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1324,(R Z5083 u78 78),Z1324,Z1324⟩,⟨Z2050,(R Z5966 u16 16),Z2050,Z2050⟩,⟨Z2801,Z7586,Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u126 Z3189 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4266,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1541 u22 22) u62 62),(R (R Z5299 u56 56) u120 120),(R (R Z1541 u22 22) u62 62),(R (R Z1541 u22 22) u62 62)⟩,⟨(R u43 Z2252 43),Z6911,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3405,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1042,(R (R Z4712 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1744,(R Z5631 u90 90),Z1744,Z1744⟩,⟨(R Z2485 u128 128),(R Z7217 u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z391,Z3635,Z391,Z391⟩,⟨Z1218,(R Z4985 u90 90),Z1218,Z1218⟩,⟨Z1943,(R (R Z5749 u56 56) u120 120),Z1943,Z1943⟩,⟨Z2648,Z7412,Z2648,Z2648⟩⟩,⟨⟨(R Z591 u16 16),Z3866,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1383,(R Z5145 u78 78),Z1383,Z1383⟩,⟨Z2086,Z6342,Z2086,Z2086⟩,⟨(R u113 Z2924 113),Z7652,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 Z3218 64),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z957 u23 23),Z4476,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1591,(R (R Z5359 u56 56) u120 120),Z1591,Z1591⟩,⟨(R u45 Z2308 45),(R Z6995 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u86 Z283 86),Z3464,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u86 Z1126 86),(R (R Z4780 u56 56) u120 120),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1781,(R (R Z5659 u56 56) u120 120),Z1781,Z1781⟩,⟨(R u113 Z2513 113),Z7257,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z429,Z3683,Z429,Z429⟩,⟨Z1244,Z5011,Z1244,Z1244⟩,⟨Z1981,Z5780,Z1981,Z1981⟩,⟨(R Z2680 u120 120),Z7441,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u45 Z634 45),Z4010,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1417,(R Z5175 u78 78),Z1417,Z1417⟩,⟨Z2155,Z6742,Z2155,Z2155⟩,⟨Z2986,Z7710,Z2986,Z2986⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3056,Z7778,(R u65 Z22 65)⟩,⟨Z752,(R Z4128 u78 78),Z752,Z752⟩,⟨Z1468,(R Z5244 u90 90),Z1468,Z1468⟩,⟨(R u43 Z2223 43),Z6801,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z174,Z3321,Z174,Z174⟩,⟨Z996,Z4560,Z996,Z996⟩,⟨(R u87 Z1618 87),Z5411,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2329,Z7119,Z2329,Z2329⟩⟩,⟨⟨Z341,Z3547,Z341,Z341⟩,⟨(R u86 Z1146 86),Z4870,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1862,Z5699,Z1862,Z1862⟩,⟨(R u113 Z2550 113),(R Z7311 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z3759,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1312,(R (R Z5051 u56 56) u120 120),Z1312,Z1312⟩,⟨Z2021,(R (R Z5847 u56 56) u120 120),Z2021,Z2021⟩,⟨(R (R Z2757 u22 22) u56 56),Z7520,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3105,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z820,(R (R (R Z4176 u56 56) u78 78) u120 120),Z820,Z820⟩,⟨Z1513,Z5269,Z1513,Z1513⟩,⟨(R u107 Z2240 107),Z6852,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z194,Z3375,Z194,Z194⟩,⟨Z1019,(R (R Z4678 u56 56) u120 120),Z1019,Z1019⟩,⟨(R Z1672 u92 92),(R Z5608 u90 90),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7183 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z374 u16 16),Z3593,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u87 Z1189 87),Z4931,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1887,(R (R Z5728 u56 56) u120 120),Z1887,Z1887⟩,⟨(R u113 Z2602 113),(R (R Z7360 u16 16) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3820,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1328,(R (R Z5117 u78 78) u90 90),Z1328,Z1328⟩,⟨Z2056,(R Z6108 u16 16),Z2056,Z2056⟩,⟨Z2827,Z7599,Z2827,Z2827⟩⟩⟩,⟨⟨⟨Z87,(R u126 Z3202 126),Z87,Z87⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4430 u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u126 (R u86 Z1554 86) 126),(R (R Z5307 u56 56) u120 120),(R u126 (R u86 Z1554 86) 126),(R u126 (R u86 Z1554 86) 126)⟩,⟨(R u107 Z2272 107),Z6935,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z249,Z3434,Z249,Z249⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z4720 u56 56) u120 120),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1754,(R (R (R Z5639 u56 56) u90 90) u120 120),Z1754,Z1754⟩,⟨(R u49 Z2492 49),Z7229,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z396,Z3652,Z396,Z396⟩,⟨(R (R (R Z1225 u22 22) u23 23) u56 56),(R Z4990 u90 90),(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R (R Z1225 u22 22) u23 23) u56 56)⟩,⟨Z1959,(R (R Z5757 u56 56) u120 120),Z1959,Z1959⟩,⟨(R Z2654 u56 56),Z7423,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z609,Z3880,Z609,Z609⟩,⟨Z1399,(R Z5150 u78 78),Z1399,Z1399⟩,⟨(R Z2096 u120 120),Z6460,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2942,Z7656,Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z139,Z3255,Z139,Z139⟩,⟨(R u87 Z967 87),(R (R Z4499 u56 56) u120 120),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1602,Z5372,Z1602,Z1602⟩,⟨(R u45 Z2312 45),Z7003,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3489,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u86 Z1130 86),(R Z4828 u90 90),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨(R u107 Z1815 107),Z5664,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2517 113),Z7261,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3708,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1260,Z5016,Z1260,Z1260⟩,⟨Z1986,Z5793,Z1986,Z1986⟩,⟨(R u49 Z2692 49),(R Z7447 u92 92),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4036 u56 56) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1421,(R Z5182 u78 78),Z1421,Z1421⟩,⟨Z2178,Z6758,Z2178,Z2178⟩,⟨(R u43 Z3005 43),(R Z7733 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3065 64),Z7784,(R u65 Z27 65)⟩,⟨Z764,(R Z4144 u78 78),Z764,Z764⟩,⟨Z1477,Z5252,Z1477,Z1477⟩,⟨(R u107 Z2227 107),Z6820,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z181,Z3327,Z181,Z181⟩,⟨Z1000,(R (R Z4575 u56 56) u120 120),Z1000,Z1000⟩,⟨Z1627,(R Z5587 u90 90),Z1627,Z1627⟩,⟨(R u45 Z2334 45),Z7138,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z348,Z3557,Z348,Z348⟩,⟨(R u87 Z1177 87),(R (R Z4890 u56 56) u120 120),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1870,Z5708,Z1870,Z1870⟩,⟨(R u113 Z2554 113),(R Z7334 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3765,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1316,(R Z5063 u78 78),Z1316,Z1316⟩,⟨Z2038,Z5854,Z2038,Z2038⟩,⟨(R u126 Z2768 126),Z7532,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u126 (R u109 Z3137 109) 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z824 u78 78),Z4216,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1517,Z5274,Z1517,Z1517⟩,⟨(R u43 Z2244 43),Z6869,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u1 Z205 1),Z3385,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1028,(R (R Z4696 u56 56) u120 120),Z1028,Z1028⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R (R Z5613 u56 56) u90 90) u120 120),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7191,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z380,Z3613,Z380,Z380⟩,⟨(R u87 Z1193 87),Z4936,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u45 Z1892 45),Z5738,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2612 113),(R Z7365 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z565,Z3842,Z565,Z565⟩,⟨Z1360,(R (R Z5126 u78 78) u90 90),Z1360,Z1360⟩,⟨Z2064,Z6304,Z2064,Z2064⟩,⟨(R u87 Z2831 87),(R Z7633 u92 92),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R u126 Z3206 126) u128 128),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z905 u22 22),(R Z4450 u90 90),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1575,(R Z5344 u90 90),Z1575,Z1575⟩,⟨(R u107 Z2276 107),Z6950,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z262,Z3452,Z262,Z262⟩,⟨(R u87 (R u86 Z1072 86) 87),(R (R Z4747 u56 56) u120 120),(R u87 (R u86 Z1072 86) 87),(R u87 (R u86 Z1072 86) 87)⟩,⟨Z1769,(R Z5644 u90 90),Z1769,Z1769⟩,⟨(R u49 Z2505 49),Z7240,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z400,Z3660,Z400,Z400⟩,⟨(R u87 (R u86 Z1229 86) 87),Z4999,(R u87 (R u86 Z1229 86) 87),(R u87 (R u86 Z1229 86) 87)⟩,⟨Z1966,Z5765,Z1966,Z1966⟩,⟨Z2668,Z7432,Z2668,Z2668⟩⟩,⟨⟨(R Z615 u92 92),Z3890,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1408 u92 92),(R Z5154 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2101 u120 120),(R Z6540 u92 92),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R Z2968 u62 62),(R Z7689 u92 92),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨Z152,(R Z3262 u128 128),Z152,Z152⟩,⟨(R u87 Z979 87),Z4520,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u87 Z1606 87),Z5377,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2316 109),Z7007,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z309,Z3496,Z309,Z309⟩,⟨(R u86 Z1134 86),Z4839,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u107 Z1828 107),Z5669,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,Z7270,Z2522,Z2522⟩⟩,⟨⟨Z471,Z3715,Z471,Z471⟩,⟨Z1293,Z5024,Z1293,Z1293⟩,⟨Z1991,(R (R Z5811 u56 56) u120 120),Z1991,Z1991⟩,⟨(R u113 Z2708 113),Z7454,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4072 u90 90),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1425,(R (R (R Z5187 u56 56) u78 78) u120 120),Z1425,Z1425⟩,⟨Z2201,(R Z6773 u16 16),Z2201,Z2201⟩,⟨Z3021,(R Z7737 u92 92),Z3021,Z3021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3080,Z7791,(R u65 Z31 65)⟩,⟨Z775,(R Z4156 u78 78),Z775,Z775⟩,⟨Z1490,Z5258,Z1490,Z1490⟩,⟨(R u107 Z2232 107),Z6837,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z186,Z3345,Z186,Z186⟩,⟨Z1004,Z4626,Z1004,Z1004⟩,⟨(R u64 Z1634 64),(R Z5595 u90 90),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u109 Z2357 109),Z7142,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z357,Z3570,Z357,Z357⟩,⟨(R u87 Z1181 87),Z4902,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1877,(R (R Z5713 u56 56) u120 120),Z1877,Z1877⟩,⟨(R u113 Z2558 113),(R Z7347 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u43 Z530 43),Z3795,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1320,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1320,Z1320⟩,⟨Z2046,Z5861,Z2046,Z2046⟩,⟨(R u126 (R u86 Z2778 86) 126),Z7536,(R u126 (R u86 Z2778 86) 126),(R u126 (R u86 Z2778 86) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u109 Z3145 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z828,Z4236,Z828,Z828⟩,⟨Z1522,(R (R Z5288 u56 56) u120 120),Z1522,Z1522⟩,⟨(R u43 Z2248 43),Z6892,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨(R u65 Z225 65),Z3394,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1037 u92 92),Z4708,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5621 u56 56) u90 90) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2479,Z7196,Z2479,Z2479⟩⟩,⟨⟨Z385,Z3618,Z385,Z385⟩,⟨(R u87 Z1197 87),(R (R Z4948 u56 56) u120 120),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 Z1925 109),(R (R Z5743 u56 56) u120 120),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2617 113),Z7400,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3854,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1368,(R Z5135 u78 78),Z1368,Z1368⟩,⟨Z2079,Z6314,Z2079,Z2079⟩,⟨Z2893,(R Z7647 u92 92),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R u126 Z3210 126) u128 128),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z922 86),(R Z4458 u90 90),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1582,(R Z5349 u90 90),Z1582,Z1582⟩,⟨(R u45 Z2299 45),(R Z6982 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z272 u22 22),Z3458,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u86 Z1122 86),(R Z4759 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1774,(R Z5651 u90 90),Z1774,Z1774⟩,⟨(R u113 Z2509 113),(R Z7250 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z404,Z3675,Z404,Z404⟩,⟨(R u87 Z1235 87),Z5006,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z1972,Z5774,Z1972,Z1972⟩,⟨(R Z2675 u120 120),Z7437,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u45 Z622 45),(R Z3980 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1412,(R Z5167 u78 78),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6721 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2975,Z7698,Z2975,Z2975⟩⟩⟩,⟨⟨⟨Z161,(R u64 Z3274 64),Z161,Z161⟩,⟨Z986,(R (R Z4537 u56 56) u120 120),Z986,Z986⟩,⟨Z1610,Z5384,Z1610,Z1610⟩,⟨(R u109 Z2321 109),Z7071,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u87 Z329 87),Z3505,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u86 Z1138 86),(R (R Z4855 u56 56) u120 120),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1841,(R (R Z5683 u56 56) u120 120),Z1841,Z1841⟩,⟨(R u49 Z2526 49),(R Z7295 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z478,Z3721,Z478,Z478⟩,⟨(R Z1302 u90 90),(R (R Z5038 u56 56) u120 120),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z1996,(R (R Z5824 u56 56) u120 120),Z1996,Z1996⟩,⟨(R u113 Z2718 113),Z7458,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z696,Z4092,Z696,Z696⟩,⟨Z1429,Z5198,Z1429,Z1429⟩,⟨Z2205,(R Z6783 u92 92),Z2205,Z2205⟩,⟨(R u107 Z3035 107),(R Z7757 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37081 ok37081)
