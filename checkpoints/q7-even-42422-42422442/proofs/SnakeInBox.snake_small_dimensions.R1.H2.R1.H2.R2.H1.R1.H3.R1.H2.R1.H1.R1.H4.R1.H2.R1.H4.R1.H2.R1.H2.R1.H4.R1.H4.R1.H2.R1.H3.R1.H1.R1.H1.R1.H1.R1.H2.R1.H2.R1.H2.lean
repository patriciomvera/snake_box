import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s30040 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144021517400522768) (lf 57349) (lf 57349)) (node (lf 26941055131685) (lf 138546787024924) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327135043605) (lf 123159530176596) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 93467883945996) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885787659) (lf 123151745310772) (lf 2885787659) (lf 2885787659)) (node (lf 64324987412517) (lf 94568603549726) (lf 64324987412517) (lf 64324987412517)) (node (lf 1663131) (lf 109956263641152) (lf 1663131) (lf 1663131)) (node (lf 139105067180221) (lf 129752305074196) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 97316511015053) (lf 900799095143366672) (lf 97316511015053) (lf 97316511015053)) (node (lf 125908377182341) (lf 524328) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852564549) (lf 1135039055815180400) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 96768029491236) (lf 3309861) (lf 3309861))) (node (node (lf 1279072873654419468) (lf 8855337954478412857360) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1695823) (lf 8855337969871575646252) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630956) (lf 765699906710355976) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3514795) (lf 8707800048277673082928) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 123156241842204) (lf 1597587) (lf 1597587)) (node (lf 130303739125925) (lf 123151745286172) (lf 130303739125925) (lf 130303739125925)) (node (lf 729111) (lf 102259682132020) (lf 729111) (lf 729111)) (node (lf 139104664576213) (lf 8707800028486463782924) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 42334217707533) (lf 139648916504640) (lf 42334217707533) (lf 42334217707533)) (node (lf 105016045559987) (lf 10604183582) (lf 105016045559987) (lf 105016045559987)) (node (lf 16980353237) (lf 113257751363648) (lf 16980353237) (lf 16980353237)) (node (lf 115457101795695841518534718) (lf 882798996190953514) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 114910844559497) (lf 8264852992934283558928) (lf 114910844559497) (lf 114910844559497)) (node (lf 8486430125394151096454) (lf 1080966172666970152) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 14161182740) (lf 7449927719) (lf 7449927719)) (node (lf 3162419) (lf 9003056033251550101540) (lf 3162419) (lf 3162419))) (node (node (lf 15100813457) (lf 927828389891653660) (lf 15100813457) (lf 15100813457)) (node (lf 8191291231262545068174) (lf 1144008871808794668) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574799) (lf 8560036922513145774088) (lf 69826572574799) (lf 69826572574799)) (node (lf 3244399) (lf 129754318340146) (lf 3244399) (lf 3244399)))) (node (node (node (lf 10000375941) (lf 107212987891742) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 138546787221532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1108007568621060294) (lf 113254932774964) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2089207) (lf 8560226076996030562318) (lf 2089207) (lf 2089207))) (node (node (lf 43432789811215) (lf 139651063988300) (lf 43432789811215) (lf 43432789811215)) (node (lf 9224227823600260169882) (lf 837756400163045406) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709622460577) (lf 139646433427520) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326217) (lf 1540256) (lf 3326217) (lf 3326217))) (node (node (lf 29139004465157) (lf 774698308798349328) (lf 29139004465157) (lf 29139004465157)) (node (lf 119311039013061) (lf 8053686312) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807456308923179341512744) (lf 1062972119015325738) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227973) (lf 9003056034351061729318) (lf 3227973) (lf 3227973))) (node (node (lf 94569074278532) (lf 8053391388) (lf 94569074278532) (lf 94569074278532)) (node (lf 62127843418185) (lf 123157785346106) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144045712696983758) (lf 107761266884616) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 3539321) (lf 129755123646526) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13356032135) (lf 13826023502) (lf 13356032135) (lf 13356032135)) (node (lf 11216124835161333661712) (lf 131949449314332) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 761883) (lf 102259682181178) (lf 761883) (lf 761883)) (node (lf 17114833147) (lf 8560036929110215540756) (lf 17114833147) (lf 17114833147))) (node (node (lf 1187857) (lf 1135030264486920288) (lf 1187857) (lf 1187857)) (node (lf 175926223028272) (lf 7822347315643144585246) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990887) (lf 1080987063388209228) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 7674593222366639472676) (lf 3293461) (lf 3293461))) (node (node (lf 118757994430600) (lf 1134986279256490000) (lf 118757994430600) (lf 118757994430600)) (node (lf 5167996939) (lf 113261241024556) (lf 5167996939) (lf 5167996939)) (node (lf 16846266603) (lf 15570985064) (lf 16846266603) (lf 16846266603)) (node (lf 3244369) (lf 107763548586026) (lf 3244369) (lf 3244369))) (node (node (lf 26940786647049) (lf 13825064988) (lf 26940786647049) (lf 26940786647049)) (node (lf 132506252353737) (lf 116561655005256) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107241) (lf 103364831576076) (lf 132507192107241) (lf 132507192107241)) (node (lf 3539327) (lf 8781713156148537688168) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1106053) (lf 13086556188) (lf 1106053) (lf 1106053)) (node (lf 59926403964965) (lf 102259682131996) (lf 59926403964965) (lf 59926403964965)) (node (lf 102762974726246480931749908) (lf 139652204838996) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16846315699) (lf 96766418878476) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476770955) (lf 102265520652346) (lf 11476770955) (lf 11476770955)) (node (lf 1387172460461588500) (lf 774706002426953758) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510321749) (lf 1080973869248479296) (lf 6510321749) (lf 6510321749)) (node (lf 139104127525053) (lf 801730904363253796) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 114908697059465) (lf 1080943082922541072) (lf 114908697059465) (lf 114908697059465)) (node (lf 8412670170696942895236) (lf 15033172008) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 14966390792) (lf 16443580645) (lf 16443580645)) (node (lf 3227943) (lf 1044938478649671716) (lf 3227943) (lf 3227943))) (node (node (lf 10551960982613777399822) (lf 1143993478645645328) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 100949364644900102929465358) (lf 1008900880974053420) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873069) (lf 10738532360) (lf 132507057873069) (lf 132507057873069)) (node (lf 3309923) (lf 8781695110963702595632) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2483101701) (lf 131948912074780) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 139646432968732) (lf 97318390243469) (lf 97318390243469)) (node (lf 778263) (lf 109955995140148) (lf 778263) (lf 778263)) (node (lf 138554908754132) (lf 129751768203276) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 81000834017446539126980612) (lf 927851487487967304) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103916399648923) (lf 86866519293982) (lf 103916399648923) (lf 103916399648923)) (node (lf 778271) (lf 1080980466318344256) (lf 778271) (lf 778271)) (node (lf 1148555360443547838) (lf 103365905481776) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 7674638247921714299016) (lf 9371657637358869921808) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 57729259970569) (lf 116553870213160) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 122608298491966) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 130852890460196) (lf 3359035) (lf 3359035))) (node (node (lf 352291) (lf 86869471903772) (lf 352291) (lf 352291)) (node (lf 1712209) (lf 622644) (lf 1712209) (lf 1712209)) (node (lf 140203907735787) (lf 846773496096096264) (lf 140203907735787) (lf 140203907735787)) (node (lf 3408241) (lf 1044942878306795588) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221666949) (lf 109955995164712) (lf 13221666949) (lf 13221666949)) (node (lf 35737416605737) (lf 113257751363612) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120901717) (lf 1144027563506122804) (lf 8120901717) (lf 8120901717)) (node (lf 1693419988264583272) (lf 130851414065166) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 87420906365067) (lf 1008922877850550356) (lf 87420906365067) (lf 87420906365067)) (node (lf 16912982188) (lf 954849988058808350) (lf 16912982188) (lf 16912982188)) (node (lf 1013431976714698912) (lf 1144024264971223112) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293453) (lf 13959954512) (lf 3293453) (lf 3293453))) (node (node (lf 14295408787) (lf 9664200720) (lf 14295408787) (lf 14295408787)) (node (lf 128106595131529) (lf 1135023662652096552) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 122608164405296) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408201) (lf 846773498377797674) (lf 3408201) (lf 3408201))) (node (node (lf 1324080283297005574) (lf 94561490010140) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 62127843418129) (lf 139650460008506) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856946225) (lf 127552476479496) (lf 62129856946225) (lf 62129856946225)) (node (lf 3391869) (lf 8707908145663846449220) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9740061023700435124228) (lf 16107724912) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16107577516) (lf 139646433427484) (lf 16107577516) (lf 16107577516)) (node (lf 104576584825608356753915930) (lf 102262634971194) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816755) (lf 6567833605142233874452) (lf 17114816755) (lf 17114816755))) (node (node (lf 26939175854089) (lf 1144046259834699888) (lf 26939175854089) (lf 26939175854089)) (node (lf 21475369008) (lf 954849990474891294) (lf 21475369008) (lf 21475369008)) (node (lf 1925315) (lf 139646433427532) (lf 1925315) (lf 1925315)) (node (lf 3473693) (lf 91270471270436) (lf 3473693) (lf 3473693))) (node (node (lf 3959676955) (lf 9297996761853464100880) (lf 3959676955) (lf 3959676955)) (node (lf 1053955576127045770) (lf 11543707692) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 15973736558) (lf 16040943819) (lf 16040943819)) (node (lf 3473749) (lf 130853293113386) (lf 3473749) (lf 3473749))) (node (node (lf 1400875) (lf 983068) (lf 1400875) (lf 1400875)) (node (lf 1080987069898670280) (lf 139651399532616) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192074417) (lf 10738565132) (lf 132507192074417) (lf 132507192074417)) (node (lf 107212047810576) (lf 130857722298476) (lf 107212047810576) (lf 107212047810576))))) (node (node (node (node (lf 1597573) (lf 10939269148) (lf 1597573) (lf 1597573)) (node (lf 59926672416781) (lf 1080966172666970140) (lf 59926672416781) (lf 59926672416781)) (node (lf 9003002018649834406084) (lf 139653010145376) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528306159701) (lf 936852085981970444) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13624270987) (lf 10939367488) (lf 13624270987) (lf 13624270987)) (node (lf 1564839) (lf 10603626526) (lf 1564839) (lf 1564839)) (node (lf 6241820749) (lf 116553870311488) (lf 6241820749) (lf 6241820749)) (node (lf 1139548160517701820) (lf 1098968479770247204) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 88520417976457) (lf 6346391609265000529936) (lf 88520417976457) (lf 88520417976457)) (node (lf 6912811079) (lf 17046683688) (lf 6912811079) (lf 6912811079)) (node (lf 15906676933) (lf 116011094343692) (lf 15906676933) (lf 15906676933)) (node (lf 3195179) (lf 8707718976887310499876) (lf 3195179) (lf 3195179))) (node (node (lf 105014032031887) (lf 1134986279257047056) (lf 105014032031887) (lf 105014032031887)) (node (lf 131405666967751) (lf 8265069181109560524844) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091565) (lf 7010501413119470108680) (lf 139104396091565) (lf 139104396091565)) (node (lf 3309929) (lf 130853695766576) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630618117) (lf 138551552344092) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577741) (lf 1080973869248479260) (lf 130304007577741) (lf 130304007577741)) (node (lf 1777875) (lf 123151745286196) (lf 1777875) (lf 1777875)) (node (lf 2023543) (lf 103364831592462) (lf 2023543) (lf 2023543))) (node (node (lf 95117487743109) (lf 1135017070347386952) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015911211163) (lf 1134993975837884446) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826975) (lf 1080987063388209216) (lf 1826975) (lf 1826975)) (node (lf 3252619) (lf 11812470832) (lf 3252619) (lf 3252619))) (node (node (lf 3422724115) (lf 1080943082922639376) (lf 3422724115) (lf 3422724115)) (node (lf 99135754527527676485877768) (lf 138546787123240) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 1004396186398179364) (lf 15503777959) (lf 15503777959)) (node (lf 3408193) (lf 96768163708966) (lf 3408193) (lf 3408193))) (node (node (lf 1400995) (lf 3489988636) (lf 1400995) (lf 1400995)) (node (lf 44535523155985) (lf 16107044916) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203907735759) (lf 97865662087176) (lf 140203907735759) (lf 140203907735759)) (node (lf 3506545) (lf 13960183888) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1006706695) (lf 1335348) (lf 1006706695) (lf 1006706695)) (node (lf 62125695672337) (lf 1080980466318344220) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101272277) (lf 1135030259721961524) (lf 15101272277) (lf 15101272277)) (node (lf 2056315) (lf 801728704534691860) (lf 2056315) (lf 2056315))) (node (node (lf 113810124972175) (lf 1135023662652096579) (lf 113810124972175) (lf 113810124972175)) (node (lf 69823350956063) (lf 1134993975837982750) (lf 69823350956063) (lf 69823350956063)) (node (lf 876647) (lf 8855446071655795523656) (lf 876647) (lf 876647)) (node (lf 3293455) (lf 1071986464424575084) (lf 3293455) (lf 3293455))) (node (node (lf 2080563207) (lf 9664659472) (lf 2080563207) (lf 2080563207)) (node (lf 8560262142083443769540) (lf 1144037459110920232) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 131957033582792) (lf 14966734898) (lf 131957033582792) (lf 131957033582792)) (node (lf 3375437) (lf 97867943788586) (lf 3375437) (lf 3375437))) (node (node (lf 15503515783) (lf 1008900880973791260) (lf 15503515783) (lf 15503515783)) (node (lf 62128917192721) (lf 14227767360) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 6493893502061884063756) (lf 62129722695761) (lf 62129722695761)) (node (lf 3506557) (lf 134153572876356) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9740205152083120300036) (lf 1597560) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 131953275011216) (lf 86865713889310) (lf 131953275011216) (lf 131953275011216)) (node (lf 2056413) (lf 954865383637680186) (lf 2056413) (lf 2056413)) (node (lf 16846250171) (lf 1098981673104474132) (lf 16846250171) (lf 16846250171))) (node (node (lf 44531361882121) (lf 1144052856904466556) (lf 44531361882121) (lf 44531361882121)) (node (lf 1663171) (lf 9298239963929923944478) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 8855446074954330406990) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 8707628904894762926116) (lf 3408159) (lf 3408159))) (node (node (lf 12550627475) (lf 927820693310537744) (lf 12550627475) (lf 12550627475)) (node (lf 44535388872717) (lf 7379535393577343860780) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 720652915320127496) (lf 1941613) (lf 1941613)) (node (lf 3391835) (lf 882808892869345328) (lf 3391835) (lf 3391835))) (node (node (lf 102815948431499) (lf 4295393308) (lf 102815948431499) (lf 102815948431499)) (node (lf 8855446076609906933904) (lf 983116) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057660081) (lf 7010501415318493364236) (lf 132507057660081) (lf 132507057660081)) (lf 89619861962768)))) (node (node (node (node (lf 1597575) (lf 10939367452) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 109955995140124) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002017000365523092) (lf 16912449656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306045013) (lf 12617613324) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1155085) (lf 123156241842240) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 10603823134) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 138546787221568) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544902529118) (lf 855775199403425830) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 114909770817677) (lf 711647910256951312) (lf 114909770817677) (lf 114909770817677)) (node (lf 13490512007) (lf 131948911951912) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 14161117196) (lf 15369543845) (lf 15369543845)) (node (lf 3178801) (lf 107763145932836) (lf 3178801) (lf 3178801))) (node (node (lf 999903581552459918) (lf 837756396002066460) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 113813078204559) (lf 9371900847131911159852) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135039063399415980) (lf 6494001586253917896712) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3244397) (lf 9002893911361545863218) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9463472261) (lf 13087522846) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884109) (lf 113254932774940) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728711) (lf 139646432968756) (lf 1728711) (lf 1728711)) (node (lf 8523800679) (lf 96766553096206) (lf 8523800679) (lf 8523800679))) (node (node (lf 94567664820362) (lf 123158389325900) (lf 94567664820362) (lf 94567664820362)) (node (lf 9224227824150620029098) (lf 7600896314765679738910) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585320401457348696) (lf 131949449314368) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178761) (lf 104466222415934) (lf 3178761) (lf 3178761))) (node (node (lf 945853788618653843) (lf 774698304234946576) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 110514274869385) (lf 1080973869248479272) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642281) (lf 14161313828) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522881) (lf 8560145025396877279270) (lf 3522881) (lf 3522881))) (node (node (lf 88253503491431971867082756) (lf 5100601372) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 62128917192783) (lf 12482773050) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788374758) (lf 1098981672299167752) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3424633) (lf 15973449838) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11208302727) (lf 1335360) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446929) (lf 1080987063388209180) (lf 62126769446929) (lf 62126769446929)) (node (lf 1843417) (lf 1144046255204073524) (lf 1843417) (lf 1843417)) (node (lf 8389615675) (lf 6125057704176870785044) (lf 8389615675) (lf 8389615675))) (node (node (lf 7600770206283894702214) (lf 123156242038880) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 140200551866527) (lf 900806794946347038) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990885) (lf 9372081006510169096264) (lf 1990885) (lf 1990885)) (node (lf 3440913) (lf 6494001601647080685604) (lf 3440913) (lf 3440913))) (node (node (lf 1777813) (lf 900799095143563280) (lf 1777813) (lf 1777813)) (node (lf 8560262142083443769480) (lf 102266124582956) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742795) (lf 1827004) (lf 7315742795) (lf 7315742795)) (node (lf 3359055) (lf 12617859114) (lf 3359055) (lf 3359055))) (node (node (lf 57727112241189) (lf 12482723868) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858284177) (lf 16912449600) (lf 114912858284177) (lf 114912858284177)) (node (lf 13577312605488510992464) (lf 81373255860236) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3408255) (lf 8781713142954398154832) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13490069641) (lf 17047249022) (lf 13490069641) (lf 13490069641)) (node (lf 12550824083) (lf 1080950779504033822) (lf 12550824083) (lf 12550824083)) (node (lf 1826971) (lf 1080966173204283450) (lf 1826971) (lf 1826971)) (node (lf 1711436586065690716) (lf 107762072190996) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10035389090457605750792) (lf 9663905808) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 97926681115941660810297348) (lf 11543085096) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 9298239993616737894484) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 846773497975144484) (lf 3178789) (lf 3178789))) (node (node (lf 10478164980977407000588) (lf 1134986279256588304) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 100344237589254090412032012) (lf 900814488574951468) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722466349) (lf 846754804398145544) (lf 62129722466349) (lf 62129722466349)) (node (lf 3408225) (lf 104465416306736) (lf 3408225) (lf 3408225))) (node (node (lf 1053936882281627786) (lf 116553870114844) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1728707) (lf 123159127523406) (lf 1728707) (lf 1728707)) (node (lf 8892402629997261095088) (lf 6494019602851450667020) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 107212048367632))))) (node (node (node (node (node (lf 90117) (lf 89620801110044) (lf 90117) (lf 90117)) (node (lf 26941055131661) (lf 139646432870428) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400632900) (lf 131955623329876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 846773496364531724) (lf 16577896691) (lf 16577896691))) (node (node (lf 2885804043) (lf 123158389325876) (lf 2885804043) (lf 2885804043)) (node (lf 64324987412501) (lf 6862963501421172195358) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056347) (lf 927851479636181056) (lf 2056347) (lf 2056347)) (node (lf 139104664527069) (lf 134150351650836) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 114908697059469) (lf 79169937702928) (lf 114908697059469) (lf 114908697059469)) (node (lf 1026937276696404162) (lf 622632) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852564517) (lf 9372081028500401651824) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 8560090981101837107236) (lf 3326245) (lf 3326245))) (node (node (lf 1302559) (lf 927820693310636048) (lf 1302559) (lf 1302559)) (node (lf 61028331806735) (lf 900814491527741484) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016382146554406048989228) (lf 792721504474628104) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3539297) (lf 8781587024572645507120) (lf 3539297) (lf 3539297)))) (node (node (node (lf 7158066364012550996100) (lf 123158389325852) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059277) (lf 131948912050204) (lf 103915460059277) (lf 103915460059277)) (node (lf 680007) (lf 927843783054671924) (lf 680007) (lf 680007)) (node (lf 139104664461525) (lf 114358605185036) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 42334217805837) (lf 139651063988288) (lf 42334217805837) (lf 42334217805837)) (node (lf 105016045559979) (lf 138549069316126) (lf 105016045559979) (lf 105016045559979)) (node (lf 794719) (lf 1135020364117164096) (lf 794719) (lf 794719)) (node (lf 140204578824383) (lf 1044928582776586282) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 114910844690577) (lf 8855148803294062952464) (lf 114910844690577) (lf 114910844690577)) (node (lf 1646665) (lf 1144016568389681192) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 14966489108) (lf 16040927463) (lf 16040927463)) (node (lf 3227955) (lf 127554355527716) (lf 3227955) (lf 3227955))) (node (node (lf 123156108132496) (lf 954849988058529820) (lf 123156108132496) (lf 123156108132496)) (node (lf 8781650092566125297806) (lf 12482723892) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438291535) (lf 8781397851398063046664) (lf 69826438291535) (lf 69826438291535)) (node (lf 3285391) (lf 134152364916786) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 1144021518340046878) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 139646433067036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1777753) (lf 8053686324) (lf 1777753) (lf 1777753)) (node (lf 2023655) (lf 114358739402766) (lf 2023655) (lf 2023655))) (node (node (lf 43432789794827) (lf 1008919579315667022) (lf 43432789794827) (lf 43432789794827)) (node (lf 139100906021037) (lf 900806791725056030) (lf 139100906021037) (lf 139100906021037)) (node (lf 1013431976714764496) (lf 927851479636213832) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178765) (lf 12751994942) (lf 3178765) (lf 3178765))) (node (node (lf 46731190509573) (lf 9371720687753653223440) (lf 46731190509573) (lf 46731190509573)) (node (lf 128107132035269) (lf 139646433067048) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751456828358694338600) (lf 14161362986) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293509) (lf 127554489745446) (lf 3293509) (lf 3293509))) (node (node (lf 125355869642914) (lf 138546786926620) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535388905489) (lf 131953878499386) (lf 44535388905489) (lf 44535388905489)) (node (lf 1974385) (lf 8560226073697495678984) (lf 1974385) (lf 1974385)) (node (lf 3187075) (lf 130854635290686) (lf 3187075) (lf 3187075)))) (node (node (node (lf 891803995215036551) (lf 14228676692) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 91882494649641645356941328) (lf 1135039055815114780) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1007691) (lf 927843783054721082) (lf 1007691) (lf 1007691)) (node (lf 16980599027) (lf 91269397528596) (lf 16980599027) (lf 16980599027))) (node (node (lf 9346855575561) (lf 1144037461594194016) (lf 9346855575561) (lf 9346855575561)) (node (lf 21475369022) (lf 8265069173412979130398) (lf 21475369022) (lf 21475369022)) (node (lf 1892547) (lf 1135030259721961548) (lf 1892547) (lf 1892547)) (node (lf 3375389) (lf 8560036937906308562980) (lf 3375389) (lf 3375389))) (node (node (lf 1269787) (lf 1143993478645448720) (lf 1269787) (lf 1269787)) (node (lf 15772278987) (lf 116559775957036) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 15571083368) (lf 15906726091) (lf 15906726091)) (node (lf 3375445) (lf 114360618450986) (lf 3375445) (lf 3375445))) (node (node (lf 57727649128485) (lf 14227767324) (lf 57727649128485) (lf 57727649128485)) (node (lf 123709085524113) (lf 123158724870216) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192107217) (lf 882793497290637324) (lf 132507192107217) (lf 132507192107217)) (node (lf 107212047613968) (lf 129757942218856) (lf 107212047613968) (lf 107212047613968))))) (node (node (node (node (lf 1138821) (lf 1335324) (lf 1138821) (lf 1138821)) (node (lf 59926403964941) (lf 927843783054671900) (lf 59926403964941) (lf 59926403964941)) (node (lf 134704738771141) (lf 131956428636256) (lf 134704738771141) (lf 134704738771141)) (node (lf 9224480056519836713138) (lf 9002812825677532119052) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624254603) (lf 1008908582051905594) (lf 13624254603) (lf 13624254603)) (node (lf 1564851) (lf 7600833264370896437278) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 109959216431168) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054703836) (lf 103365100175396) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 97317584773263) (lf 79172890492944) (lf 97317584773263) (lf 97317584773263)) (node (lf 1026937276495052932) (lf 16107044904) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241477) (lf 87970326142988) (lf 15638241477) (lf 15638241477)) (node (lf 3309863) (lf 1062952877159186468) (lf 3309863) (lf 3309863))) (node (node (lf 10551960982613777367054) (lf 8855364976076177129488) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 100949364644900102929432590) (lf 1080958476085723180) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127639725) (lf 6125057697579801018376) (lf 139104127639725) (lf 139104127639725)) (node (lf 3178857) (lf 127555160834096) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4630585349) (lf 131954482479132) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577765) (lf 109956263641116) (lf 130304007577765) (lf 130304007577765)) (node (lf 974919) (lf 5100798004) (lf 974919) (lf 974919)) (node (lf 134706416615636) (lf 130851279847436) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 81000834017453136196747268) (lf 1008916280780783688) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103916399583387) (lf 954849988058710046) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843423) (lf 116556286296128) (lf 1843423) (lf 1843423)) (node (lf 1148555359906676926) (lf 1044931881311469616) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 7674638256168252850316) (lf 9664004112) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 57729796874249) (lf 123151745286184) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 127557510103144) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 134151425392676) (lf 3391803) (lf 3391803))) (node (node (lf 417827) (lf 1134993975837704220) (lf 417827) (lf 417827)) (node (lf 44535523156041) (lf 13825065012) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192090831) (lf 8560081958509419560968) (lf 132507192090831) (lf 132507192090831)) (node (lf 3441009) (lf 13154877508) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13221798021) (lf 131948911853603) (lf 13221798021) (lf 13221798021)) (node (lf 26941055115281) (lf 1135020364117164060) (lf 26941055115281) (lf 26941055115281)) (node (lf 6510288969) (lf 1080980466318344244) (lf 6510288969) (lf 6510288969)) (node (lf 1693419988264583256) (lf 134149948997646) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 113809185431691) (lf 1080980471888609364) (lf 113809185431691) (lf 113809185431691)) (node (lf 1564735) (lf 1008893184392560670) (lf 1564735) (lf 1564735)) (node (lf 1013431976446263456) (lf 8265069196502723313736) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326221) (lf 1062977066146562152) (lf 3326221) (lf 3326221))) (node (node (lf 14295408773) (lf 116557896908816) (lf 14295408773) (lf 14295408773)) (node (lf 128107668971721) (lf 1080987063388209192) (lf 128107668971721) (lf 128107668971721)) (node (lf 131957033582820) (lf 14161412144) (lf 131957033582820) (lf 131957033582820)) (node (lf 3424585) (lf 8707655929791062081578) (lf 3424585) (lf 3424585))) (node (node (lf 1324114368224616482) (lf 900814488306286620) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 62128917192777) (lf 13422362688) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 129751499767816) (lf 62129856913489) (lf 62129856913489)) (node (lf 3416479) (lf 127556503011396) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605864921497911300) (lf 983075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131953275011216) (lf 1144052852273938460) (lf 131953275011216) (lf 131953275011216)) (node (lf 1827037) (lf 900822188109135930) (lf 1827037) (lf 1827037)) (node (lf 17114816747) (lf 9002803822876323872788) (lf 17114816747) (lf 17114816747))) (node (node (lf 44531361898505) (lf 138551552344184) (lf 44531361898505) (lf 44531361898505)) (node (lf 565315) (lf 9298113863140357341214) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1144052852273938508) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 6494019616045590200356) (lf 3490077) (lf 3490077))) (node (node (lf 10671579283) (lf 9371783738148436525072) (lf 10671579283) (lf 10671579283)) (node (lf 42336231399437) (lf 138550008840236) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 16375513171) (lf 16040943787) (lf 16040943787)) (node (lf 3490133) (lf 134151828045866) (lf 3490133) (lf 3490133))) (node (node (lf 10994736881380184383522) (lf 16912449564) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1008921229322158224) (lf 13825065036) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 132507191877809) (lf 6272631652368769122316) (lf 132507191877809) (lf 132507191877809)) (node (lf 89619861864464) (lf 134156257230956) (lf 89619861864464) (lf 89619861864464))))) (node (node (node (node (lf 1138823) (lf 13086752796) (lf 1138823) (lf 1138823)) (node (lf 59926403915789) (lf 102262634922012) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117540287063797563540) (lf 16107110512) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528306159669) (lf 1044938477039058956) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11476885643) (lf 13086851136) (lf 11476885643) (lf 11476885643)) (node (lf 2023615) (lf 102265185058846) (lf 2023615) (lf 2023615)) (node (lf 8389369941) (lf 123151745384512) (lf 8389369941) (lf 8389369941)) (node (lf 9335178535360133824700) (lf 11007164452) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 97316510998665) (lf 86871082516496) (lf 97316510998665) (lf 97316510998665)) (node (lf 4899528711) (lf 4295393320) (lf 4899528711) (lf 4899528711)) (node (lf 15906676901) (lf 1062926485121818636) (lf 15906676901) (lf 15906676901)) (node (lf 3244331) (lf 104464611000356) (lf 3244331) (lf 3244331))) (node (node (lf 999887088878043278) (lf 86864103194652) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 114912858267791) (lf 927836089292013612) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127590573) (lf 8560027915313891016712) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342697) (lf 134152230699056) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483200005) (lf 139648916504604) (lf 2483200005) (lf 2483200005)) (node (lf 103915460010125) (lf 109959216431132) (lf 103915460010125) (lf 103915460010125)) (node (lf 1827033) (lf 131948912050228) (lf 1827033) (lf 1827033)) (node (lf 8523817079) (lf 10738581518) (lf 8523817079) (lf 8523817079))) (node (node (lf 774698310208405636) (lf 1144024269602144328) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 138001528610987) (lf 837756396404949022) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843297) (lf 123153356161088) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 103366039699506) (lf 3293443) (lf 3293443))) (node (node (lf 10403094675) (lf 1134986279256391696) (lf 10403094675) (lf 10403094675)) (node (lf 99135754527527676485861384) (lf 139646432968744) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076870068535266164902) (lf 116011094540324) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440961) (lf 8560090982201348735014) (lf 3440961) (lf 3440961))) (node (node (lf 1466531) (lf 102258474024988) (lf 1466531) (lf 1466531)) (node (lf 53331750412361) (lf 983092) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485263) (lf 882808890184990728) (lf 140203773485263) (lf 140203773485263)) (node (lf 3252619) (lf 1062977068025610344) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617319431) (lf 1597492) (lf 2617319431) (lf 2617319431)) (node (lf 35737416572945) (lf 116556286296092) (lf 35737416572945) (lf 35737416572945)) (node (lf 14564368585) (lf 1144037459110920244) (lf 14564368585) (lf 14564368585)) (node (lf 8523849851) (lf 103364831641620) (lf 8523849851) (lf 8523849851))) (node (node (lf 113810124955787) (lf 1135023667417153620) (lf 113810124955787) (lf 113810124955787)) (node (lf 69823216705567) (lf 1144001175226941470) (lf 69823216705567) (lf 69823216705567)) (node (lf 106994141370981130044981282) (lf 1080973869785677896) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326223) (lf 15839002732) (lf 3326223) (lf 3326223))) (node (node (lf 10805747849) (lf 138548129792016) (lf 10805747849) (lf 10805747849)) (node (lf 7969930299079227113608) (lf 1144046255204073512) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131957033566408) (lf 122608298721342) (lf 131957033566408) (lf 131957033566408)) (node (lf 3391821) (lf 936852087995236394) (lf 3391821) (lf 3391821))) (node (node (lf 126455045701766) (lf 94566053412892) (lf 126455045701766) (lf 126455045701766)) (node (lf 101553901283135817486237712) (lf 15033172032) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129722695729) (lf 846754804666581004) (lf 62129722695729) (lf 62129722695729)) (node (lf 3539325) (lf 8707908152260916215888) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9731907719) (lf 16912769148) (lf 9731907719) (lf 9731907719)) (node (lf 1466419) (lf 900806791724859422) (lf 1466419) (lf 1466419)) (node (lf 1810587) (lf 9298113878533520130106) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 12617678868) (lf 2072701) (lf 2072701))) (node (node (lf 44533509398541) (lf 711647907975233552) (lf 44533509398541) (lf 44533509398541)) (node (lf 1613893) (lf 9372026940224896368670) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 1144027563506466894) (lf 7315726437) (lf 7315726437)) (node (lf 3473695) (lf 9002776810074652622884) (lf 3473695) (lf 3473695))) (node (node (lf 12550627467) (lf 1008885487811166224) (lf 12550627467) (lf 12550627467)) (node (lf 59928820162573) (lf 8264979109117012951084) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722712141) (lf 846753704886501384) (lf 62129722712141) (lf 62129722712141)) (node (lf 3490139) (lf 1044938479454978096) (lf 3490139) (lf 3490139))) (node (node (lf 129205167038635) (lf 109955995041820) (lf 129205167038635) (lf 129205167038635)) (node (lf 1080987069898621072) (lf 16912449612) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132506789224625) (lf 8707601870102859120652) (lf 132506789224625) (lf 132506789224625)) (lf 107212048007184)))) (node (node (node (node (lf 1204363) (lf 13086851100) (lf 1204363) (lf 1204363)) (node (lf 130304007577771) (lf 5100797980) (lf 130304007577771) (lf 130304007577771)) (node (lf 729171) (lf 17046683768) (lf 729171) (lf 729171)) (node (lf 66528306044981) (lf 8707718963693170966540) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 42333143932939) (lf 123158389325888) (lf 42333143932939) (lf 42333143932939)) (node (lf 34638576115755) (lf 116558836432926) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369885) (lf 139646433067072) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544902398014) (lf 11141382182) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 114910844559501) (lf 7379409277394614468624) (lf 114910844559501) (lf 114910844559501)) (node (lf 15503843527) (lf 8053489704) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 14966423564) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 8560226089090658467876) (lf 3211569) (lf 3211569))) (node (node (lf 10805829777) (lf 86865713807388) (lf 10805829777) (lf 10805829777)) (node (lf 131405532717199) (lf 1008900882584829996) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135037413930598572) (lf 6567788562548890320904) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3309933) (lf 107764085456946) (lf 3309933) (lf 3309933)))) (node (node (node (lf 10000343173) (lf 900827138461597726) (lf 10000343173) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 123151745384476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 2023635) (lf 109956263641140) (lf 2023635) (lf 2023635)) (node (lf 17114783987) (lf 12617629710) (lf 17114783987) (lf 17114783987))) (node (node (lf 94567463469188) (lf 131954482479180) (lf 94567463469188) (lf 94567463469188)) (node (lf 9224227824150620029082) (lf 7822257243650597011486) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585320401457348688) (lf 1135039055815114816) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211529) (lf 107764757299268) (lf 3211529) (lf 3211529))) (node (node (lf 1220629) (lf 6862963493724590800912) (lf 1220629) (lf 1220629)) (node (lf 128107132035271) (lf 1144024264971190312) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129453998121) (lf 14966620196) (lf 62129453998121) (lf 62129453998121)) (node (lf 3547567) (lf 107763280150566) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 116553870016540) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 53331750412305) (lf 109963645616186) (lf 53331750412305) (lf 53331750412305)) (node (lf 1080995317913796814) (lf 12617580552) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3449251) (lf 16376103028) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355786375) (lf 1597504) (lf 13355786375) (lf 13355786375)) (node (lf 11215908654132547092496) (lf 123153356161052) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1777865) (lf 139646433427508) (lf 1777865) (lf 1777865)) (node (lf 8523833459) (lf 6493992585651732906004) (lf 8523833459) (lf 8523833459))) (node (node (lf 927820697673220230) (lf 123158389522528) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 17114325151) (lf 1080950779504328734) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 1008919572671742028) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 6567788577942053109796) (lf 3457297) (lf 3457297))) (node (node (lf 1319049) (lf 79169937899536) (lf 1319049) (lf 1319049)) (node (lf 8560262142083443753096) (lf 11543248940) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742763) (lf 14966833214) (lf 7315742763) (lf 7315742763)) (node (lf 3440975) (lf 8707718980185845383210) (lf 3440975) (lf 3440975))) (node (node (lf 26940786663433) (lf 524316) (lf 26940786663433) (lf 26940786663433)) (node (lf 132506252353743) (lf 17046683712) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510795824) (lf 747685508469276684) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3441023) (lf 129756331606096) (lf 3441023) (lf 3441023)))) (node (node (node (lf 900799099506311300) (lf 4295393315) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16308986035) (lf 86869471985694) (lf 16308986035) (lf 16308986035)) (node (lf 2056403) (lf 9372026955618059157562) (lf 2056403) (lf 2056403)) (node (lf 1711436585663037532) (lf 114359142055956) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10035389090457605734408) (lf 79168327090192) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 97926681115943859833552900) (lf 94566053412904) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 9372081013107238862932) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 8560081973902582349860) (lf 3195173) (lf 3195173))) (node (node (lf 1279072873654468628) (lf 1143993478645547024) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 100344827885064449117683724) (lf 7600959372857044434988) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792429645) (lf 78074452492296) (lf 68726792429645) (lf 68726792429645)) (node (lf 3440993) (lf 8560172052492199690288) (lf 3440993) (lf 3440993))) (node (node (lf 8633913990596238000266) (lf 123151745187868) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1990867) (lf 131955220676686) (lf 1990867) (lf 1990867)) (node (lf 1085498367919390896) (lf 846770197829599244) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1135014318145765392))))) (node (node (node (node (node (lf 90119) (lf 107212987154460) (lf 90119) (lf 90119)) (node (lf 59926672416811) (lf 102258876825628) (lf 59926672416811) (lf 59926672416811)) (node (lf 102762089264516544363790356) (lf 14228062292) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846332147) (lf 8560081960708442816524) (lf 16846332147) (lf 16846332147))) (node (node (lf 9597722763) (lf 131954482479156) (lf 9597722763) (lf 9597722763)) (node (lf 64324987297813) (lf 774706001621647390) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956932425629850) (lf 954873077803057216) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104664527037) (lf 765702107344224292) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88520417992841) (lf 927820693310242832) (lf 88520417992841) (lf 88520417992841)) (node (lf 954873085387358340) (lf 13825065000) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6778560549) (lf 116011094310920) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 97867541135396) (lf 3162407) (lf 3162407))) (node (node (lf 10551960965571011592206) (lf 1080943082922934288) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 100949364644900102929465414) (lf 9371846803936382615596) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016824868412175078228012) (lf 103364831543304) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3162467) (lf 114361021104176) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1089541) (lf 131948911812636) (lf 1089541) (lf 1089541)) (node (lf 130303739125901) (lf 8053587996) (lf 130303739125901) (lf 130303739125901)) (node (lf 974931) (lf 1080966172666970164) (lf 974931) (lf 974931)) (node (lf 1135041812513980628) (lf 8707908114877520871436) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 80999653353768227677749252) (lf 109956263641123) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105016045559963) (lf 139648580960286) (lf 105016045559963) (lf 105016045559963)) (node (lf 778319) (lf 1144027563506122816) (lf 778319) (lf 778319)) (node (lf 140204310388927) (lf 1098971778305130538) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6493974569610265067656) (lf 711647914015047696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 57729796874309) (lf 109955995140136) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 116009483894820) (lf 16577798375) (lf 16577798375)) (node (lf 3309875) (lf 9003074047650059616292) (lf 3309875) (lf 3309875))) (node (node (lf 303139) (lf 1008893184392282140) (lf 303139) (lf 303139)) (node (lf 8781650092566125265038) (lf 524340) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110621361578709332567834702) (lf 91268592222216) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3342703) (lf 12752224318) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221601413) (lf 10939269160) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 954876376337989660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510288981) (lf 139646433067060) (lf 6510288981) (lf 6510288981)) (node (lf 66528306077785) (lf 127552879132686) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9961376916589078724614) (lf 1008922871206674467) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12685099180) (lf 86866519392286) (lf 12685099180) (lf 12685099180)) (node (lf 8302034753247350751392) (lf 1008916274136842312) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195149) (lf 13154648132) (lf 3195149) (lf 3195149))) (node (node (lf 46732801187861) (lf 9664102416) (lf 46732801187861) (lf 46732801187861)) (node (lf 114912455598217) (lf 1080977167783411752) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 14966669354) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342661) (lf 129753513033766) (lf 3342661) (lf 3342661))) (node (node (lf 1026915284114751620) (lf 139646432772124) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 62128917192781) (lf 12483231802) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 114358336749576) (lf 62129856946281) (lf 62129856946281)) (node (lf 3219847) (lf 8560226106682844512324) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 15033720928) (lf 1122313) (lf 1122313)) (node (lf 132503030833297) (lf 1144046255204073500) (lf 132503030833297) (lf 132503030833297)) (node (lf 614427) (lf 1008908577555349562) (lf 614427) (lf 614427)) (node (lf 16980599019) (lf 9002776801278559600660) (lf 16980599019) (lf 16980599019))) (node (node (lf 26939175854093) (lf 1144037463741677664) (lf 26939175854093) (lf 26939175854093)) (node (lf 175926223028272) (lf 8855364983772758523934) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892515) (lf 1144037459110920268) (lf 1892515) (lf 1892515)) (node (lf 3391773) (lf 8781397866791225835556) (lf 3391773) (lf 3391773))) (node (node (lf 2080612379) (lf 837748699823554576) (lf 2080612379) (lf 2080612379)) (node (lf 13893197963) (lf 123156845821996) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 15839420524) (lf 15906726059) (lf 15906726059)) (node (lf 3391829) (lf 127554758180906) (lf 3391829) (lf 3391829))) (node (node (lf 57727112224777) (lf 15033171996) (lf 57727112224777) (lf 57727112224777)) (node (lf 132505178546321) (lf 131954818023496) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107185) (lf 936836692819181580) (lf 132507192107185) (lf 132507192107185)) (node (lf 734173610343907344) (lf 130857453863016) (lf 734173610343907344) (lf 734173610343907344))))) (node (node (node (node (lf 1204357) (lf 1597468) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 954865381221548060) (lf 26941055082509) (lf 26941055082509)) (node (lf 134705007206597) (lf 15033368672) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 97865930522636) (lf 2007157) (lf 2007157))) (node (node (lf 10403045515) (lf 102265521111098) (lf 10403045515) (lf 10403045515)) (node (lf 1466535) (lf 774706005379743774) (lf 1466535) (lf 1466535)) (node (lf 8389402717) (lf 1144024264971190336) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054703804) (lf 855774099891798052) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 114909770817679) (lf 1134986279256293392) (lf 114909770817679) (lf 114909770817679)) (node (lf 1630279) (lf 983080) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 1004392886252634124) (lf 15638241445) (lf 15638241445)) (node (lf 3326247) (lf 12617809956) (lf 3326247) (lf 3326247))) (node (node (lf 88521357615247) (lf 954842293893496848) (lf 88521357615247) (lf 88521357615247)) (node (lf 100949364644899552838074382) (lf 94566053675052) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091621) (lf 6493992579054663139336) (lf 139104396091621) (lf 139104396091621)) (node (lf 3211625) (lf 8781713125362212110384) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1409392645) (lf 10939727900) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511117) (lf 927851479636181020) (lf 103915728511117) (lf 103915728511117)) (node (lf 581655) (lf 113254932676660) (lf 581655) (lf 581655)) (node (lf 1135041812513980628) (lf 134149814779916) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 81000834017453136398098436) (lf 1080973874818842696) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 138001394393259) (lf 1080950779504132126) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 1135023662652096576) (lf 1827023) (lf 1827023)) (node (lf 1148553160883421374) (lf 1062946279820984368) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 7674638256168252850312) (lf 79169132494864) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 99135754527527676485877828) (lf 131948912050216) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 1728672) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 93469628776486) (lf 3350935) (lf 3350935))) (node (node (lf 1351843) (lf 1144001175226662940) (lf 1351843) (lf 1351843)) (node (lf 53331750412365) (lf 14227767348) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735783) (lf 96766150443016) (lf 140203907735783) (lf 140203907735783)) (node (lf 3457393) (lf 1044949475376562256) (lf 3457393) (lf 3457393)))) (node (node (node (lf 7231862348606289805445) (lf 131948912074792) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 35737416605713) (lf 1144027563506122780) (lf 35737416605713) (lf 35737416605713)) (node (lf 8120967257) (lf 1135023662652096564) (lf 8120967257) (lf 8120967257)) (node (lf 1693419988264484952) (lf 738678309751390228) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 87420906365063) (lf 116561319755860) (lf 87420906365063) (lf 87420906365063)) (node (lf 35738356244511) (lf 1080950779504230430) (lf 35738356244511) (lf 35738356244511)) (node (lf 843877) (lf 8855365006862502707272) (lf 843877) (lf 843877)) (node (lf 3162383) (lf 1071984265401319528) (lf 3162383) (lf 3162383))) (node (node (lf 116558232961156) (lf 123154966773776) (lf 116558232961156) (lf 116558232961156)) (node (lf 119311039013001) (lf 123153356161064) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080992019110461640) (lf 14966718512) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457353) (lf 96768432144426) (lf 3457353) (lf 3457353))) (node (node (lf 10847144904496058220550) (lf 94563100622876) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 53331750363153) (lf 622656) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856913457) (lf 134149546344456) (lf 62129856913457) (lf 62129856913457)) (node (lf 3441021) (lf 129755526299716) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9740205152082650513412) (lf 1335416) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131953275011216) (lf 10603528222) (lf 131953275011216) (lf 131953275011216)) (node (lf 1810643) (lf 1008908577555447866) (lf 1810643) (lf 1810643)) (node (lf 17114816699) (lf 96766955749396) (lf 17114816699) (lf 17114816699))) (node (node (lf 44533509398543) (lf 139648916504696) (lf 44533509398543) (lf 44533509398543)) (node (lf 1614019) (lf 9371900839435329765406) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 8265096221399022469198) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 846770199440212004) (lf 3522845) (lf 3522845))) (node (node (lf 10671579275) (lf 900799095143661584) (lf 10671579275) (lf 10671579275)) (node (lf 59928551710733) (lf 139649520484396) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250155) (lf 16376291444) (lf 16846250155) (lf 16846250155)) (node (lf 3539285) (lf 9002812845468741419056) (lf 3539285) (lf 3539285))) (node (node (lf 10994736873683535806474) (lf 17046683676) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1080978823360086160) (lf 14227767372) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507057856721) (lf 6493992581253686394892) (lf 132507057856721) (lf 132507057856721)) (lf 107212047908880)))) (node (node (node (node (lf 1204359) (lf 109962102112284) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 1135009369000722460) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406036) (lf 138554572243056) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727597867093) (lf 1062952875548573708) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624500363) (lf 113260637044800) (lf 13624500363) (lf 13624500363)) (node (lf 2023591) (lf 10603724830) (lf 2023591) (lf 2023591)) (node (lf 6241820701) (lf 131948912148544) (lf 6241820701) (lf 6241820701)) (node (lf 1139544861982818492) (lf 765703206855852070) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 114908697043081) (lf 711647909451644944) (lf 114908697043081) (lf 114908697043081)) (node (lf 13893181639) (lf 109955995041832) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 1062972117002059788) (lf 16443547845) (lf 16443547845)) (node (lf 3309867) (lf 8560172045895129923620) (lf 3309867) (lf 3309867))) (node (node (lf 999903581619609754) (lf 10603446300) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 131405666967695) (lf 9371873825534146887724) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135039063399416036) (lf 8781388844198808289288) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3178861) (lf 12617924658) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4630683653) (lf 139651063988252) (lf 4630683653) (lf 4630683653)) (node (lf 130304812884133) (lf 1135017065582231580) (lf 130304812884133) (lf 130304812884133)) (node (lf 1777863) (lf 8053588020) (lf 1777863) (lf 1777863)) (node (lf 8121147495) (lf 90169483231246) (lf 8121147495) (lf 8121147495))) (node (node (lf 79174300680324) (lf 113262784528460) (lf 79174300680324) (lf 79174300680324)) (node (lf 102816351084699) (lf 7379535385880762466334) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944728738600517712) (lf 1135030259721961536) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3318163) (lf 1098976176351641650) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 1143993478645350416) (lf 12013707411) (lf 12013707411)) (node (lf 114912455614661) (lf 109956263641128) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 122608164306980) (lf 1908841) (lf 1908841)) (node (lf 3473729) (lf 1044938478783889446) (lf 3473729) (lf 3473729))) (node (node (lf 1351717) (lf 4295295004) (lf 1351717) (lf 1351717)) (node (lf 62127843434569) (lf 16912449588) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773452495) (lf 936852085713534984) (lf 140203773452495) (lf 140203773452495)) (node (lf 3375481) (lf 15570796648) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2617368583) (lf 12483584058) (lf 2617368583) (lf 2617368583)) (node (lf 62126769446953) (lf 1135023662652096540) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777877) (lf 131949449314356) (lf 1777877) (lf 1777877)) (node (lf 8389615731) (lf 1098966279941685268) (lf 8389615731) (lf 8389615731))) (node (node (lf 113810124955783) (lf 1144030866671910996) (lf 113810124955783) (lf 113810124955783)) (node (lf 12819325087) (lf 7822320294045380313118) (lf 12819325087) (lf 12819325087)) (node (lf 1892581) (lf 9372026963314640552008) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 15973220462) (lf 3375377) (lf 3375377))) (node (node (lf 1319061) (lf 139647641436176) (lf 1319061) (lf 1319061)) (node (lf 8560226109437932765320) (lf 138546787581992) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 1540179) (lf 1925227) (lf 1925227)) (node (lf 3457357) (lf 1044938479052324906) (lf 3457357) (lf 3457357))) (node (node (lf 26940786663461) (lf 1144008871808172060) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085573321) (lf 16107044928) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722499121) (lf 78074720927756) (lf 62129722499121) (lf 62129722499121)) (node (lf 3359103) (lf 8781695128555888640080) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9731907717) (lf 16913031292) (lf 9731907717) (lf 9731907717)) (node (lf 11289920812058490978322) (lf 86866519195678) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1827019) (lf 9298167921729048674362) (lf 1827019) (lf 1827019)) (node (lf 1711436586065756268) (lf 104463537258516) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 44533509398537) (lf 79167521783824) (lf 44533509398537) (lf 44533509398537)) (node (lf 46734412161093) (lf 1134993975838441502) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 9298167936022699835476) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 93469494558756) (lf 3490079) (lf 3490079))) (node (node (lf 837756402512576650) (lf 1080943082922835984) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 59928551661581) (lf 837764096744439852) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 76974940848136) (lf 68727060930637) (lf 68727060930637)) (node (lf 3318163) (lf 1062952877964492848) (lf 3318163) (lf 3318163))) (node (node (lf 837764100167843978) (lf 5100699676) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 696403) (lf 17046683724) (lf 696403) (lf 696403)) (node (lf 1085498367919587536) (lf 9002749775282748817420) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 1008913528579162128)))) (node (node (node (node (lf 1335435) (lf 116559171977244) (lf 1335435) (lf 1335435)) (node (lf 103915460059301) (lf 113254932676636) (lf 103915460059301) (lf 103915460059301)) (node (lf 729159) (lf 139654889193596) (lf 729159) (lf 729159)) (node (lf 66528305913909) (lf 104463000387596) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 24740957921293) (lf 131954482479168) (lf 24740957921293) (lf 24740957921293)) (node (lf 11585104751532957909018) (lf 123155906297886) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305045) (lf 954876376337989696) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544365527102) (lf 801734202898137130) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 97317584773257) (lf 711647911062257680) (lf 97317584773257) (lf 97317584773257)) (node (lf 13893165191) (lf 102258876825640) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 14966439950) (lf 7449944167) (lf 7449944167)) (node (lf 3244337) (lf 114360215797796) (lf 3244337) (lf 3244337))) (node (node (lf 15100813471) (lf 900806791724777500) (lf 15100813471) (lf 15100813471)) (node (lf 131405532684431) (lf 9371954890327439704108) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135039063399366828) (lf 846767998537875464) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3342701) (lf 127555295051826) (lf 3342701) (lf 3342701)))) (node (node (node (lf 11074084997) (lf 1080953531370700830) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 131948912148508) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1827015) (lf 109959216431156) (lf 1827015) (lf 1827015)) (node (lf 2023667) (lf 104463134605326) (lf 2023667) (lf 2023667))) (node (node (lf 94567664820356) (lf 13087211596) (lf 94567664820356) (lf 94567664820356)) (node (lf 9224227824150619963546) (lf 8264979101420431556638) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401457315920) (lf 1144046255204073536) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227913) (lf 127555966599272) (lf 3227913) (lf 3227913))) (node (node (lf 29139004465171) (lf 7379472327789397770256) (lf 29139004465171) (lf 29139004465171)) (node (lf 114912455614601) (lf 123151745384488) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 14966636582) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178821) (lf 8560226090190170095654) (lf 3178821) (lf 3178821))) (node (node (lf 88255274414891845003001860) (lf 123151745089564) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 62127843434513) (lf 12482871354) (lf 62127843434513) (lf 62127843434513)) (node (lf 1144046262788374734) (lf 8560145008904202862600) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3473785) (lf 114361960628286) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11208351879) (lf 13423370312) (lf 11208351879) (lf 11208351879)) (node (lf 11216124835161333661736) (lf 1135030259721961500) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 761931) (lf 1144052852273938484) (lf 761931) (lf 761931)) (node (lf 8523833451) (lf 8560027921910960783380) (lf 8523833451) (lf 8523833451))) (node (node (lf 927828394321764490) (lf 1135030259721961507) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 139650796044446) (lf 86869472280606) (lf 139650796044446) (lf 139650796044446)) (node (lf 1876131) (lf 1080977167783411788) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 846768000416923684) (lf 3522833) (lf 3522833))) (node (node (lf 1777825) (lf 927820693310439440) (lf 1777825) (lf 1777825)) (node (lf 1663051) (lf 109962706092076) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 14966882372) (lf 7449960491) (lf 7449960491)) (node (lf 3457359) (lf 104465013653546) (lf 3457359) (lf 3457359))) (node (node (lf 57727649128487) (lf 13422362652) (lf 57727649128487) (lf 57727649128487)) (node (lf 123709085573265) (lf 13422395464) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488242360368) (lf 765699906978791436) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3473791) (lf 130855843250256) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1138699) (lf 4496818228) (lf 1138699) (lf 1138699)) (node (lf 1089973376418857106) (lf 1134993975837786142) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728667) (lf 1135009369001230394) (lf 1728667) (lf 1728667)) (node (lf 139105067245805) (lf 127553281785876) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 79724190736521) (lf 837748699420655632) (lf 79724190736521) (lf 79724190736521)) (node (lf 125908377215173) (lf 426024) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 1144037459111116896) (lf 7315693637) (lf 7315693637)) (node (lf 3227941) (lf 8707655926492527198244) (lf 3227941) (lf 3227941))) (node (node (lf 1279072873654468620) (lf 900799095412162576) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 100344827939109294114947084) (lf 7822320301741961707564) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 6124985639985762959368) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473761) (lf 107763951239216) (lf 3473761) (lf 3473761))) (node (node (lf 1053944578863022218) (lf 131948911951900) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728659) (lf 13825409102) (lf 1728659) (lf 1728659)) (node (lf 1085498367650955440) (lf 7010528436916257636364) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 1143993478645309456))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 10939072540) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 900822184887795740) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726248130400632852) (lf 138552693194836) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 8707655913298387664908) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403029131) (lf 139651063988276) (lf 10403029131) (lf 10403029131)) (node (lf 1387172460461703188) (lf 7379472335485979164702) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1810525) (lf 1008916274136809536) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 792723705108496420) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 97316511015049) (lf 1008885487810871312) (lf 97316511015049) (lf 97316511015049)) (node (lf 1026930679425286276) (lf 14227767336) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906709733) (lf 14161084424) (lf 15906709733) (lf 15906709733)) (node (lf 3211559) (lf 936852087592583204) (lf 3211559) (lf 3211559))) (node (node (lf 10551960982613777399830) (lf 1134986279256686608) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 100948774286038799349235726) (lf 927836086473424940) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091627) (lf 855771899257929736) (lf 139104396091627) (lf 139104396091627)) (node (lf 3228003) (lf 8707908134668730171440) (lf 3228003) (lf 3228003)))) (node (node (node (lf 872488965) (lf 131952334995484) (lf 872488965) (lf 872488965)) (node (lf 103915728511141) (lf 138546787123228) (lf 103915728511141) (lf 103915728511141)) (node (lf 679959) (lf 102262634922036) (lf 679959) (lf 679959)) (node (lf 138554908754148) (lf 127552744914956) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 81000833945388945089052676) (lf 109964249628744) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103916399648939) (lf 86865713987614) (lf 103916399648939) (lf 103916399648939)) (node (lf 1040479) (lf 1008922871206674496) (lf 1040479) (lf 1040479)) (node (lf 1148555360443678942) (lf 11409817642) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 7674566190327676371080) (lf 9297870661063897497616) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 44535120437257) (lf 5100797992) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 116010423418930) (lf 15638257863) (lf 15638257863)) (node (lf 3522869) (lf 129753378816036) (lf 3522869) (lf 3522869))) (node (node (lf 319523) (lf 1080950779503951900) (lf 319523) (lf 319523)) (node (lf 8781650092016033906830) (lf 13422362676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503521126143666995278) (lf 93467615510536) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3375473) (lf 936856487249707076) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11074183301) (lf 109955994943523) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 1080977167783411740) (lf 1450033) (lf 1450033)) (node (lf 5973385289) (lf 954876376337989684) (lf 5973385289) (lf 5973385289)) (node (lf 13872496543863466164312) (lf 129751902421006) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 9961593089371192508422) (lf 1008922871206674499) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16912982202) (lf 927828389891932190) (lf 16912982202) (lf 16912982202)) (node (lf 1013431976714764448) (lf 1080973869248512072) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244301) (lf 1098992669026058320) (lf 3244301) (lf 3244301))) (node (node (lf 10182981059645083369476) (lf 102264245534736) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 128107668906181) (lf 1080980466318344232) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789388489) (lf 116011094638640) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375433) (lf 134151559610406) (lf 3375433) (lf 3375433))) (node (node (lf 125355399856260) (lf 11543085084) (lf 125355399856260) (lf 125355399856260)) (node (lf 53331750395921) (lf 138550948364346) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946257) (lf 8781695088973470040072) (lf 62129856946257) (lf 62129856946257)) (node (lf 3375485) (lf 114362363281476) (lf 3375485) (lf 3375485)))) (node (node (node (lf 40134926016521) (lf 15033983072) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879678096) (lf 138546787581980) (lf 11879678096) (lf 11879678096)) (node (lf 1007643) (lf 1080966172667019322) (lf 1007643) (lf 1007643)) (node (lf 16980598971) (lf 93468420816916) (lf 16980598971) (lf 16980598971))) (node (node (lf 44531361898509) (lf 131954482544752) (lf 44531361898509) (lf 44531361898509)) (node (lf 175926223028272) (lf 927828392710619166) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990891) (lf 131949449314380) (lf 1990891) (lf 1990891)) (node (lf 3440925) (lf 9002758795676143108132) (lf 3440925) (lf 3440925))) (node (node (lf 3959660571) (lf 837748700628860944) (lf 3959660571) (lf 3959660571)) (node (lf 15772246155) (lf 131952938975276) (lf 15772246155) (lf 15772246155)) (node (lf 16846282987) (lf 15839518828) (lf 16846282987) (lf 16846282987)) (node (lf 3424597) (lf 129753781469226) (lf 3424597) (lf 3424597))) (node (node (lf 57727649128457) (lf 16107044892) (lf 57727649128457) (lf 57727649128457)) (node (lf 132506252353681) (lf 13422755912) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074449) (lf 1044923083876270092) (lf 132507192074449) (lf 132507192074449)) (node (lf 13087408144) (lf 134155988795496) (lf 13087408144) (lf 13087408144))))) (node (node (node (node (lf 1335429) (lf 102265520603164) (lf 1335429) (lf 1335429)) (node (lf 59926672416805) (lf 1008908577555300380) (lf 59926672416805) (lf 59926672416805)) (node (lf 134704470204565) (lf 138553498501216) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867123) (lf 882808890453426188) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11476787339) (lf 109964249595968) (lf 11476787339) (lf 11476787339)) (node (lf 2023603) (lf 9371720695450234617886) (lf 2023603) (lf 2023603)) (node (lf 6510321693) (lf 113254932774976) (lf 6510321693) (lf 6510321693)) (node (lf 1139548161054572732) (lf 1044925284241702948) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 114910844559503) (lf 1143993478645252112) (lf 114910844559503) (lf 114910844559503)) (node (lf 5302198343) (lf 16912449576) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 1004396184787566604) (lf 16443613413) (lf 16443613413)) (node (lf 3162411) (lf 8560145024297365651492) (lf 3162411) (lf 3162411))) (node (node (lf 105014166282383) (lf 9372026932528314974224) (lf 105014166282383) (lf 105014166282383)) (node (lf 114912858300559) (lf 1144008871808434220) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057823917) (lf 846766899026231304) (lf 132507057823917) (lf 132507057823917)) (node (lf 3228009) (lf 129754184122416) (lf 3228009) (lf 3228009)))) (node (node (node (lf 2483134469) (lf 13087211548) (lf 2483134469) (lf 2483134469)) (node (lf 130304812916909) (lf 954873077803057180) (lf 130304812916909) (lf 130304812916909)) (node (lf 974871) (lf 116553870213172) (lf 974871) (lf 974871)) (node (lf 138554908639444) (lf 792721504877281294) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 95117487743115) (lf 109964249989192) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015911276715) (lf 86869472083998) (lf 105015911276715) (lf 105015911276715)) (node (lf 2089183) (lf 1144030862041055296) (lf 2089183) (lf 2089183)) (node (lf 9408965512754617893054) (lf 1071953479075741744) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7674638256168252833928) (lf 79169937801232) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 99135754527523827993837576) (lf 8053588008) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577781927) (lf 1826976) (lf 16577781927) (lf 16577781927)) (node (lf 3375425) (lf 8560081975002093977638) (lf 3375425) (lf 3375425))) (node (node (lf 1368227) (lf 327708) (lf 1368227) (lf 1368227)) (node (lf 62127843434573) (lf 15033172020) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192058063) (lf 8560090965708674318344) (lf 132507192058063) (lf 132507192058063)) (node (lf 3482023) (lf 1062963873886077008) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 139651063988264) (lf 1105927) (lf 1105927)) (node (lf 62126769446957) (lf 1008922871206674460) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120901705) (lf 1144030862041055284) (lf 8120901705) (lf 8120901705)) (node (lf 1693419988130267224) (lf 765699907515662356) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 113809185431687) (lf 1135023662652096547) (lf 113809185431687) (lf 113809185431687)) (node (lf 69823350956091) (lf 86869472182302) (lf 69823350956091) (lf 69823350956091)) (node (lf 876645) (lf 9298113886230101524552) (lf 876645) (lf 876645)) (node (lf 3244303) (lf 15570567272) (lf 3244303) (lf 3244303))) (node (node (lf 2080563219) (lf 131951059927056) (lf 2080563219) (lf 2080563219)) (node (lf 128107132035209) (lf 1135030259721961512) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108541542600) (lf 14161428530) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539273) (lf 9002812842170206535722) (lf 3539273) (lf 3539273))) (node (node (lf 10847144904496058220550) (lf 927836086473162780) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 62127843385361) (lf 13825065024) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856716849) (lf 720654015100207116) (lf 62129856716849) (lf 62129856716849)) (node (lf 3473789) (lf 130855037943876) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9740205152083120300038) (lf 983107) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16107577488) (lf 837756396002148382) (lf 16107577488) (lf 16107577488)) (node (lf 1810635) (lf 102262635069498) (lf 1810635) (lf 1810635)) (node (lf 16846315707) (lf 97866467393556) (lf 16846315707) (lf 16846315707))) (node (node (lf 26939175837705) (lf 139651063988344) (lf 26939175837705) (lf 26939175837705)) (node (lf 1630403) (lf 1080950780041494558) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 9298113889528636407886) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 7010528450110397169700) (lf 3359007) (lf 3359007))) (node (node (lf 12550660251) (lf 79169937997840) (lf 12550660251) (lf 12550660251)) (node (lf 59928820162629) (lf 1144008871808237612) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 16376389748) (lf 15772246187) (lf 15772246187)) (node (lf 3359067) (lf 97868346441776) (lf 3359067) (lf 3359067))) (node (node (lf 90068884532266470469812234) (lf 102258474123292) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1080987069898670224) (lf 15033172044) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507057856689) (lf 846766899294666764) (lf 132507057856689) (lf 132507057856689)) (lf 900827137522073616)))) (node (node (node (node (lf 1335431) (lf 109964249595932) (lf 1335431) (lf 1335431)) (node (lf 103915728511147) (lf 1144016568389681180) (lf 103915728511147) (lf 103915728511147)) (node (lf 9002984002601856041108) (lf 139654083887216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727597867061) (lf 1098981672567603212) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7453250302387237781643) (lf 116561319460928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135252682358950) (lf 109961766567966) (lf 135252682358950) (lf 135252682358950)) (node (lf 8389369933) (lf 8053686336) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 103365234393126) (lf 2089087) (lf 2089087))) (node (node (lf 97317584773261) (lf 6862900443329807499280) (lf 97317584773261) (lf 97317584773261)) (node (lf 15503794375) (lf 5100699688) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 9395920908) (lf 16443547813) (lf 16443547813)) (node (lf 3326251) (lf 9002893903664964468772) (lf 3326251) (lf 3326251))) (node (node (lf 999903581619609742) (lf 86864908501020) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 131405532717255) (lf 8265096202707324796972) (lf 131405532717255) (lf 131405532717255)) (node (lf 1080994218402152620) (lf 90169080578056) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3195245) (lf 104465550524466) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4630814725) (lf 10940039198) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 1144024264971190300) (lf 130303739076749) (lf 130303739076749)) (node (lf 2023641) (lf 138546787123252) (lf 2023641) (lf 2023641)) (node (lf 8523800691) (lf 93468018163726) (lf 8523800691) (lf 8523800691))) (node (node (lf 774698310208405636) (lf 116561319460940) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7010609527555859234970) (lf 837756397210255390) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12986944728738600517712) (lf 1144037459110920256) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3350935) (lf 11946688562) (lf 3350935) (lf 3350935))) (node (node (lf 12013756563) (lf 94567664025616) (lf 12013756563) (lf 12013756563)) (node (lf 128106595147973) (lf 954873077803057192) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 1062972118612672548) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506497) (lf 12617826342) (lf 3506497) (lf 3506497))) (node (node (lf 29140078370853) (lf 109955994943516) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535523123217) (lf 17046683700) (lf 44535523123217) (lf 44535523123217)) (node (lf 9372026984762366017742) (lf 1044938476770623496) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3408249) (lf 15839232108) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9597689991) (lf 13087752250) (lf 9597689991) (lf 9597689991)) (node (lf 62125695639569) (lf 1144030862041055260) (lf 62125695639569) (lf 62125695639569)) (node (lf 15101272265) (lf 1135039055815114804) (lf 15101272265) (lf 15101272265)) (node (lf 8389615723) (lf 10738630676) (lf 8389615723) (lf 8389615723))) (node (node (lf 711647915559436422) (lf 1080987068958376032) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 17114325179) (lf 8855337962174994251806) (lf 17114325179) (lf 17114325179)) (node (lf 1925349) (lf 1135017065582624840) (lf 1925349) (lf 1925349)) (node (lf 3408145) (lf 16375873652) (lf 3408145) (lf 3408145))) (node (node (lf 1220745) (lf 79169132593168) (lf 1220745) (lf 1220745)) (node (lf 8560262138234951729288) (lf 11543150636) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 1728700) (lf 7449976939) (lf 7449976939)) (node (lf 3490125) (lf 1062952877561839658) (lf 3490125) (lf 3490125))) (node (node (lf 22542605918217) (lf 426012) (lf 22542605918217) (lf 22542605918217)) (node (lf 132505178595529) (lf 983104) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129454063665) (lf 9002677717688710758412) (lf 62129454063665) (lf 62129454063665)) (node (lf 3383707) (lf 127557308317776) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13490004101) (lf 17046986878) (lf 13490004101) (lf 13490004101)) (node (lf 92487031319405306755432466) (lf 954849988058611742) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2056415) (lf 9371954898024021098554) (lf 2056415) (lf 2056415)) (node (lf 1711436586065756252) (lf 9002893894868871446548) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10035389090457605750796) (lf 774698303697944592) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 97926681079912863791333380) (lf 1144001175227400222) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 1080980466855444564) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 6567833613938326896676) (lf 3522847) (lf 3522847))) (node (node (lf 1279038238836817932) (lf 79172890787856) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 100344827939109294114947140) (lf 9371783753541599313964) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930605) (lf 720654014831771656) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375457) (lf 12617908272) (lf 3375457) (lf 3375457))) (node (node (lf 1053944578930204834) (lf 113254932578332) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1745107) (lf 116562057658446) (lf 1745107) (lf 1745107)) (node (lf 1085498367919587504) (lf 90169349013516) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1080971122617221136)))) (node (node (node (node (lf 1597579) (lf 116561319460892) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 116553870213148) (lf 95119232770189) (lf 95119232770189)) (node (lf 974937) (lf 102258876825652) (lf 974937) (lf 974937)) (node (lf 68727329169461) (lf 107761535320076) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 42333143965709) (lf 138551552344128) (lf 42333143965709) (lf 42333143965709)) (node (lf 11585104751532957843482) (lf 131951999451166) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16980386013) (lf 1008919572671742016) (lf 16980386013) (lf 16980386013)) (node (lf 14093884494345342271550) (lf 103365502828586) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 114909770817673) (lf 7600770206279531741200) (lf 114909770817673) (lf 114909770817673)) (node (lf 15503777927) (lf 1008908577555300392) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 116009215361044) (lf 7047274535) (lf 7047274535)) (node (lf 3309873) (lf 8781695104366632828964) (lf 3309873) (lf 3309873))) (node (node (lf 123705863954577) (lf 86866519113756) (lf 123705863954577) (lf 123705863954577)) (node (lf 8781650092566125297862) (lf 1080958476622889004) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 7010510420318724866056) (lf 1957999) (lf 1957999)) (node (lf 3162479) (lf 9003074055346641010738) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13221568645) (lf 1080971123556745246) (lf 13221568645) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 8053686300) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 2023623) (lf 1144024264971190324) (lf 2023623) (lf 2023623)) (node (lf 17114783975) (lf 107761669537806) (lf 17114783975) (lf 17114783975))) (node (node (lf 1171471) (lf 138551552344140) (lf 1171471) (lf 1171471)) (node (lf 9224218816401005428890) (lf 8855274911780210950174) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709890896033) (lf 138546787582016) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293449) (lf 134153036365940) (lf 3293449) (lf 3293449))) (node (node (lf 46731190509587) (lf 8855211853688846254096) (lf 46731190509587) (lf 46731190509587)) (node (lf 128106595147913) (lf 131948912148520) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205487820872) (lf 122608164356138) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195205) (lf 8781695105466144456742) (lf 3195205) (lf 3195205))) (node (node (lf 88255274414894044026257412) (lf 131948911853596) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 53331750395977) (lf 116560715481146) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788341966) (lf 104462731952136) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 3506553) (lf 127556100358206) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13355835527) (lf 1597516) (lf 13355835527) (lf 13355835527)) (node (lf 11216124826914660876304) (lf 1144037459110920220) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1007709) (lf 900822184887844922) (lf 1007709) (lf 1007709)) (node (lf 8523833403) (lf 90169885884436) (lf 8523833403) (lf 8523833403))) (node (node (lf 927828394321764486) (lf 1135030259721961539) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 175926223028272) (lf 1134993975838081054) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925351) (lf 1135020364117164108) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 7010510435711887654948) (lf 3277077) (lf 3277077))) (node (node (lf 1777801) (lf 79172890689552) (lf 1777801) (lf 1777801)) (node (lf 5302231115) (lf 11543347244) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 13959323728) (lf 16040960235) (lf 16040960235)) (node (lf 3539279) (lf 8560172049193664806954) (lf 3539279) (lf 3539279))) (node (node (lf 57727112241161) (lf 622620) (lf 57727112241161) (lf 57727112241161)) (node (lf 132505178595473) (lf 113263120072776) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312604388730732592) (lf 792721504743063564) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3506559) (lf 134154378182736) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1006739467) (lf 123151745187875) (lf 1006739467) (lf 1006739467)) (node (lf 29140480991253) (lf 1144001175226744862) (lf 29140480991253) (lf 29140480991253)) (node (lf 2056395) (lf 1144016568390189114) (lf 2056395) (lf 2056395)) (node (lf 139105067245757) (lf 9003074038853966594068) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 88520417992845) (lf 79169132396560) (lf 88520417992845) (lf 88520417992845)) (node (lf 117111478853765) (lf 12482723880) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 9372081019704308629600) (lf 7315693605) (lf 7315693605)) (node (lf 3260709) (lf 9002803831672416895012) (lf 3260709) (lf 3260709))) (node (node (lf 10478164980977407000588) (lf 7600959357463881646096) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 100344827939109294114897932) (lf 8265042159511796252716) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016824881924623630630988) (lf 81372987424776) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3490145) (lf 8560226095687728234544) (lf 3490145) (lf 3490145))) (node (node (lf 1417261) (lf 8053489692) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 139651802185806) (lf 1744981) (lf 1744981)) (node (lf 1085497268139327664) (lf 8707628891700623392780) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 1143993478645571600))))))
set_option maxRecDepth 524288 in
private def p30040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44fe255913ea2bf407c3db515d80ea01cc011515b8c3a192a8acc63321dd4056251844d091a4052395c7cb0e55455e1fa82f50805455688187b4a2a718ec31f84eea2a34424173514f88aa10528a6c4ab07c2115c26147398e761ce28a5c7dd22931ebc3ae4ff39fe611940be51478cc21aa28a2c09f1bd1450e226848f0971450634d9105097144fe1f384c8a27b12c416c8ff6a277113c29b864c896b112c1e584b4a27314a42a6513788560cc2874c50d038543360bd90cd21d144d622583cd096d445639787370fae1e04377877f222a061a854c3f721511bde39d86f6a26715d47f550d5a1aa061a898c72f0e6e1f5c3c086ef0efe061c23084b8a1a7434c3ea512f8e5e0b82896c2811d2544ae1ca85baa25319ac33484eea20f0fec334860a8deb1bd488382e4a24f03441d0512587ee1052870c73721c20622891c17d01320492890c3f70821447e3c0877ea23b157c2f09082a237442c25c511982ce05ea88bc49f0d1d423629185072119445621084b8a1cf0fd487351138cb219da888c5a90b5a13ba887c4a7221d43a625390e8a21f12e43bb87d721d31bbc3ea90e8a1d7126c875510d82da03240c9510b85c644263bf91078f021cda876d0ed0ec944163bb91038fae1f52879c14521e5440616a8ff6a1d70b4487550ff8d361f543eb872f05c543f618a8358a1f71f2c3e450f989520b340b48186a1ef1f343b38406a1eb1de47fa47498eca1f2c3a447678f761d9a879c49521e30fd4222840720423fd2877c4a70ca6434434d87c921db1f2c3ec50eb894e194c86887c90f961bc43ec90e9830e10bc34d50e7880e1d9c3dd86e702f5439629186a6a02b19dc25c90150f91438e3068676a1c31e0437a50dfa02e05ea86ec7cb0dc9436e24f84c6a1b3192c86bc77f0f021efa86ac2e30dde434e3eb872ea1a3194c33b50cf8dde43363eb86e28b3b12ac2ce50cb82da06520ddc037037543261b2900aa18f022482150c58a6214bc22050c38ad616e2860c66d217f190435450a7835e0a542208531214d42f602080baa177022405950b98a0e152a816c50b205a153a841c5070b2d08e611c90828f3b1594044822503f502f63ce86fa817302e400580bca16f15940fb50b58bde141c859c5290a9542c61668a80a15f145431350ad8aba1bfa855c52920ed29ce21a843714e51e8e29185b88dff020c0f646df8dbe1e8c37f50a9893a1052853c06103a5429604781f8a1470bac1ba82faa107010405d9083059142867f880baa13f002406b47438eea1d0a84ec7050df1426e34282c8a133156c2c250978632008a84ac2eb08020be2849c07f01ca0292848c5c30a95423e2298440a11b17842a650238092408a3c7c7b30f1d422e0b9817100451b163e286c4a1131c4c35881cca10f15b424250858f661e62841c6890d023fc2390c7c30e411a5639187b30e251a3634684710d290c2e176830aa1030184220507f8a46153283ec5230a9541ee3ce8796a0f306b40218233038141de02e81d2a0eb0984362879d8f8a1c6a35bc6b70f391c163e18704a0e702041ba904103dd41c60d6804b0a32071a837c4fb05d600c41ba82fb0c3e1612384c7950b051ac63588708a0db0bbc02f839d0a560c82835c59520d315842b18484a0cf0974832c7050f861c62831c31f0045418638387118f8a1c4282ac1ad20c2071426a84d720a94186004800b03a6137c0fc505f8aca07e282ec70f0d85416e176804b0a320c1a82cc35f070d1b86176804b0a320c2235ac1470d6a1b82387c7c30e1d415e2b28596a0ab074c00981f8a0a7161405590518f361b263ba86c8a09f1b1c826c7b30e81412e303827ca09306b402585190389411e3cc86fd8f661bf2822c6c30e7a02ac0a282fa8f0f1ac43c384d2a08715ac0fc50418b06264638787c30f29167624e8451098916662cc84d70b3907360d480550399262e36a89838fae1bba06fc5110d15037606e801301bd25fe4bf904113060f041d5898a92ff26444c18981075e25fa4c8c991198e0ec4666499187920ef4661498d92be263430f8990a0830f3c1e183b719b940fe1e085371fa5260e4c18985076a25f281ec0530a3e073257dcafb0a762e0a81dc095090940e6047856503f940de319864d206b0b9c819c7b90f761cca539c4ab09821a9c23f839e8aa7154c5398ad90a722b5a3a6c7af0e9929ee255845707c613122a9c55314f614dc53c45538a7614f457745518aa613542a8503189560fdc22884409b2707740ea8d92a01b12b4806502f81120864059502d868e0cdc220502b8ad616ea814c56d03f1409e338866f09dd40967fd819906b705b4011435586b610d41aa502385da103c28a830a8acf15a42b38484a0431de480fc7cb0ec940760bc901b8ece1eec3735019891e05e425b90178dca40563e58778a0270d7c1bc501188ae12ac1ea900b08de130a214c42f08521a6a807c4ab07aa403618a83a4a0170c5425583d50741402633686aaa00f199c34946098cda182413e45bf8ad607f22dec5bf09be16f2802c64105b9400e25481690cbe06243efc69b0dea1e043ef500182ce0a7215cc56f09090ade15c8483056d3ffe2ad85809ffb14742ae85a69ff705ac0cc4ff98b16164c2774ff782de06527fac4a3088a122425c4ff389160f1c1bc4ff1810e022c2424fef834a06ea7f6c0410169) (ReplayFast.packedGroup 6 0x198421b84330d4e16c42cf844308b211545bf8b9b172e2e4429e84a5061e2e241d5835f05ea0e143a3832c8dcb116c372474f8f064464376c73b0dd91b9622184590e9e2e34372477f96d219844a0877e8e9f1d3c5bf46e597022dc236ccb5b082a1b643728b7316eb1f545b24b738efe2da2547c58709dd1dfe25191430efe1e0439b8b5921620b8a372c41516b61b643728a838cc225024a1c19b127701e40b046e595f21b943eac49f22991b965b986e51286128c22691430eee1dfc3eb87810faa1cdc3df8a8f16ee2a0c1689151048e094c49d83e516e92a3e5c582e3059a2a3a5bacb7715060b44319869f0c9a167c29a85fc96e72e6c5ba8ba10cbe0b3c5c5841f21fd1b96372894396e6262c5ce46e5894611348a187790efe1f2c3c086e50e6e0ba42478253170a250c5c5893a970b066c03c8161027644645ac46d98db212bc20a8b85093e130c3208661095e1a9c2f182c50d212e1657c841516b62e3c5b24b8387562e2236ccaf9082a2d6c5c786d917062e145b8898b894e2e523a7d0e116e51b6657c841516b637440b390e10956127c26191ad07520f9c1ed874f09520b344c584a90db22e5632f91668db3250c5ca825301821b626e8cb7516ee2dcc6e8853d089e12ac24f84c305a240dc1f38253127543865cd8b9d0a7a113c319865f059e430632687b5217f1f5c25387d50d35416625590da9ba32dcc8d68a82971f2e3c5c9c66116ba190425786a90d4e0b2c2d8910b0896123c2519143096e0ecc5c94b8f971e2e0c5c28b71089a2e2a5c7c44b17022e365b68b8b891e128c167911a8e471ecc3914b818896128c5ba8b77228614f43198b7da1ae1932545c48f0cbe059c16987dfa21e108420f87de86b705ac1ad46d980ce1b62544c4af0b6219043534a8789620c541ec9126928312c416d90be8e8f1d643a3440587ea1012208c09f02f90bf620882fd0b2d24fe25491648ddf12a4173872f0e661f5c3dd86ef0f72061c49ec42f0c991d96174817b0ebb43743984415882a1164255849f098e068449e827115f22d6c8d78a8902ca130c3b2875d16f924f65448415093e2d6c22c84ab0986131c0d0818315f20f6c05c893d12822e4c5c68253151524f620a8459093e12ac2618a8902ca2d6c26381a10eca1d742278a868ebb10842548af905a2061c37786f30fae1ebc397875d127a46bc173493d85a210741d484a9229a0f6c49e894117262e340609058927b113c173825312791d9620a84590956127c26381a109861d9449f827115f22d6c8d78b7da18202e45c78e08927f0ea45448b5b082a127c2548af9229a0f6c49f894117062e4c5c6825301820c3c1af91b5234924fe05c8415093e45345448b5b0956060c57c893704a624fc5bd8b791517030404f826701ba374249fc25300ce24fc06086d9a34603e43a587bb0db12a1e20a849f229a12ac8608b84927f43045ca476595122d6c20a8af905a21d948d78271017224fc4a08a87171924fe05c91af206e382429c893f013e2e2a49cc5390a7a2e023b2c2d1093e12ac2618165095245341ed87651272262e4a08b93171a094c06081891316469249cc2d1095224e4129903705ce14f43978b7b0fae45ea3b2c2d102ca12a43b289411726094c06090e105bd1d9631982e321fe1cc4399845f0f961eec37287650f7205ec545864d0c9604ec29e860d224a2df28dac38723671d6436a517f893245fa8d8c1a114f52a2e24a8a8aa1cf0514873519f85ea0cb28cdc14502f5453e141817a882b10545b246b38c1a2dba003c0070eea1aca20ac41516d1410e0d8904296df0fdc250914e882b2a245ad8a8d0952450c3bf87810f7e1de43e586e5089a123c0b28b6f07ee115420a860d0c9618cc5b64b6f8952450c3bc87cb0eca11342478b6f23330b448c84b8f9286027c5c74415894210545ccc13b02f52dbe5cc8a8b16dd2a3625790c095170fd40a2861d080d2a268cf91ad15012a1624c91988f7b19342d0919b0f791dae3c0876a92231544767474f951a2a142558af908b2131c26181a11222094c3a78271151202e4543c09f1c111d3e1d4914d07b62a1c5458a8900ce468c04f874f01f61b7639d86dc9b47017c06d4d959b8e36540ec8da28eb31f5c3ac51af84aa094c49f51ad893e46ae255819d08b2131a82fc1b120bd467e8cf8a80a353119c22f817aa33f2d6c57c919f16c9469e1fa8449028a187424a8406a34b027c1d880f6a34714f42278067061e0edc198519fa33e2da28d0c73905d1467e25191430efe1e0439b82e904a644040cd8936a323128c8c8519d84a624da8cdc5dd0f5b1ebc3d65199813e06028a8c4a322a1465e17e8410a32b450c8c9c77f0f021cdc1745191a216450a8c7c3d7201945468a89142a1ab12a486a51758c961f268ba87c8a31b0b8c8b8918ba1f61cc28c4c2d30fbf129c3ef5187a2be192a87fc4a721fd46163299180a30712c40b78198a303185c80a517f813e05e28bec149004545ee37780c1031145e631084eea1b311347fa861d21b14506251848d0ca645028bbc145092a187487351758f961eda8b9c6eb0f021f428b8c65922df185c33b47df8fbe061a8b6c641228f12bc8a3516b87ea185420351698a6e1772880c4b12201430616b90c0a2cf18cc16790fea2cb1bd40c35163872a0372869d0d305c94586239846b0329)) (q (ReplayFast.packedGroup 6 0x4494890868b029648ae288830682db1a9c354859f059648ac1c540d382da034c0c9523b8a6e113c319835f061e16841c2922d0eb548e60b28186a46f0c842205235818246fa919c403233a0dfa918c491202646742015025a04a0df2917c75b0fb64732916c7890c9948ae3af86f7031148a630f81451ce1489e37189830eb247ee8fd8184a44b46942e4837ca4471384313522185ea387c90fc51506054876903921ba02e12e290cc7bf242f447c25c52158b1a0c1a909c7890c95484633686aea41f10fc1ac520d862a0e7a905c46306f948263c486e52261481e0b2817a8b0f16342c3520586be1dba901c43702c148060228304a32f0c3c8874709891211141df82f5232d134e2698708a3ff0ca46e251fd8ae21a2a305c27b0c15146628c830aa3f710b41c351f9875a443a8fbc465030947d616586a8a3e7157c2cb51f185e6183489051ef85b606528f6c2f306f147ae06087baa30f461c20351e9808a0c1a8f3c085016d479680f8406a3c70bcc09d8412a3c3190416d86aea3bf1d5437451d58ca618cc8ea51db817215d48ed51dd85b219b435451db813e38a28ecd1490de5475e217864aa3ab168434c51d3893243743a9817923a311941bc51cfa34e18748c351cd870a472e2318698a393119c34d503d88a240f22d5c3630b560e7a3a4c6530c661a62199c3330e92100a8e3c08f2085471632f91c38c661a6a1cdc56707360da28e0c315074145063199140a37f0c3c1c351bd807e0c128ddc085017546e624486151fea46de81084028d031a0424251b5891e12e40b28777130606128d7d1050971468e17a840506ee46763aa8768a2cf122430e9166a32f101480f91958ef212da8c4c6332307194c34d517b8a2a0c1a317d15f080518a631784d90c5102f67f780bd04c545d62328386a2cf12dc8108406a2cb19843554007800e1dca8aac50b060d454624d9112a287022405d5131a262191a89ac519038944c6215832ca24f0cb4215864ca23719843535115972e1a9a887c35f070943c63ac8384a1cf012418350b78b420e12851c50b060500ee01d803f082541ce02d8440a08b04ec20b503d893a130a1b3c36709dd40963ac8750a0330bac82242fd87ee0bf2801c4fd20e5364e24a90e68947128c89847d7894644523e5c4b120491f1625190188f87122487847bb85a6400a3dcc4a322691ece124919c837714140dd47af893643423d2c4a322851e7e0d890b68dff069c37f479789fa428a3c0c1db1b251cee0ef903c897b06744cd4189895206220e4c1a7039109d625184bc835706ac13a4277835609da0e5c1a7039507b60d481ec83df06a40f741eb835207aa17bc2eb05ed0be617582f885f70bac17d41bf834a06fa1c3c4a5070d101e1fa840688070fd4201440987ea102225dc4a309751a6e253869a830b12a40c2418b8952062a34ec4a70d391a6625386988d43129c350438d894a0e321c5c4a507150e162528384871312941c441bd834a06f20dcc1a503711c9e39d872688d31e0423446eb8f021baa35ec7b30d791cfe3e2873e8df71f1437d47938f8a1e5a3aac7af0ea91b6e3d786da8f131eec3dc47718f961dc23a9c7cb0ea51dbe3eb876e8e531f5c394472d8e5a1e923bac72d0f251d1639687448da31dd436846bf8eea1afa269c7c309a51e163e1879e8d9b1f0c36644d38f0a134a3b9c78909a511a63b984688edf1dbc23447718ee211a2886c633220f197c0b49188839f069c0e744b5894612d20c3c4a9030d12de25184b68d3f129c34f4b9d89422e725cdc4af1735250e22d8942a19712c48654ff789623fda86dc4af21b542b60d490aca14b06c48525077835e41da863c1b1218d40e60d89038a09706cc82550f78a5a40aa814c1b12051402625790088c1306cc30445bf836216fa0e3c1ad038d0c0e176830286130bb4184460b87f6182a09cc3fd0271070e0d681c2838b06b40e241c1835a07020fac1b103e9132625584c8898f12ac26344c589561312261c4ab0985074e0d781d288330fdc20c441387ee104a20bc3f7082d0da61788368860b0bb4182430785da0c1a1d0c4ad0741132e25584ca86430bbc19041fd836207f20fbc1b103ed07ee0d881fa83f306c40fc43a3895a0e8a1cfc4ad073d0e9625683a4874f12b41d346af895e1aba353c4af0d4d1aae25786aa84fb06cc13e41978962065a0c9c4b10325065625881948d5312bc35446ad895e1ab2874c2d52305439631d91068f3b06c43ce50ab835e42aa82ac21520a93fee2588ffa833312c40cc50e1862e1102858cb93004542168aa864a9ba30b6c8b04ba189c2152a5cec3f70c46465a5cdc63f21c92e5e31186212221161e2c39152972b12b418a8440972712c48864b858c3e2e125c7c2570bb91d068428740971b126c88c4b818c3e2e025c5c7d10eaf1e043ab4b8587ea126c5c24b898ed61f422a6c50d0a992e1633b814521ed032606480cd00452e0624d90e68973128c25c4b778cb240523e4c7c90ced2dd60ce910096e712ac0ce8ff696e318cc329849b151f185c8ba86768eff1edc3234443835a43a220ac44304d22d6c57c8415058a1dfc12a8f768eff110c5b3474b894646523a3c2cd21aa108437746658cca198c27746e58f761d2a36cc58d151d110e5ad841515f21b6437284430efe2dd2221caf9082a2d6c36c86e51726) (ReplayFast.packedGroup 6 0x1640e9538d80b214a40e9538b88ee11ac95b4b05895a12bc58885a116094e2619183e8a70b4e146945387a53202929c2c4ab0962068a53fc6c9014929be25784b114de12bc2588a7f14e20b4c5994a7f895e12c416682cf14fd4e0e25784b117724e0654a82d317b54d960299364a6ff01649bec52d03a54dee04181eca6f312bc25882dca6ef014c0e75367895a12c49b3537581c203729b9c4ad095e16f29b8c55d03d94dbe2e6936d8a3a15029b5c0e101694da602a9364a6cf03f406e4a6f963a29bc591c2d1164507ae2ad86f90e1e07aa9b2c521039d4d8e04280d8a6c3015428f81cea6b715ac9ad535f811e16fa0bcc165091e05e2928c44524a14d76881869ca6b714b42e0535980d61af438e5357839e4d562a093538eea1c329a8c52d20ed4d3e01781b8a69b116426340a780620bdc82780a6a69708049a4c0291fdd4d1e030805d07414d162b2821b21494b3e28e92cea687020499e52cf89f24b3c9a0512b8abe14b42f1912aa68300bc7f7533f868a416a99ec55d04be38bc0f6533b80aa147c832c25f20ca073a266c4cd09a2160a99cc7450d814cde04081eca5f70c3c1d9838699bb00e407e92fa999b333466383b319b9330e1e28cc2998b0ebc1da8cc499870ee41e58cc2999b0eb41df8ccca66b157c2ca53338b5e0c6c1cf5331880e406c8bf5233888e48ca975c44b25d54cbe2258274a413113c29b9208a65b115403a814b02c14cae247910b09714ca67018ef904263dd2993c1f703fa02241224ed1807e142c1a483069d9b159428982210b2d3abe7688eaf0ba63b32992c21f008602ea991c82b0a6e205a990c221260d4c7e3d6877ca13f003c00e80ba9eab144428a868c9b3328c429c89b69b1b26fc29b89b69b1736340f181dd03ce362a6c6cd8d03ca07646cc4ed99eaa3dda6c6ced91b193d56786820d1c3136be84f80b4973f003405a4afb9eaa3c241008f7292732be449c8afb173d366e6d781e503b2366a6d7cf3303ae36ba989d3131e194c7678382071c214c6e0918ec0a61f4c6c9878dfb041237ba987c20b261d4c6e70a8f0b040e3d5a85cc5e1217102360c6808d01ad22ae46d853711554c6628981c49187230c98c88ad078a229a98cc3cb077e22ea461c8d711560ed4461429b85363d6298bc6dd0f0503ee04f80faa62b17942cb53139c32081c7ac53118a2e070a144c61d05114c3e1098eeca61b010c0e040df8942188c06f9120a32b059c6c94fc1a02e05f2393d0dd23290a268d381450eda1c9c1444f7985023a0a7aecf011bee08447934e1d9eba3de4100820504063c4c7e082371c3949e693c864ca61715ac0fb4ed983be3b625becb7d09714c2600d814c81673fc496b80b2a60f144c0e15305808205320c0c499014605fa0bbc17708c20602981c4a10b1a188c3455301891612da97fc48b078a12da97ec04525f7021405a4ff38ef21d4c86e848f1fe54be604480b4a5ef0fac97ac5ff072a17da979c0470096104a978c4e309d216ea969cb9725a617ea977c69125a61a3a976cf8502323822975c48d096d4ba6228849d098d47362d0830f23990e162318384a5cf143c31352e59ff21a42971c47108e60af2970c3a325bf12040cc52dd8ac60da296dc45306b14b6626f8548a5af01040228412a5ab14dc7f240c9a58a0322969c6610b0e4452064c0c9032d08de0218236a5a3021406d52cf8a824b363ba8702a5970c7406783a0a593187476b52c789ce18aa93fc63324fd4b160b581948f87187c3e152c3a4820bda097c3e5025d4b060b58138a57f150403592bd8d7e1e4295dc39507dd4ae601c80b4a39f11248e752b78b221a4295ac44922ed4ace8d38c08a563187c60c50b787820d7c18790b6a55f0bd404f9230a55b115c1f184caa557185476b52a98aea196433c52a788ae0f8426552a589ce165a951c369090948ce24882f524654a8630b8b76a53f11a43e8529d8c523b5a94dc1f5251d4a6637e86c6a52f08ec81c8244a52b1644122528fa51e4a5c94a8f48a52f08041068dfaa52b081c701528f9df24a3c77652938402083c7ab529184123dd2947c2031bdd4a36023928b8a2e0712944c45f09714a1e88284b68a4f1244203433b86960cec22045258a4e149422052858a2e18aa941d15f080d4676248837d233a101a92ec50924b94a067dd8f9505023c32939d2731d7d49a693484b6846f144c11b81c4a4ff12248c3527d8c3a12448c3440585ea10125c4cb8921a1258630e8960a10b185c32990850d3549ee3259279a1ae12da93bc00b03f149ce9398eb2a4eb0f6c264527385023a2a938c22520bd38be388871a9b9f059c24d817c9aef373c6bb80ef1c5d49be1e884baa4db123c90dc44d2435481e2479206a4c7123c93187a4a4ab49541a84991932207b2935c70f03d949a685f8776a04340848d350f5a1ba43d2143c4070eda1c9c14347c5878e027c3e252678c2a192a932c4951fea498e3bc90dd240d468e22391a2a4c343ec33b525f811e008a92ec5070d19496e3298b84a4b311bc2615257811207e292ac03f0615494e178848481f3019c07c5251891212da927c5b1073d49362b7809503f1492e02181c4a49318cc32552478abe13ba3b9c7730e860bda922d04f05ed47de06091f70711490e0e2800903a549063a28702a47f3df42008e6c8b6b16d42d984eea47b))) (q (q (ReplayFast.packedGroup 6 0x312e67c8c4b18ad51e622b831507aa0d4a84bc2ef212d51de87d8674a8eb144411e54438c2e510aa39c13b0cf551c622892d72855513e332944ea8df18cc9f5525587aa0c5422b925527e551b629a806527e51b1636286baa3e31e24372864f23e20cb2a35c53527e551a61e480a10af20df2807c0bf0b3e403a539c5b107b649d453984c2884712a421153ef8c821a9a211c35f01820ec49f7818508461dc4378546782761834854500b817e402aa32c2f328c7183478f546187ba1672a2fc2011e1951762838548a8b7095429c8746a8b30b4460854578c464492a2ac49727ed514e31185930d251636311858d0d25514633092b6a89f1a4434786211ff151368a48768a8972f4c1668bc0a44713549114cf99896187467c544989b6138c2a5542189aa5082a23c4db09c61522a22c5250a91510e30a8c4e9df7138c17784e905e23bea8c3c449230d5106042943f80ae035a097c079025d50f669d8d2304fe354228cc04b0a3150ee29e80671b9150e62f186a6883b0d7c20e87d8a86f18cc32f82d3218150d602381c6a86715e42ef5431808e4c62a17c13504f950b6321863d1ff113ae26e84eb0b2d50ae22890a922f619eaa14c34500760c1a952c09503f9423e18c839a86ff1364952437b86f611741bf4b378a722cda3e7d08f0f9d45561a19154a84f144c0e354258b323b4aa11c5650b29508626f8594a83f15940fe541d89ae139c31352e7a82e4b9a925c5170452492aa0dc6410d5910ce2198484a833143c2888418a82f13642738594a82b0eb4980541383e20af2a08c517038d42163199084a81f0c741d3540d8cc21a42a05c4ad28130c541cd462f8a7a124417a862ea80f1134245861d236d50162c484eea8070b4c8e25401818205b2065c31501954ffe02c807aa36f0efc17a91b7096d312e30a861718954ff61df9268a58f135c96342fd88a60bf29fdc03b02c14fe629b922ca7ef0b8c86a873108ce43ec8b7518ba3160b929fac0090016035a9f9c45707aa43f29f8c2d127ce108481b474782d21d1a9f7c35f018206148ec8386a7db093417453eb85a2435423390fea41719e422f920aa7d309f414b50318c860c6c81853e78c660b44173893f0e5e119c85f53e58c2e4f8e2ba8674a7c30b3c9efd0d327814f764c191030312119c8e153db859a1bd23d8c7570f6132b665686170c2a30ba656cc370c3a32b26ccc5790bb536366cc853d1b194f6605780b100454f5e22a814902c118be224862ea7ab0c741f44fbfa60e070c28b868a9b7f36fc7df81e51e253f5621a816086af01e47ea8356a2b70d641a990f18a160c2a40ec057007201ea3dec44922b510761fa84910ee101c640e881f004501be2d0806f0bba107487887a680df18cc3de400180de000403846498c92107c32753d38c66125c30b90eea7a31244224853705ea18be317864ea79b0b3c9e653cf8c660b4487751c187b247029e6c6330922185487753cb88ae0f5426253c987ba131421a83a1278f12040c94405892210129e2c2f31e3d4cee0ee933aa4ff113493f52a9892e4aa2208c4990821459e22691669ca315947284b05960a2c2a666ccc3199933161dc8cc4a69707849a5529184024a428dcc445237143ae0b290eaa173148c85c532581124c920ddc03d038106960d281baa787086c3cf479780621e5a33dc4510cf52e762298b9ca783197c16791c2a0db40c481e839320da14ac1f085ba970b11245c243858b420e1434e5265828a49923efc65305a21f7a37ac6f5031144a625a83cb0efa423e3d685de8c7f18fc31d912922221aaa1cdc3f7211d0ce624280910735016e02d833906412e165c0846717094efe0b78192a7670d7c97d4fd589c6136c2a78d8b0a953c7e228849d22413b9617884e905de138c1ee8f1e9b430bb417784e309b6115c1f1854b06a136566d08d9503be07947724fd385da13b426d84550c4e448279fcfd31efe17247ea4f1f8b720e7a77dc5b9074d3b8e24186909b8f21a42d088789b43371c79f81d71e3d22ae45588d69b170f949d947819b163bec3c08ee303c236821abc2ed05de116c1ab531da63a3d4a9dec2d327771a6c9dcc42f030d0ac61588484a76f12bc1fc82ef276b190422048b58cce1212454c8b5075a0efc45448b5916a0ecc45353b385da0bbc03c845b06a5493e1ef8f2f85e20bbc9274efb9b1636ac77d81d71e5d3f062448fc124a1394610d85969c9b39441408e4ca4e3230445982f511a90d9631990d88197032c1b283a09a934cd42ca85610d4d19ee24e84128ceb19d422f867a9a7f116486d4d319a9234c469f5243808a4196288830a90e721cc43a84ee9a8314a428692429a6f0224938473b80aa41920d3c1a70e7534d669e8d3b03ae3422698c2011a6907d604481f49a2b14349254d0f9a62343c1048d149a63081c1098d409a1b3434698820b1a6d4ec608580dc84ef180413b53af8426359a9d6cd4d1a36080c6a241c9a13a07229d5c50d275300f40e253a78e021afc03453a58d7e1c029d1c4df0b2d4e8636680c6a687080c9a1539f8bde09c29cec34f00f54e6e37c870f21591a5634a81aaa733180409881aaa723156c0f65383a7224e0a935c55d24d54e5e2d089e0a72b2a545e780c112914e4e2ab8582a72312bc258939117920b445495391895e12c416682cf15493ff61c18ffca71f) (ReplayFast.packedGroup 6 0x14d4a5f853d12760f9403c8d8906aa07948388e92a97f2ccc5b88b128c9f193c3268617297d24ee6468b7118510cbe22a83f7013612bc3208441061a2a3422a844d28521dec37287890ef243ec86e849b240e04ec49d816129820194197853d162645c458e432f8c9e531419754c198be45c46144cef8136532c50d844d28521ddc3bc877b0eb243ec3c494c1144615d476989f125ce33baa60c48d089a27c430b9171140a192ca60842b0c620b5c908859f0b6247e450e54d18ebe1bdc0c254cf81362f52a66c49b0afa52d48b98678a997026c51054c981362f62a63c3e506b1531617994c38c1a105aa60c633145147b61af91eca97f18cc61c54bd8a6e14f45965213a4262d6aa5dc61516ed1d76172875d02f933e667c817ca9734a248e154b788ba05f2a5ac499014605f2a59c4932963185488947ff8ffe0b8aa56d0510b051ad609886b4a94f136c011532b859a4caa955c4f9037d499e22492668e4b116495546b58d6a1c929edc4930c2a4f3a905c25901824f6a8c5c2cd2315477e2bb8674a343017406b440385ea100c6755197a5ae02d2807c2ff00764b5c979804c94e729cc2d883db08de11c41cf843f0d4d3c4e2ba849b013e0f240be8ec38dd21bb43aa87d3241533e604c812a99d70eac8cb4b4386be477c1bc409b81362d0c5da4c75889a50a25a1d00f23422edc04dccf901360b445a18c75232227aa63ac2d11d86262c3198c7514ba05941718ec11e2643fc39882a108be43748a78eb6813746845a1809b19d5520629e86489687468467c809b201e52046728989089a50a43c18b430e72523612982e8a903026c8d08cf90c2e403c76b86291dae339422694290ef61e0c996941116861e2439c8e930c92078c174508585a24212a39c4932225331ea398cc70a7a2cfaa39c5390a6e2cd28d0c09b23422ea2a37c13b24c5462e32c918b0ced510e12c80c10de94fde1668ba2a06740cc17151a1a342026c30b948f27ed50a624684b8a7ef2a345de527b889a49ea916c61d291d475e242856706d133e667c91a181362fca3e0d1a10f8142be39c876c9d73185c17187330f123acc9fb846121a93ace21091d699f3185c974929c8fff3ae486a47fd942a096467c4657942a1cca32ac42f245918d620990af2249026e04d80c3858e3b0204dca8d01864ba404d8eb3092e18d44fd844d09721ddc8818427140518d654680c325d2026c759849702ca18d43ef8bb68c6b403c629457b892e19e42318376881b45cc0be414185e651ca04dca8d1d66125c30b93cf0186510c22684b9202a1ddc3bc877b08ce195c32a8ed7130643ec3c486750c9615ec2178635030a026c4f6413d87ca17fa04dc0bf089a12e43c1873905d2091c3bc90dd24c605f40a0813d0132027c04d837306ea3b24762840b081a1454a148d89024a01443fe87ff000d510e7599443151a030c9749458a8cf3ac46c481e11d25489e060835f244e05f2a2ac9af04a623e2a21c61728aa0b8c75cc73308425202759ceb313d646441688a8d18393ace06192e9181d33d60b2845105c643543988733085e43743c4864b28ce05ea50ac537089e1e248f8842b2275168e210946e818728542d180c30c520b1c5d68ccf8c2e3afa50ac0c30b4631cc62682cd02d20b1c52a8499294e523c75c8731051643748a78eb291a30b1c75f45a3818618a416385a30c2a3afa2d1c0c3176a112430e948d25922852061c0c3288633d460340c399ea030c2d194b0919f095417445a38c5233bc061ccf50186333c46888cf189a295422785a3295712640b2863305a23c4ca3782e321fe184c30d814f02a21cbc39887330cba440c86e87890d3e05ec0be864d0a3a0504a5652ab87ce132a67ac629255618a4a558cf4a95b026c00354ab976a4b26224861d295533d69648a008187030ca568cf52963403c5468c4ea01f18cc1688cfb8ca643fa67ac0c30c5233be30b8ed6818752b467a8c4d14aa126406185a3951a33ea061c165119e234431982d11e264fac17190ff0c26186c0a781510e5e1cc432e9103201e4f7486e869f19de05ec2d180c30282001aa57c2d1176d52b6a568615253952b631494a91dad52ae0b28d92a887122c22684b90eee440c21386291dae2a34a2154a98c3a2ed2a53cc73294b0b3417154a385960b9a763c36f1d8d528691d8c9c80df0d7c12a806e966f14dc59b544d8a7214dc5924403a89a100aa4fc2f5080540d61689034a93b32243178b2c880711242488402a93738246d680e31c714f9e29e93f0a06b18cc9f384212069438632190e08ed303041af8768a177087c85d549984a62c22a4bc641292b0b5c908549383c61922a48c51106051d36227874ca42709940974f979faa0e7a789c2d10c664fac171842124261cca73acf971cea09fc789548f82d20b34a46842121a95236166816905c64354a408732a9170f6c81e547d8c1a1922807c63322064f74807869ea8eb0f048cf51d988ae0f542615131a0b651d4183476983164764a3e474d88061da480f874d0f6e44c2a44c5390c9140d681a864aa90f0af4a42c56f06d1520e12c82e8a0270ec4809442785a24622211c0c106be125c2548169059a19640c484230de2109c3b854818f12475aa3fc7a90bbd51f61d88386a46b0f0c1af9234a8f7185c30a8baca15313542dd4cf98e660ba262bc4512151)) (q (ReplayFast.packedGroup 6 0x2c841fb8455265a2f84174844100e6017c89143318c820b5c908859f0f4a1df43d6877b0dca1e243bc90dd0eee260c24783230aa205942278d2b0c9a10bc2158185017e2c7c59083cb0bba0cc4032912296432c649648b46963f1e24227864d085619042578323094211549968be1088247c418e83cb07662d1257fc06f167a2c54097832f15fe2c7c69f8b2302ca113c32a85371642262c5a94b23859a2c8a58fc165089e2d2c58f85371669331e09d9118967b2cf4197913f025e2c225d3c26525292cf60978b15167a2a348cc8b1097370b441714b51882645ec8924b3d865e44fc0978b0915ff2c54097806f089e4cac57f4b35859a195258ac12f135d1d96187932f0eee1d648fc412f80de0c8c29e891100de113c29e876502ca04bc32a493d8eee1dec4c18789127a061a097cb1505a20cbc89f812f18220ea43b2816500de14f4227848f0f4a1ddc3bc877b0f06260c86e87890dca1ce4326842f0856061419880bf00ca535258ac2d1065e44fc0978c110eca0594037853d089e123c3d287770ef21dec3c1898321ba1e2439c864d085e061405f82e9048e33e23b2c06f0eca04bc29e89ed201e4fc23b2c32f025e1d9403748498c860c7c0e88d3508811d9689f89e529c214f4227876513d9211e90b87368cab0b8c86a86550e651d9631987470c9a117c90c47478c6643022d1c2cd05a2285a097c12f00de0cbc0b286610a7a3b3c5cd86410d520b2c14885a31d35191602381c08c5f1874317412f951a0cbc69f866100de14f419186450c8204bc5088a0f04aa0f2c3a3932f0b3e1e0c357873929451d1e1e59493265d1bbe36f81be8c8b19847678b9b0a9e49742868e93058a09943208eb10d5207541488e9a8b47113c191853d1d9e1bbc2a781d50a1a3a4a097d00f0e8d01be097832f00de127c53d8ba680df0cbc097849f14f601bc03a8157285501be197812f1a7e44fc24f8a7b08b213141d483dd00de05940b0813b0eca168c59e86448b47211c4248b35162a168ca55464585a240d49f88645198e126467a4b3d84aa2f923b2cb3b1992335424c82550ec901be51b89b714623634515806f145904bea5c812f167a2794746832f173a128474c81c700f20fdc22d8161027651645a88d29052243666c48e9303ae3a6a5a8d4db16a13a3660092c9175d04bea5c8b3d025e116c03c946f02c1361e86c82e2825f116c03c8161027604bc6c386331d194366226912c9d1b275c86c89e29b0f1134a148a0314ae1de4244861d23c904bea708d8705ce403ca70832f173a4cb40e38357135e01e49eb83f708b634a40978291052634d48474d87889a1cbc39b9103223e12e422f848b2386290a097c247049204bc4e3880b27b134a66948e8d1b0d538616889eca9ab448c174500f935e09544f34e9988b6052c8074e8d9d1a429c0eb8e98a97352e45f154cd97324492a5ccb3d13ba53348c8512d8e5e1cdc672d103223e52e25f0c64105ae31b490884af0cce0fdc2508455276e1104845852b06420e5c2424b3d951a2cf25d3cbe113ba4b245d34c6d836606bc14b4b3da25a53546368b3d29be0b3422d807902c204ec4c582e30e62437488c849919c9537e4c58a5e967b44b4a6a8c6d059a05a422d8079065e058409d94df05c61cbc398898321ba062488c8177017e126404c812707ca3384a2d8b3ca9bf19844fd89bd291e516c306861d14b2293c2508ec10d1653762c882c498db31b450754db85c618cc87f944b8e6243748d44c6d82ca116c03c81610276512c39890dd02f61264636544ba8960b8aa6ad4d52259536616681690fae5292a6ad4d5059a05a422680792656275ca4794a521aa183439787330e6e1f5c21789830e521e2488f845f0c9a062413a829d0a6a02fc1d4827306aa04b4093907124e608b416254d78fae0b8aa6ac45b00f2058409d926313b1534e12a853927e1524ea49877ca25b2eec5f182cd02d2113499589f3291e5294306861d0e5e1f5c5178729090e117c22a9121053a41c489654cfa63e1772a49c7ad292544fe24f913ea99b0b445f454cb8c1a315aa64c6210c1553160ed9364a93b260c87c54938a7209542ee5477836606c415b54298f4a3fd452b516b85221aa2891c24722450cbe19794c899df123c0b2807917320582392c09924250cbe04d8bcd0e4a026c197832328ee18549e8949c865f0cbc3928cef013651dc8b592ad1912323459285750c6614e4a14516b8892185422c84970c82524c53d83e300f211b4238847302c22e5409d916b203e1d9c3db87cd0c9214d41aa8049029a04d4a5f9151298a319c29c8b1ca98b190416b9211052e43dc16054bf944614e44da54938c2a322450c8b251852469c8af9488a8ef1c94677809b19522ca429c8cad185e19243db90fb27c91c96392832ea853112430a864728ee1eda677d2e9065f0cbc04d8629195a3b5a327d3d700450cbe04d8cef065e524c061864f192630c42ba86171da64b9c76b464f81361134a14877b0f122a343278539297d5306288850f2241524e19794ce927704ec903432f99de126c0b2809b065e324c6188617265a2cac49d8a8d196e3b0476b90d1059250443e682651d261e24a498eb092772cac618861709360b1c6328ebf0cb245c4a0894cd0f9a3a2c5ad878904ca19240f18ea8865f33bc04d844d28521dec3c4832f0c9e) (ReplayFast.packedGroup 6 0xe348a586a0830b0d7c1d880c10932027c0b2818512761bc437987530db648928fcc19d032d47de006800b054e08740fd84e704f9400e27e83752005479601384f306ea477e19482f6a3b7088498c51cd84b2464e8c9926ea1df107c87751a18aca42928cccb5f16d64a9c9568b670b32476c49b5175891e12e28afcb5f0aea170c3399424a25b05a41668188a17f0b448818983217d03e612980f8a253123425d4279833e4f220b8c17104f1182e31e860a880b111c202481d81fa2072893c56f2549448e1d7923aa22b125499840b387ee02ca80cc4a12479400e01890188fbf12343ef4333888e0cca0d4c1a9200544460b491031306197c9de50e58c3e31c286bc2d10b423a32860c0c117f9408604791a092770304a6883888d5f03041dd902109760b2c3bb86af13061d642cf893aa17f06240c58467085140861dd84bb1a521dda807cd290e5d3cf693087309e3742fc3974e8d9306440c34e869f08ce4ee2251c2d10e5e1cdc2519103223e4a242144def8a7644a26e1c2111bdd366630f91de9b1b194c33c43858d3e10ac1c24d358032007c17780d7074134a63ac89830182062c0c4842d22e9212e226884a81970f6406545478a8e34a2695c48d22e134a62a284ee99df0fe49294ce587a209d2648c96d0776320a5cbcc9112da0f4464440178cc21a9c2d885ad095e0fdc22a8b970882005c1904cb79dea3c9c1058df699530f341d9897099230f341e58974990b0fec315427984f204e261cc5771f6d2f86126825315f12c8e1dd80c10eb2260c233846323f52c7e1b08006927724ec1dd91f694f70944a19493d84a2366249dc42d071521261af862f818247ea2c6c119022e17fa197c61d234e457c32441799b863c6c0eb8f3c815f2c8c3ec406f80de0cbc49d8179089e02bc649849f08b234fc89f84c5193632541d483dd0c66323c18785a127f248ba057c179015e01bc197858d1092127c22c8d3f098a0ea41ee893d0c5e1d6ca508cae8c5f32a43178b2c927b30e449e8c32909305e4057893b00de30c46588ca70eb718749e8458d927601bc197913f17a505e6037832f02f2127c53d40af865e01bc49d845509422c7c0578c931a7e44fc2ce8c9b192a0ea41ee8633142a323c3ad87db239902be19784a108aa4cb458f832316a204ec037893b17c202bc2c6859d07520f745ed8bd524762f3a2c6c3230aa2113c22a84a107ee226c44c8b2b144232dc658853d02ca0f0491d8a15286e358c64f86e718ca32140c086670d1e1a445ad8621285a3fe418dc31b088102be5f0832f094211549968b1f06462d440a4813b089e01bc49d83f7227e226c44c8b2b144232dc29e81650c6650dc57f8c650f6e199c86e8c850b1a071c18391210c4206045ad82650b224a5411e80af27b207cc8ae884909dd3216161818116b52f86197806f127634fc5e94b1f865e01bc250817914f729ec5e5493da47630b249dc93b096605e4037893d163e324450d8b7da0423fd258fc06f096605e449d893d280e2f4249ec44d185630bc1df848b05ea12dc3bd87890dca2c4c29e912692770cbc2598179089a01bc49e893b19362c9c50d86330a7a123c5be493b891601bc2598179065e128422a893d163e18cc1df844d096e1dec3c4877921ba1284326927b0a7a183449d89b4963f113424583bf096e1dec3c48b330a7a19342158be095ff14f4326493d894211541fb844d095e19049db8441061a2c7c5f088911436059424784b9127a1dec1658aff0c7e0f2c64a4be1889a0efc24584b715fe1dea58fc66108aa128419185370a7a211459691152479149e292854a82f301bc5e9852717c2116c226806f02f2286c24784b90ef24374677417980f2116c0b0813b089a01bc2458179243a122c2268a29297e288c31983c524f105e6245807908b6058409d844d00de2c7c25c877921ba05e404c80a324252f860378c8d0c6601bc6408c29089a0cbc67286331902122c22684a108aa286425c87790ef643743c4864b0c1a24ee49d91248a4f2f84037852700f22f2a293c527190933d622684890c3a4a0ca444c8580de2f32293c527091601bc67a8c8508b6058409d848b089a01bc69483c5096e1de486e9207078a116c0b0813b00de34ac8b389f09a5701bc50f4d299866288c9328ca8990b11346148b251912321459a861d19f312dc86b948899eb11540b0813b09161134037921d13b53396642927d028a2862293c06f19ca2f44197806f15122f2c22d81610276149c1d691671749149e22d844d00de30b430e85270eda1bb46778a1c99cb0cbc0c193d708aa12841fb8661095e190454693b70d4e1aa454485a90516335400e8175254533563309303172e3326872911097c301bc5e94b478b422872544c661151118fe33093030c7d2d163069248967b449420c845320b518fe31f86a8966b0f2c1e28c8096471cac14f4b21875a329258fc06f13b52c6674981d51d352c5687f944b05c52bfe22a91f086630f2c1984911879609d2426c64b10971ed467287be86631ddc997412f8e5a1c32037c331167a2c54097806f089e213429b884a909b01bc1918b3d1221212e426884b16322d4ca558b3e86630cc4097832f1a7e2c22198caff00de0c8c59e8551162a04bc19783311d9e14dc8cc8b52866312bc3d287830e721de486e848f02ca0c8c32083310a6e)))) (q (q (q (ReplayFast.packedGroup 6 0x70483c81c3008e00f46ee850d1c9e36041ba8ea3006a1cf4382872129f23a9458b81df1d2a0a349cc8e9c806b00d484a5135a9ea3a14322c04b03fe44d20ddd4f51d0a07fc0dd84431d4506eea7a8e8503fe19140dd8d8129ea3a140ff90491d420ca4727930d1bba0dd48f2873d0e0a4c447528c3b29f30a0c74e828d034e3a520ddd4f51d0a07fc0dd535783b2147c02a935684ef04c413b54f78cce1a2aa7ac2091d4d53ce0ff9310a10717bc84154bf86e203c44be530783fe4c1aa5bc517297d1b5e0ff86448dab37a475882031d4d18be0ff80b881ef03040b2809d049a03dc36a86d70c5e4374a5b54f1834201ba746c19f22011bce1688e8c87131bdc3f086f3229203042d08388a1f3115c1ea9259241910a63ec86f10cbe10a487c52418a0a0be492081a4a953017406d5413a8261012a4ed1ef09064782a3dc2d1222244ba22ec44d0766117497d875922921ddc3ee84b708be470a934c3bb24751176226863308c6117493446dd8dba03daa39c165127e0b94217872f0e62440c86e91a90d35504e3b1875919d52e2e5c58678a33b11948ce53b5802602d2981c2c30d1d404e24c809f20254abe25084848fbf05943ef5173a2e61eba91cc98324714a4e0b7819b03291e863d085a6a5230594168817d0dc6260c8819239085e460a234d30309750fd632c83f50c2a11a43e89472a44f059404f83b1244d477e42486e29dc315a41b445278a1a149a5f2c51728692f7e27b91de839f14842ae81ce89a31c1438781cd09a21bfa49dc93b07820eac5fd493b97ca0ebc5ef417992763b840ef8178927706d40f28178870f0d7c49d8386a33314f43199278a30f1644a754ef98c663be28afc4930c2a4562872c65321a6470a785d2e902aa315a77cc61d230d2e3e29c8b8e9dd7439463e4d838ab60204055905d03d92ac65748ab099f706cc0d882c099ef0fec13e432d86ee17141964cad84b225425b4cae9155d2ac65b48ab08123024406d4ae9995a2bd430f8ae8995b185c30e8aea98ab377c0718d829897413c0554b6b8652029a5b4c61515552d9e25793b4931b082c7754961931a25844a54b65995a32fc655861f18692d8e6258d0118aa187c67b4b5fa8f652a460349618c2a25825acc6330f792d5e5b28937938e10545af8b6d126e06745408b69138e2d6c5b5849b151a2d64166918d16ad2d7e5af8b6896c30b440b2865321fe10bc86a4b5f926e2d6c0ce8a8105a218cc5af8cfb16d52d7e20a89c696bb027c6ea493796d22d9c22c84c708b241645b5849d16c6185422489c716be53848cc83a907b60f9c5ae8b61255e24da5b3cb67269a127c8af8b6a9ddb3bb494992911e913bb677c8f0b040a3bb29d8c0232116504a199c3c305ea0cca039c07300f248da5c0c1651702466c210949d0dc5466e24a919aa6ef0674a705217831e4ec28fcc15d088142760149377213a3fba8e4c2270375450627f82132681437e0ce93be88571d64881910f08561a62865c13b21bd161e2c385e52235400632c90009ba311348a04847908e0b926d1c41f242d0e4e0ce84590956190416d91ef1ba247e4865847d098a11041c98da2a35f01840e947d7889a46bc9e044a38e5e128c3eb9103083e4722a77cfb71e1a08247ac54eda2a6446aa75c66705861a42a74c2d11d1a44ba980c03b16a11dce1d69301234a1dda175c2eb0ee5097612e871d0d624da2844d0890dfd539ea0c8419224a114c8f4537b8ab64deaa72c36f064e0bdaa71c3430605538622c84caa9ab154428486070a961494229862aa9a307fc2cb43d38b8e0e0c1e954cb8be60cec2a84e9184fe0a0c74854bf844e070aa5cc081294f156c0f75433869250ca9cfc22f273d5286009800b00f5524e2e49392a8df171c9c954598262051a300c34b0aa106ae30081aaa65300ac994806a837b13e40de470d8e1a1c5c0e7c1cf000a07b2a25d2fd19ba0d4a355c6ab09060662a19c50b0a9d50b60d0934c82d705ac0c948498eb2260c0b288489687126462b8f1f02760bcc5a18176a853066c0668192a84b082484c53fb83ae078479853f99cae09fc75b4e739e1a39cc13f8f94a7a336ec1948faaa79314243134257a792094c12b8bd4a793253c12a8948a77b005400d80da9303175c1958980a66317342e98fe8826704cc0ba5329a74a069293cc44d24f14c5e86e8779097546d622691b4a6074c5c07b50e3a1c6315a952cb0904922d92951c1ad294e071a944c03d250714340e3527d87fa0fdc0a646818d121a02937c45502964fea393c497013e1c9c6e7517989424c0c8bc868aa4c3014401380e300d54976279851f065617442a0525389ee069c17b873f0e0d48f604781fca40b469c0a2876d0dda05da6e1d2051b850ce619c81988adb019c1e18dc483f715b40fd523ba45e441688293c09e37194c1688165127e0b942178f1aa45f113413a521d8936437487d8b8d243a444a912c6e30f8e2e348a8921d8276532a90cc39f07460c7406b521383c64d02908c07f015148169029329041a3852902c213041e380a6e1cf0b1b864ca28fdd0c5246d445e3309116a39715b40fb462f8eb2260c31751b389160f1c25d51a5894a122c902493ba3664692316c4a10cc21a2a1c5c3f707f618b21c4c38b071210ac8e5427981a209e40cf86a188e6064a1c6c18b031210b4217846508ce) (ReplayFast.packedGroup 6 0x22fa357c81f1056114c1dc923b276e20d220dc3bb10b6067c4308489083620ac3f183b90fae12ec41a877921f652c441886610c82218424486af100a4bc48f0441b89120fe417781670f4a1f5c3bc90dd02fa20bc20d8800905f0fe4177809f08362fd232cc3f905de23c420dc45b16cd0eee0cf885b10c2106c466865911b6122441783bb11ce0ee425d87772206540447787f988b64eda1ddc167083623346c587f907763f0404f88bc8cb3218442d819f0cb221044734659905e059c008801f1b161f543fc88eb117a345c32c8d0a908320bc0b385c31b421fe4453819d24162102453c5c31b421fe44178011003e22f43b2c0b52289106e20d876511b5221624d8b8d0f6b1bb43e991128ecb127414c8fd3236254243ea87f911de239c12c86ab8cbe0b3c2d08eba8837114c41781670d5623ac32c88bd234a0eb420d91290e4e1de43fc90fb1b164aa447346ab85da20bc24784a1082604ec88c86e321ba440c3bc950f11de12e432f82cf083e1a6a0cfc6ab033e229c44284a1115a1d9446d88af08960bb422a882f0826123c09d874f12211d96430885b0d56067c4538885115a12841768455224218343b283b90f6a192429b950f247622ca3dac7b50f7e440c88f93c10f4a543c41a4765910a1aac0cf94471156543c3b248ad8942239c46b82ed08aa20ac20981670f4a123c8654885833e1aac43888b1115a235c46588bb280e2212458c19f0d56230c1f48871288e217417685371f8a217c17a886291530304720476589d2138c46b886111ca16dc2d08fe4865b0ee4928877b0dca1de43a9848908960c3c1af82f5065a1d92453c6ab033e21a443088a711b622bc47583b925d61de487d92a91179229e4548167288e21841f488c31abe3f5c45585371162229c32c91a49153511c411932311520fa47eb419f9086067a1c6c659094a0d7c1c6484387f20bbc22c8b66833f1aac434887110b621840cf898b0fdf541c42182cd288653c4400419f90b613a435584e30b6e511c43082ed0fde22cc1da85371fae3f2c1f6819f25d249c23f7c5a10fde067c76a47ef8b424b5416787ef04b24f7a675cf271c52081c7b3483b90e201bc41c46ab90b62184355883b19d62032725c0c11c95345e45e87f911d6108c42043f589220d7c1fa407185da40f47e382f5103d00869e087d921f60bb40088021003e00649e6849721a2518c0384ceb8ee6059c008801f265633ac45e87f909324ecc47592270cb2345a675d32b0022007c05a885f27663f4c24c835f02ce1294a89809f08221b8c3748ceb0eaa234ca8ac2f52025544e4a583f50ff54ece14c9508a6574cac9d9898b11814ece3f3849902ce104491386e30dd2440c3aa93c12026210c93884511fa6067482c532b8022007c0b388bd0ff223bc24c92270cbe345e4208d0b833a342a41dc6ab10c2205c3b987ef02ce1294008801f114e02d41af84990822027c91386e3107633ac8d688b099d7196468b876e8ee70f9c6f346ab90ba216c43088670896217c40681670ee621e422594150eee1d649d980bf19d6167c355883908964caa3b9d4150eee440c32f82cf0d3610943b955119eb23ddc1028fb6aa1f0fe4177845516cd543622a950b8942104a946c67b251a3c7a355c2db0d551dfe33b90fb0efd5426257849f0cc246b474251b7888a46daa83c16902ce2012a82c4830d15540e054905d2721342e07084a506be1264208809f016a1b8c685876eaa030b3ca7f51a5875a46943bb9128a9ff197c2d0869ca9fb4374a7dc73105c5411e33384b102de33ba7e9c49d1fa53b8e23d8477088133ce2ab84ff0b02411c9a44ce988e63b8a57bcaf719d22e0c67954f9859a31eaa7ac4a12241501608c80b8a7fb028c04e8988a733163ca025355893e130a396c5090a951c5e3968716a6a7085c13446d38aae1b4a98ac7cd0f12499a988c6e308214bbe01880aaa53f10445f64d7181ca35c2929c9dd13be0bd44f151fb8eaa0de28efd11f225145fe2278b70a26b064c2408a86a25f122c9fe50d5870a44ba869c26d1c11433e17a8f7ca153159c2e05095872216f2840c3e70b393a2e74591b2a02f027c8d9901702ed10b61de9080870b440c3ac85a1077a0e121c3c16521a906160608259030a10b41c3508185a20e22215c3af0aea194c6c685a108561f1a1c6d29f25510e262d0838901820e3275dd0d30d393a960b291df22fd3a8e16d941a9d430f746f34e9f8abe42a48f94e9da5e64a2a74ad08123f5061e0b29207219e061a745d01708210ae615c82c097bf00ac5ef4e8780920c12742c01f004205d46774e4f87ae4832199c06709220cca6f3c1a129c12e0e24c922696ff128433092ee96f30f8481e43b396f20ecc5c14b7996fe0eb45bc4de3a0d21a2a6efc55f2629377690c80dc9bb70e842e041bb8a1647a20d3c1a70376082ca7a81ff1bb63a2c8248eba9bb73a4c83c90491bc5360614a8440839b147c2a0935303991b4e2e385210706031c2d3872d0da5069e0dd820b29ea07fc76081a71d26110c83c8de6962f1e142d3472188aa44820d3cec10376082c10294f5034e3a1c83c8dde834f3b040dd8721041607fc83c81c12392070c0048d7109aa074c6ed81df034d1c86a7a8e92834f147c194802b09fa494c0d3857926a906ee74f91351d4206eca7a8e8503fe53cc75284fd0646)) (q (ReplayFast.packedGroup 6 0x136c43883f910c620ec9aa84570ec920ee43883f910c60cc4434802109c6136c1ea876590ba152429b82f50ec90fe619883f908a24eda3b2c2ed1f951656438886910ea15d426d84e90b2a0cc40108011003e138c40688b907ba0f543f380b510ba152404f85371c490fe6198889310be1f9c00c801f112e035c008819d0eca2032198c86900420bc427482ef09c6219c45e885b07f216e444b8879073e02fc06883d91072217485f833087f3008445e83f901a220e405f886710d22034438883b0f4a46d4086877b085e0d5c3c4913b10b90fe645e88bf05de0fe45b3815d107522fe0cd82db032d22f643488670fce216c406848f239922ee3c18739290522e6438886900420bbc178839f09c6136c99a885f117236842a4903f10b922e642f880d0022007c3f380b50792027c71048b786520be245ac08502060e54a5448b38bd64aea251c2d1094522c607a89808e4f0f1c3934805806e2012457c49b1b1922b601b9240915713f4a7248a989fe5092453c20d2425228e24591b68353082c0d4489f840a4dea13bc28304ed227608192fc8a0303f4a2040358a0200d244dc603279120ae24f9274903f0bc4415466f8cde207a04dc6730135225e77d802091273b94010488f84523452443c0952909220e797802090c3493c010484f889e47c2421c455203121062278afe906b0f2449e4831879229ea417c491234506a62ad81a8905734d401048238896244240fc63d2991206e24f92b6902f1274a384813813e125c86e90fb082205dc233813b21c5202699680c88c1719bc30548058a0a4b0c0d248019fc63c9c0f28dca8393001400181c91fdd1fe6022924325b648aa3f4c4ff1fdd1f7e357929922811abe017837301ce02a209bc2a9026e412a312c27f05063caa2dbd23f1f250fd67bc8e5e849313fc9a4419f9d5e067c2e485cd1d95067e75685c51d5506167118fdb04263c7206ccad115921854567407189b22e82010c4db09c613b4274807110e60fd440680d90042216c3ef880481ef09243a540d990e20fd4038880d01b2226c470819f11ca0b4475c888281b3218443883f500e220340c184ed003e136c00c8fd30c4a53c406c80f7113e225c3f686151c9503dea788fd301ee252c96487e881ef53c47e9845901ee126c91388b70c2a4edc8758bf481ef0304008801f016a2d7445f407190b6061401083f510c216dc03886af0dee0ea43f1893701ee1f9a3f1c49f230d1bde22c93548d5f16dc0c4c49f285901c63ea881b102e0eac0c487e307ce01c20c4c6af02c6030491a875f0dee062454682d1106916de43883f50b6e219c17687f9110e20d45be926311aa04eca8647f985a2361a2dbca8d004106160108a8d0309067ea878883259223220c2c1850ff2235c24f819f285a0ed622c83ed26a9067e41588d707ea060c4308011003e00646d0819f117602d406c80c116b9061627484e30b6e20243fc802107ea21c443088130b42239441a83b50752207c6d088c1030a200240fc3f5030621c4430801f0032511c459853729e2036440080c11c890ed6430887107ea00843fc880909d2138c2db88130b4223941ab944711660ed429b94f107ea060c430801f0032036445488009027204c4728835103e36841ab88c110020ea40c2481fa88e4b54459481385a2219c7e186af054a3ee2404c7f9004221c443084e909c6227444d8a8d114616dc2d0889d1012223ca2392d49013204c008801f1b42224c05a87ed013e38aa3fcc7f90042201654688788ff30fd4438844d10c21fe41dc82750eee435c42d47f98d2e227441587a50eee371c37947f7892a051477c47f5880237621fac83900421fcc00f801907e91fce0cd91008fdf128482347a78c2a18cc98a87ae8d5f12ac17883f9093e22d21c4c3bd071119660b28188894b125c215441d90d2362c42e441b8bc6388c0728f848043008442b43f581b643a21ddc13b202d0d5e22d82ed05de51241a8419f8fee368446b40218776067c42d886100420d5a1c2c13b2a1500861fc82ef08b6362c5b3838507ea208c41a87d51062008440d43f582ce262c6c58385094a23943ea8fd311e22fd41fa88d4870b0e1424787d71002213c129874a870b1f8c934883486af067c1ab83bb033e216c430841b0d5e0e140b386590fea115c9db84a51002197c9e0841d0fe5196632c88d704b24f843fc88e48cb319644c5884311d1196622b838502ce11248bb87a704b24f8400884e9003e136c32c87ef276e2fd23d3c25927c20a64a848886870b208c3f1882b09d2136c40d87a7070a20c42ca861522650e161de829907091e9e1de83ff053213b426d8625070b542441a82cf070a16843d38b8f10111abe20d885b10c21abc40f88230fc60bb478f882b09da136c31382590532542441a82cf21a91abe1dd885b10c20044274801f09b6059c357894b119609649f088d5116e126404f87ef0eba234c3fdc2cb22d91fbe24d867302ce027c2ba838d016a165468946af88362184008801f0d5e3f4c46b87f5077a0fbc45c80b5013e388a357c19f10b6106c1dd886108a6262c9db88e911ca46b43f7441b8776067c42d886105da106c35787a5091e1de486e911902761fec40284532a1520163d287830e72252ca4188ca8ff7123c3d2877921ba446409d90fb10c6059c1768453082e18348a887fb0822) (ReplayFast.packedGroup 6 0x2eb20d5c1ab08f6275a0d5c47b1766235c24d88bf08f6194426390dd0e5643ec80094b10cee44646e78131005a1ad40d544c7917e11ec3bc87a50e621bc45488baf0cb253c417284c7128a29cc0608baa91af19b423d8ba2917f19b423d93f7152118d683585130475131e4a28259176111ee26386610cda0b1c23d83ff0c3e236a23dc635117e11ec26386610cda19a4328847102aa0b8c466872f0e6231c4529872921ba43ec0b3829d0936453c8a84635917e11ec26386610cd219442388eb90c2e0b8c39890fb22de124c24d815502ba18d446b48b991723cd246ad15d02c111ee26386610cda0b1c334847108f6055446a88cd11b718a47dd48d79346294c0ce9015149d235630f86170cd205543308471119a301223dc4c70cda11ec46a809b1789235623d848323de131c33689990936120c8f7866d0ca211c4560916f0fa2447c3d2934d157911ee24191ef0cc219b4163866908e20b3423d942f119a18a45748ebe919b115431a447b859a120c8f786410596198433682c708f611c42578297119a3afc469c62908aa429a466c60d15d249cc22a9071224123060aa8194917b06740ca46099e7a520a263c66d0cc22f1c45e860902ca230412386610cd211c416682df0e6243748cd8c19180e46444658455098e303a304c6090cc22a8a465c15d1187055431a48c18c1222f433088c102ba055455186690cc211c460c92c911952306257847b0cc219b416388bd11821984461866908e23aa474b88cd02ae36140ed8b0e919b394c0a288cb8c6a301a461c15f08aa05647548d851ca63a5c0a281db16912306760815d214d182616d84830332230445f88bd03361904330847b095e057485382970c124ef45ca88c30f061ce417489531193094c58748c3891e1e9425c844b19ad0a6e14d8f94918322fc330819d181d22fe3368661018522f633089ea9173079476e487984a6243243ac3fd19ed1f3e2ba87cf255121ce16893b9230521a62e488ae90cf197c16782e321fe368c39b486393660b3c4e2485f8a16538a42ed4ad0159216e072873a90af17242ab83750b05214e0ee936090770fdc21c843120ca524401f83588e4720ec37c42778e4609da41dc70f272120e682e80a8903f00fc832480d89f2076428f85408f73048408a823e8f33179c95d476180a203a40354041808249f21c5c685071510ce218843287a703ac1e9405581ce01521e9c36f07a504be2909369025e169a37acf751c06082c7a446a58d4a083410882031de11a963528df3040237fa352c205041e37aa276d05b17ca44821c5c50f0715007e1e18fa68033006400f80d6803b063c0859217003a068c1ed826e888f3fe4a75439d888e455a00ec01d031e042c90b84ad034613b422c84c308de11c435286a7073a47e2352c43f0d4a0e7a1ccc46f073d03e607c8e1f1f8e0dcc7e64333864e52fa0a6c4ad08720e6424240f981f23f6c1b88e2881f30dbc1ba8e22803b063c08581a3207a063c14982dd0216207c07c9217095a057437b84c304ce09bc314846d08de182c8fc933300be0e7406b85f5003a4e6207cd2170216091c0c782cb017e14d43cc85f30bd220340a681a314e640f487c833305be1cc439a901f0db61d8437a8b1b187a310c4af83c301f11d866268aab13f23c6c62746f5889240dc37a8c5d07f230fa199c535162630bc6158b6512ae0ccc61446f5a06e2fd20c5d3ef05b905360c7810b242e1e642f985e90bde203441c883b27ea4a0c2e185350ec2091c16580bf0346053422c8a7321f2130c16e830508de0a6490c8085011e0a2c3dc8b6515d21bd416f81650e5e260c0c5842110a63ae481b8a6a90a7299c30f8a529077063c08587990be620343144839a07a068a406c6f703451f9e9508c988f731ee43f3827f1f323d3c7cf81a91c151f9e6eb8e651cee06a473f47b99de63c5c79281a91be91e66085826e8ec3005400d80d68da7142431546998d621e622cac6b70b0913b623d843b08da042c0c781a308b21a9c8b184c289b70c8c91542b38aba4d9483081ec85630acc158441d804e03c4035405580aa10721e9c8ab064e41343b083d2883b01fc36943318b2a219c43884db10ea113420e83a9091a12dc3bc90fb066221e4329916f10a50cc61988021083a0f5c42e84db10ea217c438859510ce11341d4848d096e1de480f83f92a1e218a26dc4db0662008420e83df0fce217c00882f105de007c40680b5013e13b443c85b122ca0e9c0c78de889db0084198841d10be0f5c42e859510ce21c442d84db075248ec42b87ef10c6501c42944db8b2a219c0108331083a217c24583df0fce0f5c42e82f105de007c00c883901ae0e9c3dc859f0b621ddc43c86f310b5107626d83310b2a219c2e1885f078e0efc20e87e689b70cc444188790b2a219c42d802105de0bc41cf859f074202fc27484ed09c6136c41d887310be122c438844d0c6612dc3bb9103217e4f0434c883910ae119c06887ef0fce20344318853028a1f1241dc331110621e42ca886700420bbc178839f0b3e21c4246844d250e1d222cac02106620f6c37b85948ecb1164261459580420cc4539887910e218cc17782f107b60e7c2cf84db10ea1d243ec87db203e1e242ca88630c2a1124323885f0a6a0fe492a885c8b2b0084a45833087f31854a4f433190be1654198886909c6))) (q (q (ReplayFast.packedGroup 6 0x235c215894b04b20e4c5708b7515350e4e1c98a9a8857235c22c81a10f9e41640d0842b255a09e459b85510b7a380c7f247cf8f9e09e454d47cf97da068469f84b3180e2c1c5fb8a9b04aa14e41d78e410f9e2efa46bd4f11296235c12c8c0905a23992570cbbf27c2302246bca8d11ae09640b2916d0596394a46bc8d7177d10ae5768bed09322bac6f3842b07ba2b82732c1651ca70b9439890dd253d392e0b282cd0eb93916066806291b32f4460087a50f061ce446c483582ce05f23d8c8350f6251a2720ce8d180138be4c58bbe9c4b4be411e4e218662032270dca9b1c2b2e0c5fb48d797da235c6034e0b9c1237540768e229c0f00249da4e0398122fdc2d08c029bff44449884dfd817238626fdc123022e388a1dbc47f09020aea0b6c0c1061e0edc0b64df9a21231d26fac1ab12812a2604e824d0eb92a1e75f8b5f180923b61048f8e91c71c3c80148d9919e2c1a457c1a31d81228676c88999a6e345a336d1df0fa10ce63bc917485b319b40b784b105b2477419c9008911b091411d94c12845222e16994fe91130aac276c887090910e697984ed28222cf20a6c459033a0582048c05f087212140a6809090a34a3c11d8af89067010c9414819877e4cba40acaf9025b36ec78681e51f6904ae70c8fb704163d6203ac12b01a2342c1ef819b0326120461e80751bea0f7c2408c3d00ea4b2c951812d02ae06cc7398850825b120461e83df024e04b47ea8265217901d603a932d024e4c147ea412b81a2342c1ef8833102a066c6fa8819025a00e4095483381a20f7c2d892e105b22a241634815833603441ef88150256206613293bf0589205604c8df90b3e034413c8193277e065c0b1848105962a1c444882d104220cc4078819102a18cc226865f225d222645088991112222c8c8888c91432284476919111c52266457889913162362457c65f115e4d743714df981a20f7c9e383a29beb034401193c7259533be01084ad19dd006e00d93049be73e4c79581e11b99332666494ec9be311540ab93009bd711546ebc3f725ae4282039c15f00e5373e1428f6c9b8f3b5c1428e5683533b4c6f48ea703523b126d1ce091e9a3df40d48f8e9b431fe41aa4d9d80a6147c95f4d8786d210ca15fc667057d342e1788d0a9abf11bc23980969a6b3ddc5c6cb8d1eb1345e7ac945f1eed0bbe17782f1073e00823cec0890f3a07ec3484d138cce472a66bc08919ad2e461cf8b87a38e49341d041c5a4ee07125bdc66309dd0e76248839c8cc7128433186210d1d0ece1d98b91170e0efc5bd4d0b85de30f40104cf782524d7c2fd4b8d8406386237ac6f5171a33dc1018e1499ef3d5c5c6c211040a37ea00dc01b1719335e01c80ba98bb135426b85c0989f0fdc9574c4d89c2190c9f44b1996323ac2621cf4d041e3d9a61fcef5171e3c0261ec3df074130c60a28495203a469a617c45517412fa61e082f506f52636352898c975b024c0c94ba18942412474e94f48833128420c4b9f9d3a448259fc48f167d2e3e10082051e4d2dde100820d1c012bfe5bb8f008f47157c2f087a2931b2bfc5c7821313192e3e6f682091bf12e3600680ba8e4702043919140971714942a74b779e9a081c7044b5d9f1e084c7044b49a2221b8a59fd21b02f924c60059308925f37dc78082031de922be247817c90e711ac23b868a8ee302749024639848e3d74107820d1c51156600d8b9e89a7134c49883c5125d134e1e883c7167d10963208424894f1284803442583561aa21b6c2d1230618dc31c84250ca6129c24d816521d63c6c43992910de243ec3b888af0ab213ec108836d09a521ce0b2887296370f642dd4465879215d4232437785e647f41bb4a85878e49440a2877921ba2a12587c16508212bfe3528efd1e96081c70347c98926194c31986150f92499a3abc09f0dd61d5c8e884108e8313f44af87410b092ba6247874f8e9e3fd20fbc1f9249a07dc0b984848fbf084c3ef443b88762ba4777820b1be12ba610982091bf910ee70d8f11040e3d6a19cc43b0671272620a89c8957b1284a2b4aab9e3e439c62b4a97828a466c202d01b080929ee02b8395021224f24c0c5c52725257e27e803105ed24f604780da92232fa41688a9691e313e40f28fee91df014c0eb806a91d713549d142b38102075c10382b291d3040496848e7840a03a444f8e2f04bd2386247931702ed1196232846717160df246dccdd1b75235e0b38f12881b059c24d840d22a10a6e14d8fa491971b8c2109238806f00dc05e48b9917236723dac5751961194674a8296898f50a485841ab8ca219840d584c711ae238446d88cb0cd219b423888cd08aa50bc3da48cb96ca232c61a8b771861232e4659195088a112465948cb994e460465547b588e219b433086690356131c46b88e1058e236c0b3849b119a04ec0bd90dd0ef2239c3da860d2242232c306907124e51ed626388d711c2198424d816708e219a4466813b0f6a05ea473cc3518ea30c246dc6610cda0b1c0d58471269a236c23886610cd2232a46dcb6511b5239624d84110aea027c76148e18cda06ac5dc401985de008443080190b620e9a46bc1ab13b522fe85382968d6b142c2849120898f06ac3308bd888f7003403d41ab8cc211ec5da81ab08f62eca0d5c483035647bc336847b0cc219a4238819d02aa23345d78ba32976) (ReplayFast.packedGroup 6 0x244a378c27b093606844a38465177909ee24e845109560fdc16b8641117e09ec46146958d6a511233cc0c9294a523c398860d21ba331c62b466ba43a0b34a7d45db893a11441c28bf48a934124946448383424202211c6b50a910e1604f83c90932520c3988737053f437414f436d8936059416890eb0ca6183462b813b21990a7e3ab91e302ed05c60a4817081930a7c60280c906da306c1c2848315410e161b68c1b0c820e1460c8bf1019211442118c130cd60b345e294970b3e19e42ed83c1075e2f9ca058bfc8bb715d424d85db0d2a1ea233cc36d18362fc406483851832108c573466b870a306424d8c1308ca2544064849d08a22b9c172873121ba1d4c87d8bb3236224ec33c4423893a11445468a73178a130c5fe83e708462542241c64105b6250475184830cd641b40cc436d870a03243788c19154221ac437849b02ca43ac3068c57027605ec371886906d91bc657780c8870b0a7c1c28c04883f0c840098174870b032442380c9235a1bc4064841f235a127c1c28ae710c2254422891b103424c040b048619c060b9439890dd15422c3c5f84385819246b434b849f291650b41c24847893e50b44a846f190e22a8460d886d17e22e545c18bfc883f0324228815520b10e164a88af71c062a840b290c10cb21bc486e841117e103266068847053e03241c28c7102ce2dca1c2c41f08aa03241c2441f92a2032614f8c05083e23540cd932d10ce218432082db18da0322433c847178a123c4338c1a91974b0446548d5908e31aa18dc4ad0c860c6a423cc0d11aa123c4238aaf1c062c3254bc27b117d235655088478fe6211c22a8c0d18de0e165f88a97202e2354179838498df1fcc4a84c03a5ae4bcc11f4aaf951a306a46ac48f18322abc4a8433986be0ce2465c19b17262352423c29f18091ca6320911b0b5a16a43308a8d16fe1a7ea6e91788b0f161c2f88882883f304c637841f181a306c2478ae71c060b942518aa0883f31bc6068c1b091e107c60188cb12a1107e3f9819b0e522b9c75882e5108e3b04134872f0e6e107c1179103223e3b4c34f85c7097531f612c947a972b19849f7864108aa037c1fb8b950b6a31e6310884298df2a346fa8c0d18d7123c5e294d91541316ea3293e2984f2d84603436da2060db25dfd027057213ba5d9c1a128c121a616888691e352dce4a58e8b17d92c3625182e286730eac8df4187a40e061c86e842106712bd69de8ffa95df06749744ac1836e37b2557d1b3202e3a2c54b87790276119c17990fb298619da54bc09f1fe646ca465c48f2325221688591b288cb027c2328f128ebb11cc0b194cc8d430b3c5df469d87ee5304835469b83b63cda34ad0dd0ea643ec33cd3e30c1a15d433c857b23520bcc82244458d42131214fcd01053e1a7434a816505a211143ae825917661a6c4658c7d18f21f546358a9718dd1116680869505a21a7414f84951766232c577844515111a5614f8695110a46b4557488595422dd414f46959a020a7c1ff86290d2a2b04163819d11092b06680829f16e60b2c5d988cb15e92abe6808aaf0d362b023aecd0105a2059434e849528f61d7404f8c6e888b03842228c0295eb2dd457a4729859e2f1234ec9511a021a741688165176653f48cd469d9a021ca434e8bb2910b3afc5d9869b1dd51ca614f81a108b24164394474f8b42504a394cd010fe61a565578af51c06232a222c7e318310a7e2228695053e1a7634d8bc4853f303434a8445053e309a34dc2cf028a1254a7e91188d2b1114442849519fa316c3a78c7e8c6f05ac03a4445981a11146c98bb2888b30343f98bb312a20514586429f9fea1de486e877722061ca4222849502ce197c1678835053e0a7488c869b0d3a211c040855d040607b409f86370d29380e1688aa09a03221460d4405923a246c051840499cf027c3ae4cd3877e467a5c4c09f08092e061298b1096ab0cc40114405880a05da3a7c1450e9d2a260b282d115112d06168947290d3194c37186ed10d12bbe168814528e52a265448936919f233c5884ad9888243148d74925859e2f02434d1030fa621a434e48cb892a187c877925a880f2e242034885951a2bbc22c81ab176622142e1877316aa127c9aa91ad07522494320916d28720b2c345860d1195249656c8924910b2ecc5a0888502ca466c86e873116aa45b460194a296ab2ecc4428a8d18322e045e2488595de22148d68aa0910b2ecc0a28a8d07fe221454683ff176618a41638aef033a4ac475f488596d22bd44428ac096832ecc5468aef07fe068469f8629058e3afc775816723361bb43e990dd0e621b9c3b3814507fe2bbc0d08d3f0c521dcc24a8b41152e2d545b18d0119a619d420483e31d8d2d564678b550c3e4f8a5a0cce7119e2d02577cbb3181a2bbc6c9d26515412bbe5d9814515de3034586d01717e12bbe4a88bb3033630347fa877921ba466c0b191ee95cf2c346094add930644b256cc49515de2b0456e8a730faa059c04f841115ce2b64374835f05ea47ea586c255161932b60ce913c980732b460948518f0221425fbc0571279162e88d858b22a52eb601c94a101692cde2df935f17592bb60ad8ec085e3005491b401985e20062465c1652336232c6c94ae184aa29b23e1c1450f852366a7e817a91af46ac23988bc8f9f1f8c49b442b98060e4e60288d917a2)) (q (ReplayFast.packedGroup 6 0xed40ce8b7511a10f3e4b0877316c50ed614f813301920e1424a91a7256a1d9c23387cd22de249c3b98af0870b252c3b9842a853f0324099829f0b860e4ca4190af234d0a7e0648133053e18cc4c591cf08560e143ea91ad15aa2aec3f1893727da1ccc3c4884114ed0e1609980c9053e18cc8e7898b0c520e140ce8b75058e333c6394385819218cc8e78ab115d61ebc3e9873905d2094c53b429f81920e1414f83b5089218749029195013e46b455b43b5876a0e1214fc38501920ed4902809d013e24dc14f8bf4876b04cc8d68a9a870b03240998629070a0b1c1da81450c3a39c40aa8ebe876b0e14163813301922fb404f83b515762ac42068aea876b04cc314819d150d0e160648385092a469c95a92050ece119c04f87cd17ea45bc6568ade870b04cc54d8133195a302214fc49f0fc60b6456d427b90ce31120dbcc2317063082099c1330cd60324099898b093a09ec8d8829f036e251a13dc0c9026609ec2e1829f036e262c1c28917156e2ad45d9912315710e16064813313161a5c0db849d033a49bca15813b29b60b2c4a3889310aa202213dc29f019204cc0db827b13162f0c24191ad122d0a7e0648133036e09ec228849d13160a7c1da838517790ed63ea849d23562afa14fc0c90266262c0db829f079e2eea14fc0c90266262c0db827b08a212741da948b098646b455c83a9156e2ad424c809f089e2d0c30692490f6e0a7c3df43b5819204cc4c581b7178504ce064827b076a059409987fb0ffe1834785413381920ed4a7881b7026625ac33c849912bd04ce2ed80c9093a0ed4a78827b02661f543f291d9129e114424e827b09860ea4330816507ee2d9c320830d28022fea099c0c9093a0ed4a78818304f611441fb87e50cc2130c0998b6727de0e441f647e581920ed4a78895517ea12641da81b70fca19e463d47e5876a2e0ca458bfe876b06dc13d8451093a0fdc1da87e523622bbc48b892902ce130c48e849916ce45b419a82cb082604ec46c47e5876a06dc13d8451093a12ac3f885c315de2a9433084c3285a3a143f28b9507d91fc61da827b093a2bbca168923026624a21dac451093a0ed41c28aef15310ed624e83b523b209ec1da87d5036e114424e8aef15ca2b6c55f8af30932027c86d88350dd21d5480982f302aa104a1dac27b076a522c577883f15e620f45ca43b581c209ec57783b5154a04ce33081328aa7154c55241b7836e19ac3f841b7836e2a340648aef0ffa53c44aa47fd951a2a920dbc1b7151a176a3f8c7f115de1274a1689128fe3114424e8aef036e0e1454c4757a3da19ea2a9c8370c7d06de2a9827b036e1f54546866b182d154e13d81b70faa25a20dbcaef01921fc43ab8a8d036e53c43fe41b795de09ec228849d155a248c0d084390aa2154c53c8ebd1d1e0b0c0db89368eaf260433580c9130218cc3f88aef04f62b5c56d844f078612644b382c3126e09349f687330e6a1cdc3c486db0eae193419480fa93031fc45468aef15e62fd40b2841121ba1cc4174825316a525a65778a9e8fe32bbc13d866708a212741fb84ab0906522c3f18843004224dc5d08deb1112027405187f1123a1ca433593fc9113199c70c8df70d0a38a410488891c01259e2a885531f691ff6491866b131d0f3e1e787fc92bf262445f89669013066c40445a787623a92290c5210b4d25460eb909c927f2ac45b4493b89e62602391c2090e450f4e01583d2916f13dc45b47a78f4e03223efc07f0fbd1abe10986ae9167043c459491b8b963ff23a5c74b019124569f080c891e3077c92e48498762212246ac02911e1230e1ba895e917f262c06448ab805622aa453c4f9114d220e96480c890e34644064486f808a4552436c7a5019116b62d685a90b620084277441b8bca106a11cc88325a5010602082388d5f01fc357486b924a3042409c4f926ad05e6032817888530b4c21446f1a4c60322232d4f115450db66bb8c5501d235c213dd2e9102619ac13d819d154509ee409836d033a09ec241891310260db40ce8465019218cc32990ff09361bc430b90d10fa61ce4174825314d9204e2328813183921a630388cc90cf2e0c624481384f6120c2328955102621865c082e8908f3fc48cb48138e6211944098bf48f53262c5e346f1a95e2a42099cb7914e6114424e84ab07ee2a345b393ef0b5a0c840048013285604cc8eb460981ca35ea232c27b16f229cc0aa849d08a212ac1fb8c57119a2d44911863b00120c848fc427b833a119413d86091a062bc4335c2d10192536c1718847070d182613d8465033a2a7c1b68c1684f7119460a846504f6067454f866b178511960ce86f108ca06844a98609093a11443d491d90bb610b41c28cde8f53067437884650342254c304903d0752059412c80c90f520b445a082e5127e211e09d87330842315c3c48b448f531ff466c4609893a11441c28ade88cb126c378819d03421ea4232860906da2fd2304c49b0342067437887a908ca126c0648bf51552194c30b86088ffb032424e84510ff91ea624e87a906da25523d4c49b01922454494861716e2434422787c71236440c8ec91d5123d1bc613d86f1033a06843d48259108e059c43082cd05ca1cc486e841117e521860ce86f11545211e378827b178d1ea64b489270cf212644c346f18de248743989483243a1cc40ce81a1294a) (q (ReplayFast.packedGroup 6 0x5940be80990de204ec06487830e720ba4123887105a2220c6048b1108aa128407b841316da41c41619294805b00640168a8d000e21c4168809b800e21b43c18739119e305a016ca8d0032001c064886d0f061ce4174824710e21dec3c4877921f6024406182d1183a026c30b81a30cea19242b88535162204f4a408910803300645468007019221b43c1873905d21de480f91a7005a1dec3c4844d0122053c21584a10cce2a9454f9249049e18349818a80829f00b4064800710da1de480f91a70ef61e2486e844d01222a9454d924908aa12843069125016604ec540817701462a62016c09115222a3400380c9089a02440168b71154500b60488aa480330244548400784ae006413982d102ca032431980c321fe0b8c9f58b150ffe117c32e865b0e5e1cc4210814f02a204ec30686f327ba437432a851d02fa13d4016807f16de0a7c441888110fe001a14fc8c5118e001a139c2d116c2032406188dd11be31441c384212956338a00cc273059a095c14f8403018600641c286b508550e1625080c3019211540378155224a183458483851815006604880c30032125435046b591062eba350c0c31802220c0618bae892b21943944403818625321dacf6f04fe3c02166c2cd053d0b8603c94c6859b095c0618c0f0c8206ac06180c9175e47d475c427384ae0ed40b280c317820b34171873121ba10445f7425781862a74048c4030122032424787d704ae2e8c12b80c910da1dec3c4844d24921834319877921ba123c43891cf16e20b2c35087a908aa12843ae88c12249095e3f9825715fa12544a24257819221b43bd8789089a492430687830e7218cc8e78b7105d209cc495894b12a6095c25080b30f6509ce2478495239a23245f08b0704e62c2a059c2c30b22401a048c0c90806030c04881ff01661fcc4928bc127821f8439c92a505c102ce25880c30f4e253448a8bc1013a07fc0648633175e473c1748c010e62115487d87c10cce12845d08267161202cc56040918122100a13dc02101a2342c44b40918122032431984b1018609ec1988865175e2f044a691cf2782066c5c98c010fb60fdc22a932d10121e241498b090882210435a8be284f7024406187f31299024645f80c304f610545e080c301c2032431984b102de43a433382c305aa0aec5d791cf18020fdc22a84a101221f96147844084f7030c070827b05d21cc487d87c1818603245d78c0f0c2e1eba327d32d0c9d1e9e126894c8d6b250c0a490968cf348ac122466b87ee423c9ea8440880737d4201449584a61d2a201c403092a21b43bc901f0192255443882cb066221dc5db88092565125643687830e722182201c4030929129e35a854a892b0ed46fa80c3019231dc4358c5319fe126c8c6440381862a0c60843b5951a0a7e0618c1084f752644a642738586164425340c381920ed4a7880c2836f0b747d240c38cd609ec1da80c90186534c1398afc8267125424c8bec818709ec1da80c304e604cc20181b70bb610ac14f8c248bb70f6c37b41b7876a09cc09981b70f4e0a7e24a829e880709cc5d8827b076a030c13981330fc61bdc54483db092a1e9a14fc29f122909ee13d866a87270e442dd427b880609ec12c85c302660e4c24a83b502ca030c139916d0596339c5d444038bb609ec1da85c302660e4c24a825917ea027c7258bc884f7030c13d86790cc219049f7894f0b3e030c37b86610266252c24f827301921f5453994390d1618344ac895d0806256a33cc27b04e6258a13dc27b0c8219e406187d514e6030c33083b502ca09cc3e08b8317551f06620816d18751e9e6238b8317d909ee1da80c304e6316437b83db04f5176e54685da8cf309cc5d844298faa127c33387e3126e02e40518e1f243e10a20a6d1bd1d0e0532214d4910d150ed606191ad0769101616194eb28ee3fe214fc0c90c6619e421440c381860a7c5b084048cf31eec86e80e51069101e2248615080d0a7e20280c3053e1e9c06481331c5d0a7e5ba81330f4e2a6a061c0c9053e53c4061866b84e625121c2c2550709030e202829f0186176c546866b04e62e8a335c0c90c2a1254a59918b081a1f1c0728adc8bb709cc5db429f853e10161398bb4879f18a41638fba853f030c14f83b584e62a4214fc0c90c2a04cc14f43858f82522214fc19d25390a1e3e0864a818704cc21580c30ee6252a061c0c3050e04cc2158bed14e63852061c28702662a6c0ce8cad01850a1e0998c0884e704cc0648273110610ac22c94f112960a1c24f84c317da0f6c70a4287826609cc44180c929e2252c613813304e6220c2158183050e29cc70d8bec850f04cc1398883181109ce0648133053e0ed41c285c30726112430e832f0a6e14e41398287033a06848ca8929151a245a143c49f1a7e24d48d88b3a84e703241c281330b860e4c8d387670f9a0cbc29c8537089212540a2861d050e09cc14484f9053e0f3c53e93e514e90f3e31481b5079e1fcc1639280879f18745ba82c71ce2055c6dc802900021aec37d8fef1b3224ca1dac29f019204cc31991cf129610ac0d083e7227e2a6c22c81a1098a11cc5f688bd05964f4c6034385853e04cc06483b5093e0f3c2028385285a112430e9195122d10168d683b4879f0ed424f8459053e04cc8d68385285a4d540a2892307c21f8c2028936876b04cc14f83cf0c52) (ReplayFast.packedGroup 6 0x129452441b784e6168c0db444792fe0fb47d844299436289c5118a1f143215d417a84259f6e52447d542739336286c5138a23140a09cc5144423892e3632201c423080653e465e4423959a2bcc1678abe88070b441698c66879f38ec46d8e18870f449c843437b8f6a324a1abc0070932126c64c429d997e01bc5684273a55244443e3426d800e246404f8ac483f707ec987413383fe09b207dc1db1dd103260ff8356818741245cf40918c1a04ec5b7401b818600b406480910036127c0038273053a04cc215845901f603848d894f10342100c1e78c8b192e13140a28579078220bc1ee835f194103ee0b2800706d60dec2018c33185609442bc8b8308220f2461686e90db61d543d680fb17d220c4032946b18510dee1b58165000e05140bf86e30dce1ba43b386db0eaa1eb48d38cb912ee325c128857917d2212441883c901f6322ca368ca0853b09cc24f8007053a03845d991b129e20f3c64b8c8b194215e424c80a307820d7c81290b6853b09cc1b581ff017238641b581ff01720594003829d12de25d42bc94b50dd21d5481e8e2907521a149e2837a853b07fc1b580b902a209448694273893e50b414e87d5093e07fc00380b906d6176c70c82c5269a108c1398387085230aa139c165000e09cc95a86548847001c27a8bed08132e0c64e429d83fe1524974903d090650141b58e19053a0b1209ac1352609006e0ff82c9000e102407094f10342100c65f8c9725d2028c5b2862909ea385c00d9228881307fc1648408881b10342bb85791931103665d857d192910260ff80b906d63862048c0c9012200b21c3cc2b05ea30a21b5c007081102461b58091070e001c0ce81a1154e2b3c48c877115910dae04881ff000e0b245b2862906d63afa204c09d014625ba1b5c007033a2a9c5678ad1170a2b22048c09125d10d5e6e1928f2982415a048c1ff000e06740d08919013a02446fe8007158a07fc22c8ba11232027416280b9053a2b340f9c5791c521a147854091800e2b3c553849d05922b4424d86530122185c206867705962acc3e886eb02ee05f409d816303e6233462b860505750a76228866701be0fdc24f84ab0faa522c4448aaa83e7115443491248193030c064836b005a001c0f9835708060a7427a845902ca09cc82c4403986a53c44ab429d893e001c14e897718d2325c0d0913f23622ecc1e78c8b194242dc8a5888a853b059400394f112ca25bca01865f05a612643ec872b053a500c3ed87890fb243740b2910d229e3aca1abc165000e0d5c2018c1f22221b8c2088c2a88070594003840308564ad48cd8b4918d1100e00385db084a10243718b83222231821abc165000e108c1ab8c971bfe31a21abc63306ae111c24a43578806102481885c302ca001c5ce83d528160d5c31e84a908221b8c8888bb88953224463084ef0f760d8c805449582ca001c6408dff18bd111e003844f0a6e50dc5dc4423800e108c2ed84091706100c3198c96884705940038c671bfe3252204c165000e318c6ff8c8e8807001c5c191eb18c107ce0a789370fc6116424f8165000e100c1e781f30856051413984c50fee25dc64b91b107ba322c3a78ca084e7001c0d092b512ed07ce00387e3079e09cc5eb849f24de1164262866f000e1f8c1e782c30cce12aca7887eb0fda25bc20281f312da0fb429b90311ff2108c3498e131f6645ec1ba8fa883e719bc1fb82c3173a438427781c71ff207cc1214273800e06843f687eb12ee19bc1fb82c30fc6116424f84ab04e625b48708446880724dc3f18165000e100c21592b517ad100e2018936880b0fdc423440385861f8c22c849f000e100c202827317ad1016201849f080a101c8ec8384880f001c5e744058cde0fdc22c849f0956001c1c08b830712008464082cb21c21012201c7e302a10f3e65c94f112e90e1e22c9058870b001c5e5436b8192053c0168257000e0dac1c28b65079d0e160b28007093a40f42a9942d07520e14633896511ca31821b5c653093605942548007070e100c5b2862908561ebc6b581450f8e1f443b784070dd61dac0bf836b0811100e003849d25d250b424a840312ed12569748165000e100c64b8f1319710e1e0038773070e2d943d787d10dd61dac21284f5234e25da212c16508490e1e0b28007093a40f424a914d07b60e1c8bf8655992e180e5c18ca08aa7001c241855312ee259416980908aa70594003838518d2185c3d787d10dd61044630436b86d6325a27accab29e2252a24ac00709062522212c41123362fb2201c3f708b212ac24e8091059605544668c570c062a5a1c3c0071916320430b917308210e168889224859b2f542d08bce853f001c5e84257800e2f62064c0c904ae030a139c3f709560c8c29b86951f69095e00391ad152905460038bd48193030c064814f800e2e92064c007152a001c5ec802d019203de0038bd68193067404882cb22c246aa061c00717a5024630b809081374a246dd409189364562016c00717b5006654a8007805a0064003886d0f061ce443894a505960b442128bc8805b00b400c809115220244570800710da1de487d901f0eee440c0648871234e0b2c5498331153e2a6c9e08d2b0aa62a8a016c74b000d00665468007003200b4a578870805b0064003887105a200b4546809a805b00b4546800710da1de486e848f0032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x75c85a8f36872b038407183ef1c760e5485587c0814f03c41b880a68c6b3c346dd803106ea230c10988050e8a04b40eb86cb1e6e1dbc8558e3a8213042403d460fa6e23ee2302c5c31f6e13f47bb82110062007425983eb0b4a38ec07290930d961adc42b8fb90bce16bc7da938f0c09169601e805700f515fe08f8ec08a9b148c2a645539f62009c077801d0966084427e8375015a1b1c36186cb209a1b3435b8bdf10ae3ed47dc85e707d20e041ca8e3b00a201fc063453f800a107225fc55b1eb112a60f380ef26863d642b2832909ee4dbc3c687910df61afc45392611e1a38ec11090a4891b0c942464495815a4144a37448d86e213dc05342eb8b8636ec00e84b3092a3ec42f985eb1f6a3ee4175838107d60384132810f1c7601fc2468fab20b61d3a246c4f306ea2daa175c5571f6a14746dd801d05d63eac82d8f0d025a084c1248b170df10bae2ab851d09e6009c1ba832923ca229439e874305d61e143cd87910b4a15fc29f8633091a183c93d449586e62f741b980f10b86009c19583271f6a3eac2f4905b1f723c342ab821309fe2172223c08100fe1ad47ac42d989660fcc7d880f106e626141e5897c84a314448f441b786560c9c7da81bb1f55023671d80ff1d8100764f2801d0ee600740468f7704a206dc8d892ad07c612740888fb11c320b6451e8a1b04aa26e20dbc251003a06dc70c842982223b02128c01d04a2068495642519b7606dc1288e18884b165c2b28d1684a300740468f7704a20e3e08c8ec084a340f47d892011f560c9c51885d70b9e17547da8fb91f6e148ca2e41b784a200741ee81b713ce2a342a942518f4e277a046c01d2636379c00ec9e5003a3ddc212808d0172386412888f71a6a3b64108803d23b63eda128c08d0172386400e8f77079e3ec476084bf04a20f6c8d584a884a324dc12880a114790b662f283711f6e207c7d5408d91f2109400e8f77036e0f3c7d8808d07c20f6c16c8e1919ba00e471d80b521be07c4760913102a63eac40b8495018228e452282f514590b6600e8f77079e3ec404683db07c2109404c80e51c76015c49e823b007a01ea046c01d1eee0f3c7d882d9003a3ddc1e78fb1084a06dc6ab8d59011a386401c80b503e23b0489884bf02a63eac7f888170cce10a412c8a3d14620bd4528408d803a3ddc1e78fb1088e039471d838f084a015c76084bf013206dc6ab8d59011a1214333819d287e07c431a8240884b36ec00e8f77084a386434a865b1b76109470c88f90d2a00747bb83cf1f620b6676084bf05b11a5647c801d1eee1a540748ec11c76130425f808525fa465c9298faa8d2b40f47d89201079e3eac481890105ea252a212c01d1eee36ec07788f8871b02647db824506ea1d2a00ecaed003a02e470c838d04de36ec21283e11f6203c447c44259b76007405c8e19071a09bc34a8fb70be240f47d884250ed51a566dd801d017238641c6826f036e1dc47d883db0d291d3e786821310291a56254816f11f21a547ac820b16ad1a569268d571ab2038c7608e3b097e42943388484803b00744f245e586e60dd47d883451f55007613781ff0b86355c6ac801d0e9e0c8c22b914d07c212743d785e50bde08c4115881f1f723ed41a88e191e1a4b3c0ec86948f5f09bc3a783e11f6200747db87b3043238643d4c37313bd1d3e00e826f036e0a645d68e190e9e1ebc2f886da8e9f007413781b70db60f6c2548bf721bd1b6e0ad94e0803b09bc0db8dbb0db6453495383e11f62007470c877101e23edc47a85ef045604b200ecdbb04324b8c00e8e3b01d623e236dcdbb04de1ea43a785f1046240f436d474f84de36ec3d48fb70fae386411489af025a17cc0dd874e8faf3edc6dd826f036e0a643d78771042a3ec42f9812d135d1f067dc87b585663cda3d9c323036e0a643d98cdd2022437c25447b39eb23edc0ff8e1904860204a538713209a230c7d58519267e40f23d7cf591f6e07fc04c80810486529c82d87151f561b241ba92ee8f53240c4dc806714551e9e81e84251f610b660db91d909520b642a989e68ee30dcc3b5476f80fe038c052476b81e2240a3a7cfb106de3eaa3a5d05b1f5504be79b8557025d1cae8248faa8de70c8c1f546f190a63cda36dcfb11c3210961b9837108491ad69a28e3a8d430e548154695887e2b6479b467793be27841d589dc8cb70f8432acfb1079e23e2302d33b1e6d06de0db860513c918f65a38a288c0b067476045a393b6276416789ec8afb4f447da457793b6096447c45538b7a3ee427ad39713d90e4e6628ccb0782336a0dbc1b7132a27943b984f507251526a3d8a4c89eb29cc25443cf81e603b407a83ce895312a44ca409b83ba07540ed8fb501363c32254c0dd1c76126e47c80c113c112564cf899d05ea268a243ca4305ea28da0dbc1b7132a0e4e16e8fa50b46276a0dbc1b70cc2279422c849f26aa0e4c348448391fe030450e43939aae4fbc5b3852b07250e364e88a3b120e02e40508e18836f26544f281b7034201bc53081b7034201bc53381b7285a121c75081a100de35542418a13149205a41c64483834201bc51f41b79d82279c4f589df11f206dc2ba8fb7284211646ab83c91f6212fc2418b6728360e4e2af8392890715d47db82cb200a352428794c11f76120c12c82e50e6243ec95489d88907289430a8a1e84e7) (ReplayFast.packedGroup 6 0x3ec203ec07d025e15fc6dd41838bce1532097c3a900fa03840278e191f6e3ddc108812f03060c8c34a8fab06863ed40f3808d811a1b1471d4183809e38647db85530e9504be70c80271f6e3ddc1088f0d03c24504062c7010d921dbc71d808d821a3b0203ecf77009e38647db807d1f620f3c1b9890280fb01f46dd8f77009e38647db801d09660234122933f1f561cf430283f2811b01f46dd804f1c323edc7bb8211003a12cc47b89cd01ca0dd42f28e3b1f560fcc1f58ed125e901f60278e191f6e3ddc108802701de1dc448188f71f620dd41c682411f560c8c1a18fb50ba613cc0f38d9d12121b1479b83d71c76017449e404f9f6e007403e808d023604040898fb11c7636ec0278229111e3ed419590491f560d541b78a2a809f36ec786804f03fe08247ac8089208602ec7dc8045016b0f4c7d5408d80fa3edc00e8aed017208a478682191eb207fc2598dbb009e3ec425f82490df21c3c046937b1c75023605c81ff04523c3412487030eea1be4387870509fe08647ac92fd11663eac7dc81bf039e0fcc79b832321560e6c7da407d80fa10a403e80391eee3edc00e84b3017202d4044823d025e073432a407d9eee3edc6dd81bb264a010c7ac807d071e3ec42ea80c51f6a079c473808c818b20cc0dd407d803a12cc05a807d010a38ec0748051113e1c5436880c5030622ba0ddcdbb1eee3edc786802903c2083c12487010e861afc396838f1eee06ec191878f8ec20232396cdbb1f6e3ddc786820f03c2092438187750e021afc3a18029003a12cc05c823d011202d40228fab11563ec43968fb90f1e3ed42e993d1101a1d8479b88b51c751e3e2f3879907e638ec19187608e5b36ec10781e104921bec38d87030eea1be438284ff0b9253143968f371c7642ac7da93d107351bc62af85fc8d63178c8f945a5805613dc3b092bd26dd165e0f0932900a20232290cf0d09f236ec0288f7703c200a47d593d10ec24ca43608d170eea4dbc269d0c71f7112267868f770a0e17b4437859723e63eac2b28fb90a0a3d6468b939b2695109619181e10052170c2f08fb915f208947ac933d04be00149ac437d89f2078401487010e061afc3ba876126de38ec3b58fb886c33c3427c8dbb1eee078401483f30bc63ee41288fab27a24dbc3c687910df61afc0d2876103fe345c8d08e3a869b3c347bb85070bda0d340ff8424869b21bc7d58505096617b41f9832307520784014857101324d2445688050df21c0424492510e1e1afc3bc87610ea638ec1be876b06c23ee49b88d371eb1073601c8d571ab2045485d8f59039a3ed40ee8f3700b201ec19e834d1b0107362ad8115069e1e2c1f983eb103a01642e185e7070238ec79b8fb9113e1c5c290412f896602dc7d8812f0bfe134a097cfb11f6e3b447d5836f160502de7bb80391f6e045499f8fab09fa42ec7ac9511025e0c8c1a780b71f6a38ec2e9889f039a1c4c79b878f0a82146c9c7412f8072045485d8f591eee3edc1f983eb0702169471d812f113e3ed42fb87130b5e1ac49c786f0825f170c3c585e700b204bc7dc478b807204549ce43ef86de201205bcfb71f6a13cc7bb85d30086021408180b7043e3d642ad87af1e6e22d47dc85f726de14741f7878b07022c5a3d7c51f0a821dd438647a782064bdc1f9479b80860fcc2e188e721763d62396c0e904bd06ee7bb8fb71f6206dc45587611f5638ec0dd8ec11f6a17fc07f88b0897f3c346dd8d571ab204b40eb85f31e6e0fbc1f98601062a36021cdc5c526d906fe2e185f30bd63ed47dc832926d9013e7868dbb1ab20ea40df8fab008a013c09681d703760d1c19b8f3722b60a541cd404f808a0ea427f8dbb0052092438087030d7e1adc3ba84bf0e5a13542858fb5065623c40358f37009e074a396c0451b7647a4185832308a601ac027805100a638ec79b90ab21fa23a225fc0e1078e0f4481784bf0b0506fe78684ff1b7600a4193836f115620143a1812d03ae1e6c3808f3728de06fc2948fb90bd20a3439692808a7f009c36486bf0a7e0292362c0270ede1b143b047459e1a38646dd80270a220c8c3a7874501e23ec41ca834309f23ed23a7cf0d1b7607fc1038ddf1eb23ee42b293451ca2420c71d85c31f6a04b427c851d24c24af42a047459c32111c7868027014a1b1c36186fd0d7a1c3c46a8fb50e8a38ec85588ef1e6d1d162f78e511eb242b483e8fb8815b36ec01383231e1a084c0568f7701de078412487010d92125635f80a5000a01aa056cf0d042636ec0138323003a12cc0568fb106863ed409688d50e021b243b78e3b11663ee42e292ce815b3c3410984ff1b76009c0788373092a02b47dc86c70dfa3fbc096850b0bd241f239ec3230bca13f446182110d2a1d0c3a7874501ca1e6c7d880811c761cf47ac476b8bc64aea3a7c03101e60dc492280ac8e8b00c462582f68e7b0d3c53d8fb512763ee2366c1e70f1e1af49b7806b0ec23ee40298e3b22563cda35ac3231b7603bc34a8fb700623ec41b880ad0d8e1b0c826870f05ee133c99b93211eb11a56018821106ea230c82780ac8cb738647bb80ef00623c3476c81e1034a4ca4380800514fd110e11582f308860d521cac447003a12cc1ca8fb511aa1be4380870f0d921dbc71d88b3268a3ee49b88f58872b17c4223801d0966141c7288f59072a029436386fd2692)) (q (ReplayFast.packedGroup 6 0x8a49864489803a3edc79b8f591e1a001c1048b0117a62d6c0ec82651f6a25242f98fb1078e2f32223cbd30887001c4f244398a5a074c0098a8d0b7d10a6089803927fd10962ad870c8817102c7d4832b1b65102e19283271b6d0ede296856b0bd6074c148828d002616fc54683b7268e17021e9c3d31f5d0f5e45c83d703b2077c6c743d79e1236dc0eb8f3487a73d4c1048f06879f114421c43958ad640ac06581fc871f15dc4f3438d90f2289a1bed45513b500d6826803486c3148c286854e869b4d7c2b591271bb50d2e24d8994868f009c03542f9aa1a4a12175ce111f5e0dd47d342d985b235cc0728d7885b303a40778dd284bf419ca62421586460c1a0e7c3290b49073607480bc8157160c82880aa838b08542b581c48157020410580aa837f0c8c82686bd118610747d583431f6106f62b58182818f014407580c683732bb46dd41b78a5e057c56c41838432495a097c0e52675042610f90c681db015c08440a7869e060a03ec5d501da1cec12f907b0999016602c878a80d31af4034404fa92613f427d8fab1f76012ca08401d95da013c6dd807d003a08ac11b8e19014e3ec40df84430e55029e03e931b014e23e4027801d046e386405089de814f01f400e804f0456271a00ec07d1b76013c786812f1f62007470c844703723ed40db83230e8a3eac28280a6837336ec0978fb1003a3864078807d009e111c786832b091a040c7d585110e9d06de2f785072272394479b8f59056606e200ec12f1f6236ec786802900fa013c11880b901c2040471d8051036e0c8c00e8fb5025a0d5403580450a221ae405d8ddf0f0a02247dc891b1eb1007671d8fb1009e00742f7911d1f7240341c18a39078a291a0dbc04f00fa04bc7d88dbb003a06dc51583c5146217bc09689b6825f36ec786802900fa013c0628e19025e0c8c3a28fab0a0a0e54103874f1eb2143c28393451f763ed40968e3b24c21aec36086fb0e7e1dd40de88b70c3a4a042a1828d0a3e3cda097c07d009e17c400e84b326360fca081c029270e2352062c11b011b08c405c407d9b76013c00e8f7700fa04bc70c808d1f6206fc0e78fb506aa079c2eb82ed0a32114c87e8359062e073408180c50aca2e320e6c1bf064603bc0ff853f0399073e6dd807d025e3864046804f1eee0b6409481cf05d646845c642eb811a3ec47bb81cf1b7601f40978e19037e1ad439541cf9b7601f40978e19011a3ec40df8f7701de009c0278513035a07fc11081cf0d6a3d643618fab01021c3c176851926e23ee42f08523266a198c7fc42d99f623ddc077804f12060dc47d5804b284d06fe82d8fab06e20c9c515408d9b763ddc0978e1901de009c03e804f037e0c8c1758fb503ce0b641f28ecd1a6a023216ccdbb1eee01f40978e19004e03bc0df82eb1f6a079c191804f0a260be43588fb905b21caa17cc0ef004e013c00e84b303fe08840e786c51eb21b0c71d80810e1e1dac30742eb86460ea470c804f0ae2007429a85ed06863b347d58f591a6a020405286c70d864134387933726e215542678fb905f2148c928877d0f5a176458d8908837f36ec7bb812f1c3203bc013804f00fa144c82d8fab037e3ed49e884f70d9a1b1c0e786b11f720b662e684a8839f07fc11080a501023d620dfce19009e17b47668f591a6a020405286c30e1e4dc40dcd08d1f7104be03e8237009d040e28981ad16f6166a062c9cd075a273a03ecf771b76355c6ac8f0d03c201f407080c50646040c7d8812f1c323b6432d853f1f561c044539341269e3ed42818347066e3eec81187e51ce504be6dd807d018a040c1918f0d1eee04bc7da8355008a06e40ff91431a2d06e60f08029037e2352097cf77009e226419180e11e1a07840148d571ab210940978fab037e4d240dc85031f76408ca6a8e72837f1c0435f878e825f03842cb4103864603847bb8f0d03c200a402781031c323b6432d8fab06863ed427c88a70d9a1c04363849482073ddc78681e10052040c71d87610d761b0437d8775025e3ed427c88d526de07fc2698d16825f3ddc78681e110de12247d581ff0349031603e8dbb018a3ec40978ed91c3203847bb8f0d03c200740df8a2b0a7e0f140e6c71f04bd06fe0f0801d077e26e2097c0c51f6236ec0db89dc818b01f46dd8f771e1a00a4027801d096604bc70c8ed9037e3ed406288a6837f0074259804f00fa04bc76c8e191b763ddc78681e10052355c6ac85ed018a4d040d285031f563eeca48840b0a0e5112097c0e11b763ddc78681e104a2040c7d58e3b00a204bc7da93d10a4207fc994412f80a209447d58f771e1a07842f6848907d207fc1128381034a3d6437c8083274101f66dd8f771e1a078403e8e1901de23d203ecf0d1eee36ec027801d017207fc03e8323025e3ec41e78903075a0f144828909062a10946d0412f9e1a3ddc259834d1f6a0df446a407d9eee36ec027801d00fa3ec41e781b7120101f66dd84b3069a0d847da404f809e3edc70c807d025d02b60858ec080fb2bb403e931b015906ee1ba8fab0686416a056c0ad1b7601f40dd8fb5135e077c79b829120aa0a3414d82b713b106ee0568dbb00fa013c70c8fb7003a355c6ac85f305b20d2c29340ad809e38646dd807d1f6e007405682eb26360b62056c04f1c323edc19180ad0c6a3eaa03ec04f1c323edc03e812f8f52) (ReplayFast.packedGroup 6 0x27f40158633049a4fb481a93f121fe53a439786130c36197428e80ad0f0e03043d04347800e29941a38a6086df001c4ef436197ea262c504434f8f56177a1a3c98b14210be6003890f131623f216cc6530c662a3a15bd15f13c50ac624b8bec8537001c47988fb04d70b4475c4263800e27b2118c00713d1076e00389ea818b0b444ca40ad85a24f7203fc3a5074610d423784c480d73f2478a82091ebd014600389ae803b001c4ee400180fe0004056826e800301fc1348dbb003a3ec40ed8fb5065601fc71d80c500a200040ff822b1e1a04b446a93a500d5076e0ed8fb91b7601fc13480010462098c70c41dba172000200ecdbb00fe000400e8e3b018a001c0ed931b00fd098e0008507043608ac7ac90b30f6a3c320edc271125a08ac25f40c5818a000203fcf771b760074003807f1f6a079c580407f8002141c8598dbb1eee3cdc0ed807e81d70f144b740c581d6038c7d880c51c310986191854e80d7000420e806b1c3200a411b8f0c84bf07fc475425d83fe447212dc64122d504262058108843f3fe405c404f809e0efc1d68c8283770fec33481bb0d5107e665c800714c107366668cd119c20eac67841bb895e1a8c05e41099f5a36d41948fa681cb330c1c940598aca01643cf40b59a66351c1068d1080b3199c0fb404f990e0eac64f40378b26162a000c00104ba00dc82a8f77003a001c027852d26a207e49c7810905b2096c4a4404fa0aa3ddc00e80071f6e3ee42e48bd51f6e41547bb8fb90b92007400385f70bf642ac1a38e3b16b6087c70c80e504c21c6c3c981bb009d00de05a825d00023c347db84ff1eee083c02c801d000e2d6c01b824480b30074003852d26a207e471d938f0b8636ec0f08029039900de7db8f77041e13fc00e80071f72172412f8b2d0bee17ec855886f00b238ec7d58dbb01d200da12fc25f1eed02d6000825d016a0edc0fc41b78426386205ac01d000e2c047dc80011f6e35646ab80b50b8617142e38fb51f62180485340b580023ee47db8d591aae02d409681b7271d02d66ac8d570a5242ac9c68e3b1b760a5401985f3205a02d47d8425f83c2078c7da938d1b750976000801d000e0a44146829b056e2ee212dd351087204a41ef935a80d301a46c241f98a5a10e486141bf9206001c4b7415181c601f2025d41100962f9417c40f58e2e246a076c1ff03f102f624282b1012616fa05bc249259a23c2053c32307e5026e01493a7049101f64a4800711f101a66f080e31c6100ce0a889e6805724240038974800300cc79b802b00023ed47bb81dd1f6e174c00e8007165900060198f3700563ddc7db809b000236ec0348b0b0baa17247d880a71f7101a60008dbb1f6e3ddc1a3802b01362be4786824500d23ec41a78115175901a61a385d5169601a4191834907de3eaa034c5d5167220741df807d1c750006015801d1eee026c7db8347000e01a40008fb1016e3ee42a6832306863eac4198e1901de06e499c88c28003026c1a380070baa03d412f82631f721c742a686bd06460002034cfb71eee0d1c00e809b15f2001c786823d00d2092419186f90e021bec38287430e3653147dc852320fe142c7d588ab1f621a8471d80e904b502de2e4825e80d3014c7bb8fb71e1a08f401482490df21c0438286bf298a01ac3b08fb901ea38ec29186a11f6100ae2e18f771f6e03b47da85ff0bee147c0ee802b00d202dc70c821115f2090453d885b1c7501a67bb81dd1f6e00740038f0d041e2be411e8a7b1c76419c429402b9eee03b47da81dd1f6e13cc28f85ff0b8636ec05e806901c204f482d8fab27a200aa034c5c301da3ed42ff851f1eee077405e8dbb00a63edc00e8007037e386407780270422098c034871c837f3ddc7da81dd1f6e13cc28f85ff0b8606fc1918541264a1dd47ac9511084906fe7bb8fb51f6e06fc3d38e3a837f07743cd40bd9b763edc2798f77003a001c786820f0052235457c80bd0e06091407487751c76150444e93d081db3ddc7db801d000e09ac1a381bf1b7603b429185e728663ec47d5836f00fa38ec7db8f77068e179c7d8852328663eac9448af91f6e3c3412283ef06462072076cfb71eee0d1c57c85c3003a001c2fd8fb9069e097471d80ed103a00f412241bf868e2be42e1805304be3ee42f38fb101ea098c38e87190dfa1af438782491e1a0d8419181bf00d63864001821f27223d621a3c1ff0422083c70c8d151e1909ae04d8f76805700ac6ce41b980a60d1a051c0a3164d00ce019807f803a001c58040339f6e3cdc0198e1904d606e40eb81df004e3c347da850d1d8209bc070812302163ec471d837300fe01547dc81c51eb2082ca81426b80663cdc0dc801d000e38647db81df1f6a17cc2f48fb11f7203c41b980551c763b04085896e8387070c0e084d724ed086651e8c9510e233820dec3eb0be900ce2448033037a08647db8fb904d6040408d8e3b1f6249341c185c707462fea135c21904d500ce24480331e6e007400381131b763edc24a8f0d0452492c5ad868d081912560eb8b00891b2cb400389be88d332c40038a58806712247db8f591e6e007404c824704e207fc1148f0d0066075c0dc4033800e2cb4595892d091e0f4423488e109a200cc37c87e8891312240de8219003a3ee4003848d0202046c71d8fb1249a0e0c1d18bce891b086405c44898912))) (q (q (ReplayFast.packedGroup 6 0x6ac5398007191e25bc56282b702ca2de4640864102d905de18880ad0ee606241ff82b7068e05148d3876d0dda4b241368176856f001c15b434794e6001c158877312ad0c4e003860312ed07e624d800703f10c3e060818885bf062c8b2418985be062417c42df85be27a217cc54d01590b7e47c89db015a0be4163830f06221bdc1d4849f035645b49f7838f0596167c16f872f0e6a1eb418989e123b2279c8b489dc862734a44ca431185f246b4163430fa35a1f5453981ab0c8227844ca89d90a1e277217cca8d0159050e70481431f1d0b8e76282d986ea3b4a158c007185a2e0c553429b86d62d6a139d0a3292217fa0fcc409129507ce3048d7482870dd47be40ad892602b2060c007179902b605680c11216062451f8a67028629a2060c0ad03e607e40c480ad03e607e4060827303424ba2139c2b107de09cca7889ac84e70684956806f05b107e648188f3121e23fc47d82d10c660a6c486849f0dee0ea429782f921fe0b8c4a5866708ce117c23187310ffe1d4c30683771e3d07ce05688f9235a3a3416341438ee63a8413981f88183119448640ad815a2f5c056823081730c3c91a8769229210bc3ee9182815b02b405c80c0827f14dc227809f09320bd45c49475073a2fa41bc8143027e0c4418986190c2215cc58f40c18966141205cc0ad03e6030405c428782a64c020a0c09f0dc61d440bb81412025030622c9059093e18cc07084b3003612f40608a05220e1eec2108483286e47642ed8a190a6e288a060c4b30036286c22c9355093e12ac33382c31bae037c5ad80a10182288c2bc8e290d0a47cc42182871c55030650d82c316b6028422c8ba10956127c3338dd720b212f49aa83a901c21f54a458a19108628742418685246a18e406040b983e602b405c42e5954e481424d42b797da30ac9648ac48173116482c849f0c660384259801b1436287c4f884bd0c3a02e41618a050f764444241876323b20e7450c40b9943e286c0708b5b0172028471686851c5215e451187d5244228620f9c0ad03e640f497486330966006c50d8a2713e212f432984970c2e43443e3875922061d241438a19089e48d43bf8a1d0a6e0f6c511428787c20f5427d426b8dbe51620f9c0ad0966006c51387c9143d030636e875e815b098c06092e9207a0ea424e800708b209ac0f980ad09a60b4414385db068e096463e82e50cae281a143c2d1000e262c171900f141502b6974819d093a0fdc22c80e10956199c16188431bae2e8449b860d0d0a093414380a11bee38a410485791c0202b4155948b07250a1e0039035133d07ce974819d093a40f422c80e109560f841ea842d0712199c1618dd7126e02840f980ac84d7030414392e9033a40f400381db056e125c16c842705a21f643ee93d307be45244f9826b246a154a16cc007133a265c22782d8856f001c515899f13ea113c8424287a5d2067481e83e107aa0b1c1438007056e0b44135825921c90ade00384cd134d0a1e003853f0a390306003835f01822fd452b8a37090e0a1c15b8a17000e46b44d68a57245a280a15bc3c308920b0c4ea8a030142187491992310af229342ed8a64850f2fd40038a370786295c248848714d618543a6853d138903060038459056e46b49aa80c10aaa46b400382870bb60d1c12c93e1133214bc4f7428788b24164319800709a614bc4f791eb13ed030600380e10cce0b0c05c893713c6093424f8633000e038425280a11c120a1c3458e2d0be2187405680c1132d0a1e224860d050d1296003899f0a5e27d215bc54f094a0adc28f84a8894b153c1af84a5000e29545178497089e0b644fc44a583b613dc8af42b791ae0b2c00382b713d50d7e00389ed000e129424f91ad0faa47641c4835f0a86126a1c4d1ad01c20d1c12c84bf05a20e24267435f885a124400380e1058624dc056835f13ee14bc4d040ad800e02b44d3442d800e267c51e842d1471129625282c68a3f076c24880070c2a4f349e78998894b001c4f1854f01c215dc28f83c916ea18a425283d516be3f7a252c0070a421504252851c8a3f1f2428f45778a9e001c07083e126ee18a42bb852107623f7c30a861d140115de1f09377254e1164808831527ea056c8ad4521800e14849ed89a08a9f001c2a78a408aab262c506455387b627da2a7c7c917d9153654682c68a9305a4502426b94ca298c13589fc8a8729142168a508a830b448af890d0a7f292c216851e8a5f0b448198b588a4f299c0038cbe8a43292c0038ca28a3f32ec0038a628a3b2b4400389aa8a1f05a40b64505803628a227dc63d1445124e259801a8563124c158435f86be16843d844f796ea001c06244ed800e2762267c007120a096426744d3800e06744cc898b1359133e00385491415133600389ed16ea001c4cf84a513410f7e1e483de897f001c4d689990d562682254c00713c5126e56480071345125648c800711e512265618007133910e64b6800712011096597806f14e1108e0b28ab2883b3a4475a82851d11103626b92d8815f197c057440b92ee252c30e895687e70b4c54a43efa9e2266a1efd0fb07be001c1c193e31406187c52b43df8aea43ec62d83aa876f0bcc1d5c75321f615ea1c9c2ad09d90e0e2ba84228183093c168800711f60b94397873122061d4c8e1845f08c651a44fa40ad85a2001c414882514c2) (ReplayFast.packedGroup 6 0xe3e881918913d10e1e047924d205212121c2c20b1e990e0e8c289c4836f3edc0db8f0c84273a4c76982131bd10de60b981f1057d0dde250944e86d71994972435d88aa41c497994110e410bbe224861d028a44520f9d49b03e603a40778dd4859f0e1c0fe4139829204e2166c2cd063a1f2a166d2df074d0a7e86492b8839b008400d407180e21b4a0c0c049050d03ee0e6818127f603ea14dc45722b509ee6e68dc1080235fa0e6c1811b2e07546d241819b5a4fec7804141940227fc8af8a0281ef290c532857514d503ae5a6802113810306a3b93b08123225c08681cc809f0f142ba91290ef2437487d92070cea183409d83b7082d00b61e28382802b005423d4021805a2a34010402d805a0244027845b004205bc25880f701d6199c627835d0182128424791b3078e027c3bc875306f20bcc1dd841281ef024402780210d2e001c07b84a11d321fbc0b8885902de0602048c00717a209ec0038bcd150a2e92027c69700420244027829b000e050424784bb0ef211541fb816f0962001c42c8331179a03dc04f829f0cce188c3108c4f06c60c6c277429b870a001c5e88bcd174a051438441cd89c613a42dc82ee809f00840b7809101c2001c02780eb0cce12c41678c4f06ba123c25d87770eb207345e592fb017e43a20e6c4b1059e02440708021000e013c07586670942115420284b307d605bc627835d059a123c25d877b0f121de43a98c83191e112c04f829b06f232846f2860d0c6607348ff8646859f001c247809101c2013c25d87790ea62f442038007179654545e642cd8966024407083f1000e013c34b85bd059a3f7214dc4a1000e0a7c059829a853f11545b794f502760bcc8e9427b80421fcc003894b12ae102c8794181929205fe0cd84c681ef00b4075c00717b203dc8c2814e8123001c01087f3129100860038bb900420244075817f0f4a1dec3c4877921ba11340b3848f15063a2c5fa911902762d145b7417f82ce001c74587e702ce001c7458c2a8123059c00382cf0121008601083de81d7001c0108948812300840038976809f32a464840218122059c2478007033603dc226827b0042250c1c7813b009e225444894150ef243740bf81810e49013e4a1814900f2362c0cd932d172603aa010c00710b2066c048836b004209ec40482db04f6066c048836b01ee123c003802110120b2c0cd8b9308aa0fdc22684b109660a2c14988cb0882055c186864f285211cc5e6804f096e1ddc3bd9103238a3234599853d109d09ee07b819b04f6250c1c7813b1bea001c5e88007053e2e9430e916724fe2c8214fc00718561fdc64d427b853e066c048836b01ee001c5e6844d091e12cc003804f07f903ae4048291079d0246019848f01ee1134003809104f610ac07584b70ef61e243bc90fb21ba059c1bb91711732001c2048e8b164e0fcc64c4409925a25e41f9c6b329110dde24780f7089a001c048827b085603ac25b877b0f12059c4ab8b13185614e439387c5186e04eca3e8b6e84f7001c1bb8ba48123024407b819b071e008403c89431726116c22684b1091e001c13d84b70ef2407c1f9842b07ee4cb40a490a708110fce003841084f7066c1c7800702f70f141dc8c8e812303dc2a8800707e6109c247844d04f62e5c25b877b084210ac22a84a1142a03dc2a8800707e6109c247844d04f62e5c25b877b0f121de486e8167164a5224048817a884f0a641638fb48843001c247844d172e109c25b43fd884212da13dc0f707fa001c2a883f3085a04ec221842b08aa052459a827b05b619049db8c6d101109ee0cd932d08aa2e4c25884b304f621647eb880900460a4c3354443891e001c21384b5185233d4592442d833610b42158455265a10be2508b50885b001c1f98551091e109c25a8c29028a39f2213c00708431de480f8411a34e2e921fec299000e0b1c1fe40eb87a203aa204c859079d0ff62a88fb507e75134a5e8c8887bf059c00383df16e605145d243ef9c4a09121efc48f02f643d45b943cf8046425c722439b896a0f2c29d94ce871f034489a43898b8a3e0a0f7c55b208207ba1c1c66d07050dde0a28ae886d703445c98636850f416c33c41cd88aa0a1a072c0e50399079e24e83ce839f079c0e7435f89e60e6a170c45b05c10c063118300868f006440d43398032445a178c3fd05e10c4e0ef8d9c857319c415c431186ea1d02187c0191eed0c06180841885bf198416f417785a205da17cc9ad000e2b4a172cb5b000e271a167ce8b192d0ade31c8b5d1eb90ac657f8b77125d09b616783f283f338041098ef4834f2b2c00389a48313006422341778e5e128c4c1910308c2117c9dd416d8032110a0a0c3cd078e320209fcdf905d102b60d38ed280330be424f8189015a06ac00c8459062250b49aa813f07ee11649aa83a9093e50b400384ab0c8245b49f78b670596167c18683910a560fb49ca85bb066a159c33d81630276050424c817b0dc6260c3ac8659221e2b1a0a0c96f158a5004647413f8752001c215814102ca03dc95a82b7186621ec43e895708220ac437386e907aa1b943b38755027e30a20a0c007159e09b41724019831202b41888141061e1dcc53983130031050618880ad0ee60624539817702da07e40a08a73000e25240038b83179d05065bc8a73000e2b1c24a848902821d649ca833882db)) (q (ReplayFast.packedGroup 6 0x7642e2848c83970fdc22a8643025a110429580030a4a1a142fb90c509420d740e5848d26623f8c2e48fe484271394271819b1726193a0e5c78102b62c62096c4a106ba000c28d867304261a14096826b0a46359c6a68d3b1a7a35a427f85c90aae083c0ea85810d32072a135cd671a9a34ec69e8d6309e6083c4a88d0902b634ba096c52d0a5217dc6a6812d1a75084e5b781fb82aa34ba0d2c22324ad06160288b00800711541fb8003218a0a44146847708f20aec9c18d52800735640018c2f08aa12841fb90e10a4a06140d28dc315f237c43c041a5830a000c1fb845521c2149432184410a5630bc25081a50cce1e742fb8eed12722be47918f8b03aa3d0a0d2c003094237aa0c2c01107ee1154870864308820c7c0c084e509c6128433e818504a23fc48be8412830b004400183f708aa438429281810cfa30bc25080251be221420c0c4d5094205e65b78175a1ce1c82001c003094205d423b869082eb00441fb84550c86110418f800309ca138c26f816f048a08f4044802302e24c9a0b7c4a106b90246010844680db01b47bf8f870b8e3e22036c06d0ba2172c7c6406d87123e0201dcf3f0b9e17547f040058b9a175c7ec400389420d74008845509420fdc01d822500061c840489130800700ec2c8864309ca138c008845509420fdc33e80031fe243842208b51063e05249ec8fec800708940ff851b1a7635346a293731ad2157409685291a7a07540e590890e0e1c2c68e86fb0e221afc9b381a503da34246ae8003000a44c4191806c825b35a46b181e3160900ee11d803b08aa12841fb8b6f0e420604048d0e108ee1a3a01dc011094219f46ac802588aa0fdc18d88870c86139427190e1088212145a8831f012645f2008c455094200ec96b92f3004a02440b78011252a4d54000401180220fdc22a82a50c861104295816f0942052c18080911d322e2c096826f0b2217d2096c16f004a04b47d84011801e052c1808b6f0c42004404884a1004a0daa0b7c091004a052c5b7862106021284008800f06d60fdc22a84a125ae4bcc012809124de3a64005831b02de0fa40d083ec82df164426f824329d607f2098c1791b8904b622a800f0022128496b92f302960c045b78621004a02449378e9903422e9c25083f701ca0c6c1b54091804a128422a92f325ae49bc0058091126e068481e8131025a4a6c2f881fb0d2104c613880c8825b128433386910be23b62048c00f0022052c1808b6f004a04b42508e9907ee11541528b8b25e64b5c01d800d0262412c048412d8c42128433086410d4e16b42da8e9f0d21024673989c9012204b2098c4a11d322a3409880a3882a2be44e889cd13a6275405189ca8263052c2508025151a199c34883011d320fdc22a82a517164bcc96b803b24de003c76c8ddf012204b4739828b042612040b782b50346042c091931d074619da096c9b113f6280c4fa89ff13e6028e24583bf23310246003812d01463862012c025054a052c00782c501220b540b782128123052c5b784a1004a0b1454684550d0a006430692f325ae024400d89d1134a288452d8a5f0c7240d2012c14b16de1a1433f80190602128474c83f708aa0a945c5862100764bcc937802500220034007800b00120b0c8258131119605d4627818509de15a41b1856f27de0c8460191f904ca048c14980e51fb63ef47ee8fd70b8a100a098c01907ee2e2c0d18941026203ae07581cd136627144c589b4826307fc1ff880104d63c8c73e81311f3909ae0ff83f707fe0da46bf8db11b2e09fc13592aa86d307940ef90a71dd10d9e6ba8df703ca389a152c14b16de1834250845525e64b5c74c8025001a0ffc6ac8685054a07fc161904b028f34ec6918d671aa204c609884ff04fe1bbc0a342a587260a92176c47709421a42152c4ad095e12ac20a83b3139a274c4ea89d1091618cc93d421389423a64005800908aa104c1768abd0cde199c1fb8c4f030a13bc5df8363051e48da0c2c4df06360da2048c213058a0b94617809105460a940c283078d0a0eea152c36709660b14546866709420a9415181a3185e11541fb8c4f02aa0a4c5b78413157a1104342898d02460c1c870940b066e42a42fa4307860e2e2c00585f5072e3b821b3c2c5054630bc1e741859a1e3432048c4b30426068c1628a8d05ca05c43378667094202441db8cef19f60fc41f584b3034630bc22a84a107ee037c345863906ce061492683930909061625980070346263421d812313be24441df818486cf12846778e9907e610f484b831706ce313a1f9c60d000e0b8429a82e90e661e2432489e887e31a1436c88430a8a0c5c17043eb85ca276c54a8165179a2f5c1efd26d29690ede16282a90556120423c821305ca024425981a3185e11541fb8155214e2dbc14b8685087e2634352810b024630f40c283b7000e0ba439b911f13be122c1d684b9089a29221dbcbcf075a2f32048c2c5185e0edc04882ab079f09a415843b7985e0edc1ddc15516dd0ede34283939a764ebc68d4091858a199c67d84b303462a340488c2f189e49341c9868504d226321c9c66708aa12841fb8b6f0e42052c1db839309aa438418343b789420fdc6f143938cde199c06f84ee84270b941628667185e115425083f701be34bc7498de90426083410386851d623a9c4218ddf055639449a2918f0725) (ReplayFast.packedGroup 6 0x4a541724235846a0b92115c22b05c908be11782e4844f089c172423384660b92161c2c305c9088e11182e4845308a4172422d845a0b92110c22105c9087610e82e48437086c1724217842e0b920e0c1ff0381099e0ff826684d307fc13442e18b120b92132c26505c90b7e0ff859885b707fc2cd40bb83fe02ea122c24505c908fe11f82e485ab163c172423b84760b92164c1ff05910b160ff82c4816302c417241f183e20b920b4c0191eaa188c78f40c981922234172401782d2005a169c56b04110b461988376859b0cc416642bf8662232a10fc331043d00de1988036857b0cc49cc42bb86621b62152c33116fd09f619893d884e30cc42da426b86621992121c33122a5090619887ca84130cc427741f999d632dc10481f8847b28cc8af8a34844b006c52d4219a0860372109cac5000e267a106c019000e2cac0038bed24ca29c20e8cd3b1a3608346a641cb9c5a1fd470f41bd9a86352c1018d18830f389c79182071ec906062c882e482ff3a9c74982071bd105ee7498eb705023b5a0bcc8bb19c905de42c8007101505d631283f482c708f477682e4829f0cc40d8925e828f053c4eb41398e9243b41fc41318dea090417240e59dee3bfc1418e5a81bf08948a140dd84864c3c17240c195262f241688bb8815f05dc5cd402ba7f23a4a00bc2d3015e4712002c247000a00ea00ac641005631b416b82db002a030400b882d1022203ca2d88028183001c42c40979926001c51d405b87720f145f5402baa1e000c015866109420fdc22a8b670c8212bc54689412236025c2b385b300b60bc420f405b8cc21284320911b2a1e0fdc22a8b67000600ac04b855f0d161834257856702c61aa4165894101ba016c4ed899501821ffc52d40c193be122ca6b405b8cc21284320911b2a1e0fdc22a8b67000600ac04b855f0d16183425785b30d520b2c4a080dd0182129c56c80df000e2f4c250835d000e11540c3813b0826016c19a817b02622c0206fc00715962b1c5678a71091e0ee42268cf8812f16ec18a809681bb198425080190d22198c06f924722350306a878003005600ca04bc45501be31e4277402b8cc22a0c54682df16fe16a434f4017aa1e005c01588110e52288a00bc66100060fdc22a8b672a1e1904546809715060b7c00b87d50d5220841458cd4812f1984250864108d2209c00c903d0d22198c88d83911ff23a7a015ca8d1016025ca87802b05160b6c4f38cd505bd00ae259863f142200ac4d394d909160862015c4b3101200ac4428218812f543c32082cb18da18fc01940178cc2005c42140258942514a011c0611b0100564228007100d000e22a84a107ee000c00a90e108ee11e401180250586025c10d94ea812f0af414582be804b0c5c27284e309c2137c134854704ce0b8413440238046005418b84e109c6137c272854705c20fdc22a90e1095e12c416e93832709008e1fb8455002a438423b800309be128401180250d1e08bc17e40258046005434283f708aa3564870402387ee115400a90e108ee000c28d84a10ce61a444398d6706460ffc16281ff045a085c1138d1b1a8a34ec2ad802f09fe0c446ae840f028e0a341458d3d1ab625445378d0903b20d246b1401588aa138400884a100460054a178b50802b025c00a802309420d7401280030c861394271801108aa0fdc333817101820abc13785912716090c2208ff120c50306333864309c6030418f8441271609ba04bc003004a099a00ac0250006099c00c8023004a11541fb831b09c20b0c13e801527ae068c1458af480470094001845507ee0c6c32184e509c600440728651052e12c423a847903a2037409c8267004605d41168217012d05d601280030c860394133826f0b220fdc22a831b05da1942072c0250006099c01280030c86139427184df09aa0394161822f04de05d416e845507ee0c6c00c84b10a4a190c220852b004a000c0de826e82eb005c66440e5804a000c32184e509c6004422a84a107ee09bca28938b08820c7c072908b06b60b72072c01107ee11543218003004a09bc9c58441063e14ac29285910942514418d84e509c604e4011837905ba46b40de402588aa0094008842e81473d0c79181d71b91009605184a1285a009422a83f706360fa40728fb0814700946ac8025029205d42508011242a1c8433e84e309ca2dfc0018265285a028c1ae83f700b237ac989417589c613945bf801108aa12841fb869119d211dc333817f218a0b746264025894211541fb8011004a05d429240258942190c008845507ee0094295844108aa05d60fd8b50804b00940088455085d00960c0864322360064250835d09ca138c1fb80110292072c21e831f0a62008c0ab821302ea19fc3428ff102f20b0c01280a310020d9c10581f882eb135425081748397060432184a106ba13942718003002211541fb8ee3088214cc0e8802303961c84345822f242a09a20e5c47908ea1a140c581210852041c2fa9353012d062e69d8d6303ca34220c0c6430006004422a84a107ee060433f868516a2062c2208d2f1ad2048c2fa8b048317052400884a1087a0c7c298802502ae05541098179058602b457c417983163132096ca71000e264a001c45507ee1354250812d21c205e41fb84550c8604b4220852b218a1494250835d00061a142fb81cb1e023e447988f8b1f1e)))) (q (q (q (ReplayFast.packedGroup 6 0x499465944459ace35341078d3a86db04941b6807c83ef2cac00389bc83eb07d41c382a3054e07da1f7d4870909035e06b83ee88734024354855f048510c624c809f0b4e212409d87510ead0bc602182f087f338cc0738de881af035c79c81d71b79035e0f280d687df3c3c76f81df1b210f3e2528b2a874b3c8c77481df1b2d005e5978b3314e2005c58e420b8816082c7f5838f9f420a0c740438d9ea2399c1418f6a83730ca43c687910e7e1afc5ef80a103710df604480ba869b00641a6434b869608ea1a6c49f28190d2e2b5855f02c50cce2f68ecc85d7279c12a89da85cf34e469d848485cb002c1f842d3886a018a15dc5f30bda04d20a0c4df02810a1e0f28d388283139c0a042738896334a122c0e1069508f606289da84774c9c0b1422183620b4a10dc98d047d06ce0d98607041106ee31d81ba83cf13d401941db9a6a08ea0a6c0070ee623e20a0c2bb04d61a4209acdc30489035e0ec8d9e811f007c4ed8a730925017e21a84ca80a3266c567849b065e2a9a00fc3db0eca01440ed814d07b6007c047814101ae017c2d5923d01da4fd400c81b108de48642f483ef0a1a0b4ca08860a80a30534047801f028250fc9f981db07b6035c02f85ab01da176c9fa813514e6006410d83ef050e031400381e706fa0ccc0288221047a14f42b68a3e84370534047801f028250fc9f985db14e6086a11ec007047a28ba110c0070871086e12380c505cd076e0a6808f07b6007c0a080d700be16ac0769021287e086c110827303b63772139c00707b629cc3d193f30f0240f4139837d137226dc86789ba82830f6c6f3413587b6053400f808f1b5e03fc2ce913f264a140453980c5000e006422c8161026a18a4939814113f105360038a7313da0534539801f018a0b9418a800707b627744f489eb23121f6480f903d13c60fe44ef40c5800e03144f642e784c60e3400382e7071e1cba172c3db0742076e2378764829b0f6c5399355074610d42d7834d079e1f3a00fc3db003e4d544158431086a16ac0a683a108fe0de41a3414d893e12ac0c682e50f9e48f200fc279000e0f6c539801903b611640ce8445098a1674069846f08e60654165823116ea2cdc81c8e4f074a0534175915f121e2fd451b8487003d0bae003894b17da28bc1e182ea871b001c28e852714d6270c1c693e7146910e621c88f51216243c486844f0a7a194c3a3423d847a28da1d2c3db08b2131466e8fed08de3e5a1d1c3a5074610d492c44a5804226d2251ca25004232ca102ce01040a38a224bcde91da6084475842d38a460b4a24ac973004223fa0fbc2ab03ed12461b9946f24d61e52246c299083d04f62848b8a805b19cc163813d151a00cc2468cc1005a325a246c147230a31d430b877b0f125224599413d828e123424887c3027a12b45eb844d230a31d430b8caf0ef61e2459994810c9632343189408827b12342488bd7028e0084117918518ea185c8c082f9194a1ddc3bd8b230f1225ec1328b330c92520429a813d191912460a38a25230a28a2246c6730a99120e029809a88f70474088823e88f3056c3c04477851a2c640c2447582ae056c210446984865252233c6f926810cce1aa8f7f1c0a3dec1998daa88cb0564853446397da252c1e383b119d91186a1e8146883b068c20e445f839a0df2136c175028d0306060938104da02bc55240e581ca0a0622f8e69050239aa22fc27f1b9d11769c18d5a885f051c342817487174e1c7f742359dea399c1428f6a826f04dc1458194845f10bc11a822f071606140ad81470056056c221c28d16310e2e2178235045e061407d828d028e05d4a1e86850716234a21dcf011cda0a147c9441d883a393472a442f830a05540ab8235045e519a1dec993015e26d21dac3b51cd901360a5804c82f705d40aa817a82eb05d478283bd1f4510a60a384219b8e3a4a1e8cf1d1fbe0a1473d43bd850a39ba1dcc019077a02bc21083d10772247a1dec429193e0ef44b9442987a20ee44b8442188520ef4210442d828e49945f6442980322b8c0578c9e884f21d46928d1f04fe349a210c019124202bc4b944138056051a0b6cee71cb20a0c76d40af815e104c14c8147058e005400389e9245a278a057c00713da02bc0b6441382da104c54684ec883f19cc163441585862972209c0af04c505260a48b54857331940038a0e84eb066c71041f7857207da036c4fd213100ee2ef931f04e9001603680050ba600ea208c007004232d2207ca21144a286450e845d1451102e7068dd9050638b2204d4c105b50866319844d109907fe0ff8218870f07fc68942e583fe0e1a012c02505c90b4616882e4818707fc0614405a52e0b921f7c3ef05c90a1e14382e4838707fc0e1440383fe335a02cc1ff00b10ff60ff93a887eb07fc98640b381660b921f9cc0305c900de01b82e487e307fc82f43ed83fe42821f5c1ff23750fa60ff909e879f07fc5c343bb83fe1e721dbc1ff172107de0ff81f683eb07fc0fa43b38f720b9215ec2bd05c90e5e0ff91a0872307fc841438983fe426a1bfc1ff1bbd0de60ff924c86ef07fc9454347868e0b921b5c1ff26310da60ff943086cf07fc3cf436383fe0dfa1adc1ff09d509f613e82e4866307fc7df432183fe350218fc1ff27550c6e0ff8d14862307fc617430183fe4c2a17ec1ff238d0bc60ff91e685db) (ReplayFast.packedGroup 6 0x71c2789071282202648e48095045e4a2407280eb02b63b4c09e841d025904f605e91c9013200f404a822f20e2071c27880e502b63b4c2ad80eb010219cc4c88584825b001c1178017028e0064163829903de06a47f584110042185c65940eb800e006404f849503460b8a072c0bd007a071c2789071282202648e48095045e4a2407080e501d6050c07c838f023e0b62075c007010208bc0a3801901d60e3c01880a90d8e1b2c82686b705ee0bec1ff812d1fc614ec1e7820c825b051c2ad85d320de3f9a075c081045e026400b8f8f1efa0e342ad8031053202a416386cb0ce61652072c09923924a2401e8095045e41c400380eb023e3ac40728ec481d717fc07c8c9481cb038400380bd007a41c404c91c9012a08bc01880e506ea03e408f8ed281cb020483a80a8817b005c0ad8ea6812b0dac03b4093802e30fc5c788ec80ef005c0e08f8f070a3822039c5b704f603bc0e5405d845e005c0a38289186206d404c823e802f005c04a821d0446085c0a3801900ee024c07d828d052a0174855836d034605740aa8129287a09fc0ba833b0279017600b8095042e087404980fb052201dc039805d058603046df409382b6025400b821d042e110c0ab815b012a0aaa03bc09500ba0b0c10e822f042e05dc0a3809302b6055c0af8b3702f601dc14582bf085a0ed203bc4b1032e0654962805708fa13340a780770279024e00b8095043a085c07d828d05220a54049815d02aa09fc22c4093812a01741618b37032e42ac0bd401780e6025402e82c303d2024c00b80070779024e04a805d003201cc16180ea80e737d40d2809309aa07d4039809500ba0b0c0f88661095e087410b8147025a1e040ad81570c82451c893828b01ca1a1c21380bc834b0174330825a8127025402e82c303e216fc009937d034a025402e82c303e216fc8938661095e024c6278df5025906960dd809500ba0b0c0f885bf224e19842578093189e24c4039821d042e051c0d280e48377025402e82c303e216fc33084af043a08bc10b86870846113a096c147025a0ef40578165165e4ad459440739bea01743308095045e06ec345846d03e2148c0fa821d095e0b0c11182170c82451c2df828b1262102c10485b10bce01cc67b42098a460e542a841bb83e215ac02e8095058605dc3438509048606ea0fac1f10ad6017404a822f02ee082431641f180ba19849f7417b812a08bc10b85f703ea00ca02ec095058e05ec31481f1043a088c10b8177054605241538157030a0db402e80fa854f0554151c095058e05ec15182a70c520fdc10e8461028e115485382971136085c0c2878102b600aa155c21d082507d62728fe51fc617247c540a580621e5c82780a4838700bc1c541a58c820a2c354418396ca02bc49f40ed828e35bc17382851a45025604a82c5071205ea04ac2c502f60b1415682ab06f202541bb8517001603b427386270c561a1c21980c2812b0de416282ad055606941648687086602540448183258e4b5c05d4095858a0b243438379055a0aac1538393189e4b1c0768931028e50f413f8094834b070c1c481c329e60adc0d281c382f60b120d2c1c3258e06920e1c2c907ee53cc3428687088a07d20bdc17b038608720bdc2a702f6051a272d3311f1e17142e98f9088b312c456c427f828e353c69c827f1a41105622c8e268573105415c4047808e4a0a115c269045510de21b920e89c707047bb4427884e051a269c28b04d2051c113817a890709942c6823e883b3b3c2e98eb083af075c24143a5828e0e946cd841d04fe076473e441d9b3609fc73081e51af9013617f804c8817051c00c841c835300640d181a8871f3f342e98fca871b3e3c7048f7d09be3d3213bc22f028e0e3420584d3071e52e426f87131cf209dc7cd438f871e051a26fc031010252e41ba883889a7020411781471fd63f4474188e329711336239950485031a2483442098c42188c10441dd938600845a741d5807a0daa013c0271b0505b653e80af1661039607281d502da077426641e3a71e41dc09241d58502078c0ea84d288d711ac23690a68927001c249447988f227021b0c00706c228fa101c0071fea1e0c39c948d04062702102c007040a12b225fc14700320f7c24380af034e26a417c83650935121e25f8a2487bf001c00d844b07be121a269ce611e660a0c7a04489891202bc50c44cf85520b12266cf211cba0a0c78144c783b21c8a22fc61d137505ce08b80ac812b05cc7f88485012a07e2211c3f7190908865e9802113b5059e1108167084508862a4899a8377446c11091270375052e27084d904ca152a0a4c14b029110b6a4e845e87bf10b40b283de897f051c00c8a1f097e28a2225ca25089632aa227cff1089e08fa262c1a7078a084a25fc365144112f601884fd06ea414a25cc02d144d12de00c8cb3005a149a249c493090d12d600384928897001c0a380190946112c5674205840a295c8828a0c895b294c0038caa840b00645178a4f10322fb2101c9b3131627120e0c6390382081470c94f30959070610882031f6e3d9c0a394f31fd6070402391f7071d12b60a381c10dae47dc2054431876210c2254c48505ce0a14690420b84160e32249c147003210ac0b29265256a32ca243c14700322b2c567899b16fa126a22ccf651b923f947a182b31e45113e049903a8897)) (q (ReplayFast.packedGroup 6 0xd40138017005d00d601a81fb008100d616486850d1208dc1628667004e005c0a3842f012608d4a7384cf2486021404592dd070202a405580ff0232045c1e8843b040238d478c8e5f0106031c19380350d9d02ae16482370d0a10a2054c2c9046e1a1400b8147046a009c79582010876045c2104085828e03b424284a91ad900be0b9802e80db048c0564027810a01b400b8019034602a40e680270592038c055848681c7038c04280a900fa009c9f68737223e46cc00c81a3039a277a071c0270592021400c81a30152073403e806d002e051c1128a2114be4fb431987330f121ef452780ab86220c1c0fc4027810a00640d180a9039a009c16180ab1442296ca6f8a0e8157009c16180850032068c05481cd0156128c2438a29089a18cc0aa8b6f0c1a192c2d1884a8157009c16180850032068c05481cd00fa02ac1018a0d14ae262c25640ab804e0b0c11780a900fa01b425080ab048e0ba439b911f23660d82055c01706ba086a013c019088e021400c81a30152073425c82c7053208bc03e806d002e038c10d90710156009c226801704a605e46d14027845e07340158017144a094c7048f8f1e9a36b40a1802681c7021400c81a3015207344f48247010a00640d180a9039a27ac09f802c8157051c4e08383138502a6075808580da00ac00b8de91d4e3624042829900fa038c71980a902fe3a4c1178ed329721c4c37e914111aa43648558ece815301b46f4802b1b1201f40778eb1044e01b400b82670da90216163806d1bd200ac6c482c5010a054471940858ce600ac6c4806d1bd202141138eb101de01f2042c22f1da600ac6c480171d4e01b46f480311d26021476a802b1b1201b46f4801911663b240788373037d02161598e9b21563b3c0f285c519e501b60158017003202a4042806d058a0b1c116822f0ce63a9c6c48e931d62519c769824909fe1be4381870f0d6e227c7ff8e330ba617242ea8ecf1daa1e64764406d853202a4042802b002e18bc116822f1d4e3a4ca338ed303d601b2054c62f04650216054862f045a00640d181470ab2055404286290586412c1da80eb00fa0734243836104a602ac4318e748157073400c82cb015603d2075c0191bea068a042c019034637d401580190346115470380a90c5e08b400b814700fa07340758085031a063c8cb84710d0e0b1ca0e9223058206cc284828d0f02077423c838303ed03ae0e6801901d60b2c0558a3f144a03d64428a5a81d71154117801702ee09040cc847307e502ae0e6814700320b2c0558a211476297c9e9898b057102ae16581cd00560a4407d84a5110a26e2054c1550c5e08b400c81a3028e05d421d809302ba02a405580eb00fa105c07492fd1c6903ae01581471bea0a340e680fb08be2702055c0a90126051c317822d0876005c11a8175045e0a140f085031d024d2c2ad86f90e1e07b414681c91cc502a604981470c5e08b400b823502ea08bc0158f2b1fd637cc2ad84ff04921be438781ed051a07247a340938056051c6cb8d7f050a3732036c02b1b1208bc1248ed280730444056402f802e30fc0498c428057051c017803902ae41e40368111005501b601780390226044483c8476807300bc0ad806d20f2055c0a38039026e00aa01cc15f005e056c83c803902ae051c749802b1a5a34bc146828f20e63a6c220807b06460cfc18a833d1d9e4d8c7648e330772204a036c15b028e055c0179079084100be017815b1bd100c600b82b100d900be0ab80eb002e02a411780ab006200bc0a3801903463a9c7678ed31d2600ac14684c71d3503ae0ab80eb02b604dc055841281d702ac23a814681cb3fdc16340a9813202ac00b82b1005e099a018c02f0156026400b803105624e7c0fc4031805e02ac04c8017045e08fc01885e904dd00c6017803100ae02a401f834900f502a600b8099045e02ac11f80a90be608bc04c80f9017b0dbc5e640a9802e026411780ab047e00bc1374031802e026411780ab047e00bc13785f3006202a400b8e371c6a390c724808109fe1242054c017013208bc055823f005e09bc2f9807d01ce056c7644031845e391c7ed80e700f900be018822f005e02ac00b847b1da500c601880ab0132005c15881f90bde09a2018c0310156026400b80a90562081c08e8e92815300c401780ab0132005c117823f07663c9c7f181071fb613e472380a91fd24dfc7a281d909a2119a054c0f5215901b6117823e806300bc0558099002e3d9c11782b1023a05fa017c0ab0132005c2b8821b03f2041c0908265006200bc77a8e371ec613fc3ef83730d5e1b2c35b946f1ed24dfc79681d91eca142c1a4907e805f02ac00b80990ae2086c0fc812108f600bc1b98ec8805f156c04080ab002e02642b8821b03f2041c01786c30d961c3c35b94a7053201b420f88a880db38d485686ff1e524dfc774402f8156005c04c857103f211ec07080a9005e3a4a018c0ab002e02642b8821b0242041c0fc847b01c203e405e803100da484405480811c6d01b600b80990ae207e40708ea70d961adc26f848d00d902f60558017013215c40fc8f611e3238fc2ad802f24221b0c38790ad0dfe3f3c9bf8f3a814b051c7c98f7d097a187c05240ab82b602f48e49289013200f404a822f20e2071c27880e51d623b4c7678ec50ab6174c01883750155039605e8081007a) (ReplayFast.packedGroup 6 0x53600b8d348297005c33140c9802e0322098c0170261052600b8ce88287005c152413f802e39ca09ac017026904f600b8f54826f005c57d412d802e08ea095c01703b5049e00b8e12824b005c3474103802e383a07fc0171f5503e600b8f7081eb005c34940ed802e1a42075c0171e19037600b80dc81cb005c0b140e3802e341206bc0171ee5033600b8d72818f005c6d440c3802e3862060c0171f6902fe00b8f36815f005c7dd40ad802e38ea055c21100e902a61078074814b005c6ac40a3802e4c4a000c0170001026e00b88a0812b05344a44093802e3ee2048c085002e1a6c0154085802e3dda041c007145502065fc83af17dd01de14c830080eb005c7db4071802e3b6202ec0170942313c21980c31a61014e00b85e30bda04547d58f771c763ed47dc81cf1b75013600b8fb08097005c68b4047802e30e2020c0172a2100d631780268063005c346402f802e3b02016c01729dd00ae00b8dba804f005c0db4023802e04aa010c01709c5006619190e6802f00ac00b802701c200bc011803502760084119819b02c2250c90184550dc200b400c829905860a84314827680330b1c01780210466089c013802b0046066c09280350276480c01681910596034405f816108aa250c3708b93028e00646fa828b039a103c10280311dae0a0c2008f9a806319fc34392c71b0d00b61138233033608bc94980e5032a4b14266904b00960a5c27081e28043008c017802702ee00841328031016209d41488035027600b40138023005e0084132803102ee4b0413e80cd00560b4c15f402d804e00bc0108265006202c40118177005a0a2c710402d804e066c0114021805a008401a813b004600bc11780270056051c0cd8943008e01342a887f3058e168c02081371cea0a441d289b5138227149f089b2809b00d409d80270046066c0a383b5026e10ea023cdf500450086011804d0042062201ac02d004600bc013802b1bea00d4123819b009a08cc09280d1008e014617589ae808f091c1178e57008e50d462e85f6809b009c011802f0336091c0158177006202c4710829101f626ba01ac027004612c4017822f01c200ac00b80351ece350c6d38e671e9a11941138f2d03ae3bd201ac027004600b401780e1005600d4116822704ca01346bf89431bb2397c2a88081020639f2026c02700461fcc163802f045e09940208687044e08b425880e1005605640268dcb1aca38a4793808102063f8c29284a700e101360ac8027005e08bc01187f3058e0994020822d03362e4c6fa802b009a065c0c98127052611f4148802f004e09940198227045a008c25880e10056005ca658441212a10542e284f31c9236547158f290106070a026c02f004e0994019802302ee0334068810f0292079c2de80711fba17447f24041833613342698194806b009c011802d096200bc11780e1005639b47c78d4b08ca156c01a823320e22f947048081014900d66d68f3100a603ec04d8f00805b006404880238046265401180af13b5008e00c8447000e00bc01680230586095a011c035028e1e943bc901f234e008c0038bd102de0b1a01ac02f000e006401a4023800e00bc00c8023006b112c5678cb3096e0b0c6348a8b002a3302011c007005e08bc01380170032008c29a803504ca086c02081a7009a00b428e404d803200bc0d3800701320b0c0b38b3e8083009c017809904ca051c197806f02ca04640208b3f000e08bc0bb80190036329c11c862c8083001c0a3801906ae05f437390dd0f121de432487a50c2e32d201ac147004614d4197802f004e00ac00b817708560144018814b006a154422a804d00ba01bc0b281550216010416388cd02e211ac6af8b55212e018a028c0270032026402e806f02ca01440aa8b6f0c1a19243db87bf21ba447c0be87a50932025a02ec007028e00640d38213159a123c22684c525fe49e43bc863321f60be49f280150a3901461ab8007028e00640b2817d21ba1bb43bc87d30f4a32d41bd86170ce9008e015803500a20b1c01186290306373479581e51fcd008e017802b0316009c1fb845502e2008c1328033214e14e40514023805e08bc013802b002e05dc10d80fb004609f2028c02b006a062c01780070586059c03a805107ee115400a90a701820b7406b4051800e00bc0138ac900a2017429c8265159901d6003802f0586059c01a822f004e005c03781550082120c25a4041805e009c00a8b6f00361834247844d22ea1de43bd90dd0f1205f4a448099006609940184035805e001c0138147003207dc21287a516fa00b422681550ef62ca40b68b6f0f1200543069249166500be01a802f002e010401a8155005e005c1b4817e80831b5c0fc4035808200d49838041005e005c0bf4041858a010415082a9005e0b243338027002e05dc03b86890d0a02140de93ad056238741408681012a144c59e800b001a10e4a6892dd00ea0f7c11e4085859201dc34282c5004e05dc08580850b0e43a45b784be810b0b2403b86850056009c02093070126048c0a383d1002e00bc16286670d120aa404285630722061c195810b05425344288941903320d54249848880ef0b1401782c9004e005c0fc80770c8a042ca5b8419151a43a425f4041805e0b241628667002e01040fc8077296e005c105814680831a24198842e806b005c056402f87ea))) (q (q (ReplayFast.packedGroup 6 0x6649e182af02aa09b201ac043093e11bc01a80a8810705e402183a9093e11bc041808b00aa00cc02d8053241a47041bf825d020e04f41aa408b80fa18bc051934507f1020e021849f08de00d601a83a900aa00cc02d8053241a4704065810102b1014e00e80830782025a021c04d0086008c09082668087010c02980990041014e02680430132008c0ea80710be204840994043808618bc01181150099010e24f80530086068c6f440438086127c11040538116042402984a11c46053403883330a323b342898e271c3e0f9400e832907fa35d2029c07d1c12092c0c24043808601f4317824d1c12099c021c0c3011a01540bc8043264a1a0c020404380aa12840bc80310a32010c1f5805500a60132046c033049e046a045c2470235021e12b89ea810b0f5400e4081834201f2036c45b003901762b281fd07e20b542344005800a00ca02ac265005b00bc08e80228053013406180bf015a021406085d7025d008e02e8267004605f402e4027880e2782011c06d0046009c014805500b9008e014805d004600b402ac5f10bde005a016c02304560172011c05d04d200a4011801700ba17ac03a802d0056023407980ff0182030c05f809303720d7a011c02300ea00b402e850d04ce071403685f3018602fc049804d00aa039c056406d84d20172016c05d20aa099c016806d00520c8400b402d80ba00a413483210be2005a014c0290c8a0204022837d00590206322802700531914288802929a2027404380810066022c17f801d081a065c29b8186811700a404580a101d6031c91540a180520b7a04ec51100ba00a472840878a220c0c01482df01d6031c043408b8052021e099805c8053020402e85f10bde20ec01480fd0a32028a014c5f10bde00a406080a5009a00ac195801d086e114c56c408180ba094404080870be217bc3fc408785be097c1b1835b01d6031c10f4081a4860fdc12880450a22017421e8319062e0cdc19a808105be0d6c075826b07d902060e9802880bb02740778081008a0944288924308a60fa405d80df010e022c02e80b701e210f418b83370142313c066405d85be097c135805c81e302740778081016e1fe418d809a816f0274077808104a20f9405b408181e2042c000405b80b60202085c0f101de0b7c07880ef04be044c07780f101d6005c08591b128b9044e089810b01e200cc077809d07c6097c00e819728ba14dc69b81368227027411b80ee81e3042c077809d01b200741f280f102f1042e317809c81e30c6c00b40ef813a05e49928040813b027401040eb893e0002066c6f105b50286238856104d6102204ec14d013a3b34038409d8142027406683e5003a05e482d80d8819b04a417e85fc818f46c400040a18a0e159404e8397025217b4a68409d80fa03bc06380cd049a02740508a1a81d3476400e40b780fa0214015817901d20bc40564029811a00a400e80c100560cac026408d818200ac0ef80be80530c8c00b85c3011a03841328645018203ac0158029017d0236133807d018200ac05f804d01e2030c114808d01d602dc03a40fd85ca4192079c32320b60582014c4f900520c4a073c10b005d03660c48160802f0d5400b40b587ca007202cc12b03a202d402c4095826a508c095408f862a0072037c629015d01ae250812480bf2b1c00389a080af382c02b80e701e638e202bc41b1c85007e1ed8a7302be015c035808f012a044c00f805f04ca04d407e81b50222167c415819700de0e84237813880df065c2ce8279062a007414e806f04260be424d80d903660e7202fc3db011e02540af805700d6044c2018379026a0edc08e805e8227039408980dc811f04b400e80e100d6015c0af83db011e115c18a944b053d04b619180e100d6015c0af8bad011f023c06e407f853204b2035c08f07b640f402b815f01ba0f6c0359201008a0c5414d406ba8f2007402b815f01ca00ac035826503220252035c05702be037407283db006a059c080811706560c9c03f85e900d5015e0dd801d00ae1dcc04a81830309015e0d7846f07b6015c1d0831d0379015e02b81bd807a06ec3b9807a837706bc24e851907b60c5422b947925120d4209cc2790b3a4f2c037801d04260be428e8139093506ce8768748802f005c00e41af87b61d920afc15f036606bc2f083db037506be1ed81b30bc20e8c66e81af020a11bc1cf831d21f217bc03d803d011e04aa0afc3db0986057c1ed81b30bc206ee87c801d207a52440bf41b387b606cc9f9801d207a524400b41af8996132421a8398835b06bc0d681b78f0206120dac0fd022201fa0d9c3db0db506a630b81468283127c3e7814103f901e603c801c834b0d5400e415188de11fc0764003800605420cbc23117ad046e08d8dfb25d9046e7588ec9023637a20cac66701d9050e0bb81428323019c0c2418f89da2ee200ec01d1795063602680c306e203fa0c4c5ed02fd060e033802a81df021407780c282ff03fc0158327009905f608b802e81072cd41e283cb010505ee13194d3030905e604d80a9810a02a4075417586360082084c1c11c11005e00b810882e7005c1eb4171802e0d2a05ac017016905be00b83ee82db005c15d4141802e05020b3c01707a5058e00b83ba82c3005c2be415d802e0bb20acc01703fd009600b802482a3005c168414f802e1012034c01700d1) (ReplayFast.packedGroup 6 0x14c039818b1b0235841438d06801741c4017800d019a032c09a84db0a22025c00580110129002e838802f001a0334065813509b6002c0958511012e00242f1805d017e032c066816d036e0fdc05584550522039c6ad801e801b00b4006800f0126142c0158196801f0024006802d20e2217c04b84d500310036016800d005e035c258907107ee11540078009008a029c00fc16d030a00dc00c400f805a003401780d709b6003c05380df042a007c2f5831d09ba0354166829100c500b60ad802e805750ec0c240198032061200fc21509aa4554838818500f600660e98172801f41c4044400da0e2007c0078033005600b40068089026a039406880b122aa0334064400d803e41c4015800f0066127c25583a905e615c42888215012e002c006804500920fdc0958c57032e183433e8147027e03cc82582b5055e05bc00c80d08057003c01983a905e6091c01585710a22085404b804918ae065c30680f2805700ac00f813d042900ae838804501ba002c00f849f0056135c28a94f703f900ae838804501ba002c00f849f0956025c1fb819502920b3a007c01f093e026409e8215012e002c0078451028201ba00fd07100ea00cc00f80c30056022416a82150012002c022803f01e900ae03a80330186007c25590710be60614033802b0012002c022803f01b605cc03480e303a61304862402b842a023428a849d08a24ba40158153224903d606d81f2811304d40728045011103ce29b9209069d03260db90f7033d01d62e18087075241c41798075042a025c022849d08a2032412381850a7602f42ba83ab28fd01d628880750aea02f204ac0cd019604d42888094815b03c49ba80ac80ab015401940c1832e14e4060405185ae063a020c0410065000e001805081e3000c12240e7800608f2050c00301ed027e00189ec811f000c4f140858006265201cc50d02d900de86281728033000c00c401b8006276a00cc25913b5001e29e81968007001c5e68085000600e400c84b302d2052c00d817700060d341388036810b00e40018085013e0674047409f80724ba40014085800600e424e80a08033000c01c849d08a212ac0438357017a00640198575032e051c9f280750fa21a7497386eb0eb9006605e8019010a00e2047c003000e009c2188a94810b000c24e84510986030c0038027086246ac54a406fa5e64b5c06e401980de000c00f8033010e00e424e8451000e2f342ba807525ce530462b80191e3d01be001801f0066021c01c849d08a205dc25584b3000e02140478bcd0aea006c03a941729821a7424080e68073051c01c806f0066001c0cb842b234e1d9c3e693e5179901be0038bcd000612cc01c801b028e021c19c860d069a15c421580f1013e01ba078c00301df127c050406f807200cc0038bcd079201bc0cb40a181024d32037c145089246741774039800612cc003801b035600e45b2806e80fb2a340c7404f803e00ca012c5c300f90076237847f01e9000e0038bcd000e088454a8bd300060ea41e383c5077e0eb403c803300da009c02a808f01060bcc5eb87a5004a2f4400e85192372011405080868007001c5e9848f044212ec3bc90dd152a0594001802501de2f42012c0330ef243ec3bb8007004a063c8888bdb02862f5c5ec8d2b028d000e0038bd304422a543bc90dd240e04ec0b294b502ee03c45e88455009e021c55e800281e31de486e816501df466c0a340ed81ae00ba075c299029d0226044936a81cf09c41cf40b5816a0692070c0b50065007600e90f1010501ee070807a81bf038437940a781c2029a06dc0e101b5035e07081a280fb0384137405780ae01f205ac0b500f901e603c807c81a30f7403e40cf821a01f2066c11900f9032e091807c818f043c03e40c387ce01f205fc11f00f902ee067807c816f034403e40b1816201f2059c11100f902ae0cd807c8153041403e405580aa01f202ec1b100b900de0108036814b4de422e40a3804202ca050c02102b9027601082de813700843e740998042060203dc32300f5025e191830281270c8c184408d86460c12045c3230aa100761ac801c81070d4c00e40738686007202cc3450039015e1ec801c80a70cd400e404b86820072021c453003900960128087032e001c5d28007230a2a345ed4025800e21640108667004a000a020c3e1003900e60108346800b17e40024035825201f2016c03f005a1454185802102ee000a016c031103e055c5b74021806a00e401080ed0cce00b40b18040805b00b401cc02303aa00d40218d37007100b601a8021005a04c2021c02100b100e611b804b006b09a402a8266805b0e1c0764021804200b402984a1006a14640218057007201cc00e8083064a040c05580f88107035c055812680e7010c029805700460084237849f0072125c08283a92382016c038c5ff006500e6029803500460084992803880af00d402981748043014c31782670041014e25080350086127c237868300a601f43178071003a099c03e85190752053476680570bfa393c18f836900e6118a02bc14d05fa015a038c3cd0786025a029c49f006a01c423780430a26014c990814c80a70ea402a837f0066016c906805280e308dc01ac043093e11cc2378083006a1a0c0458071022e026a038c0a300e24d1402a803300b64704029408b8c5e068c0518071268a)) (q (ReplayFast.packedGroup 5 0x65c05e8013004500be01780bd00260132017c019005e000603c8000805f0044043849f01d202f40098ec900320202012c0bb281d008601c8ec8802319cc002c087000a06a40cb4005815e001428492230021001600281848033006c0108019004a0c3a010c02f02b60002007d22f0efa1eb43bd8789089a00ec007864d0c9215c42cf86310c6618343568031006900260108009010d00160608004807300e4002404180d20012012c025000900fe02d8004807b05ec00240038006001201dc03b000900de1cd8004806b00fc00240339bde0012000c001000900b619680048057208c00240298eb60012013d45b0009008e50a8004803f14e4002401984b2001200bc2550009004e1e0800480234244002400f8bba0012004c0050092011a002c01b0012111c017819d017a00140048447009e009c1d8800f013e031404280f126ea38f472180110082011405c80868013065c00280090f7e447c8d980bc8013005c0028013017a0f1c91d81470c1a2d6430b808f0012021a00bc44d001e492404f4013813e003e6fa8005001e013c056400f81da0012006c44d00ca01e440c83bf030a1dec29e86e5226e49e2002c005005d0026250804a800b051c055800d01ce003c0cb80091ba2021c002801f06ca0864306806b011d003e04f800d800a01f2004c081088d001602a8009004602cc0028135005604aa002c0550012008c05980bf063e00140ea8130800b00ac03b800480130024006800f030a005c0598012802f01540484013817e063405e400f80aa41c476880fb03090026006852900aa002400980e100660982004c00d0a52074c0308009271e0334029800f002e0984285817e802f0fdc0218d80801f0034878817f001d004e2949077271e00d2006c055005a005c059812b026a018c009800d26fa00a400b400d80aa005c05f800c802f01b4016801909ce0fec26c805500e602c402a807f036e005c92187f9042a010c21f843d15b100b68388067017e0154038803d284d006600c800b019a038402a805d0269006602a81ad002e41c402c8019005a01bc01b8d370069016602c800480e703ac01a406f802e41c40db812b0a621fe2014c0a9016602fc02a802880db002c033c16100cd00e62e19388806700e401940698b86022a033c0b50065018e14c941e80bb036401940038b86000a02cc29902e1014e14c80a48097063c05180328093170c04e4045831e026c019403f8b860282000c5c3000100de14c923c805b0af4019402b85320d9a00fc667031d0066170803280230a6416e400f80da01e4041400d8bfa00ca005c185001601cc02c907102e641c4005804b00b2) (q (ReplayFast.packedGroup 3 0x126a003c009000a00bc005802b0ef61b940188019006a00e43068185002e001c01b80330076167c2b8830d003a0e9c06380f8801f00040d3802b0ef60064008849b005a017c01780cf030a0014015877b0dca00c400b8007006e00cc01d859f0ae20c340a883a6800300640004003807a0054223803f032e006c0c28003003e009c028800e802b005400d8196802b065c0028019005e015c00a808f0052051a01ec005003203ba006c00d0179006e01e801a807709cc05e402d805a02f2014c0290179009e013801a8073228c05e403585ea02f2018c48b0179005e00b801a8027004c05e40118022021c011c4a108aa) (ReplayFast.packedGroup 2 0xc01e8001000e111c00c80ab001602dc069819302d612040028009006200640cb800d06da02c40188019030a010400b8037035a167c0128b54800b00140188247030a00cc2b881488017004c00c80ab0041001e0008013001e00840028001034e00ac3bd80070046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30040 : (runProg 6 (evenMask 217) (s30040,get4 s30040 0) p30040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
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
  intro h16 h23 h30 h64 h76 h78 h87 h90 h91 h92 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u27 := (R u91 Z1360 91)
  have u28 := (R u92 Z1413 92)
  have u96 := (R u92 (R u91 (R u76 Z1445 76) 91) 92)
  have u84 := (R u92 (R u91 (R u76 Z1447 76) 91) 92)
  have u124 := (R u92 (R u91 (R u76 Z1449 76) 91) 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u75 := (R u107 (R u91 (R u76 Z548 76) 91) 107)
  have good : Claims4 f s30040 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4048,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1096,(R (R Z5125 u78 78) u90 90),Z1096,Z1096⟩,⟨Z2175,(R (R Z5572 u23 23) u87 87),Z2175,Z2175⟩,⟨(R u49 Z2902 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4451 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1316,(R (R Z5208 u23 23) u87 87),Z1316,Z1316⟩,⟨(R u109 Z2326 109),(R (R Z5753 u96 96) u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3193,(R (R Z7289 u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z382,(R Z4759 u78 78),Z382,Z382⟩,⟨Z1777,(R (R (R (R Z5330 u23 23) u84 84) u87 87) u96 96),Z1777,Z1777⟩,⟨(R u49 Z2530 49),(R Z5869 u124 124),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3495,(R (R Z7433 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4872,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1996,Z5477,Z1996,Z1996⟩,⟨Z2756,(R Z6766 u16 16),Z2756,Z2756⟩,⟨Z3763,Z7674,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4170 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1128,(R (R Z5152 u78 78) u96 96),Z1128,Z1128⟩,⟨(R u43 Z2214 43),(R (R Z5600 u90 90) u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2978,Z7023,Z2978,Z2978⟩⟩,⟨⟨Z263,(R Z4586 u96 96),Z263,Z263⟩,⟨Z1493,(R (R (R Z5232 u23 23) u87 87) u124 124),Z1493,Z1493⟩,⟨(R u109 Z2361 109),(R (R Z5771 u96 96) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3237,(R Z7325 u16 16),Z3237,Z3237⟩⟩,⟨⟨Z398,Z4779,Z398,Z398⟩,⟨Z1833,(R Z5369 u84 84),Z1833,Z1833⟩,⟨(R u49 Z2588 49),(R (R Z6230 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3553,Z7481,Z3553,Z3553⟩⟩,⟨⟨(R u76 Z821 76),(R Z5066 u78 78),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z2044,(R Z5507 u124 124),Z2044,Z2044⟩,⟨Z2795,Z6801,Z2795,Z2795⟩,⟨Z3821,(R (R Z7729 u64 64) u128 128),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4244 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1145,(R (R Z5170 u78 78) u102 102),Z1145,Z1145⟩,⟨(R u107 (R Z2241 u75 75) 107),(R (R Z5625 u90 90) u102 102),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R u107 (R u91 Z3044 91) 107),Z7158,(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨Z309,(R Z4648 u102 102),Z309,Z309⟩,⟨Z1518,(R Z5265 u124 124),Z1518,Z1518⟩,⟨Z2479,(R (R Z5787 u96 96) u124 124),Z2479,Z2479⟩,⟨Z3359,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z476,(R Z4810 u124 124),Z476,Z476⟩,⟨Z1874,(R (R (R Z5394 u84 84) u102 102) u124 124),Z1874,Z1874⟩,⟨Z2651,Z6436,Z2651,Z2651⟩,⟨Z3635,Z7559,Z3635,Z3635⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R (R (R Z5085 u78 78) u84 84) u124 124),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z2061,(R (R Z5537 u23 23) u87 87),Z2061,Z2061⟩,⟨(R Z2839 u87 87),(R (R Z6868 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩,⟨Z3864,(R (R Z7814 u64 64) u128 128),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4396 u23 23) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1225 u23 23),(R (R Z5187 u78 78) u124 124),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u45 Z2301 45),(R (R Z5709 u96 96) u102 102),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3134 109),Z7210,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z353,Z4704,Z353,Z353⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5292,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),(R Z5828 u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3418,Z7405,Z3418,Z3418⟩⟩,⟨⟨(R u76 (R Z613 u75 75) 76),(R Z4836 u90 90),(R u76 (R Z613 u75 75) 76),(R u76 (R Z613 u75 75) 76)⟩,⟨(R u45 Z1899 45),(R (R Z5424 u23 23) u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2712 113),(R (R Z6686 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3691,(R (R Z7617 u64 64) u128 128),Z3691,Z3691⟩⟩,⟨⟨Z1001,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1001,Z1001⟩,⟨Z2092,(R (R Z5553 u23 23) u87 87),Z2092,Z2092⟩,⟨Z2867,(R (R Z6923 u16 16) u30 30),Z2867,Z2867⟩,⟨Z3886,Z7843,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4128 u78 78) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1102,(R (R Z5140 u78 78) u102 102),Z1102,Z1102⟩,⟨Z2180,(R (R Z5576 u23 23) u87 87),Z2180,Z2180⟩,⟨(R u113 Z2937 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4514 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5214 u102 102),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u45 Z2330 45),(R Z5757 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3204,(R Z7296 u16 16),Z3204,Z3204⟩⟩,⟨⟨Z386,(R Z4764 u78 78),Z386,Z386⟩,⟨Z1781,(R (R (R Z5335 u23 23) u84 84) u87 87),Z1781,Z1781⟩,⟨(R u113 Z2550 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3501,(R Z7456 u30 30),Z3501,Z3501⟩⟩,⟨⟨(R Z748 u16 16),(R Z4882 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2020,(R Z5483 u102 102),Z2020,Z2020⟩,⟨Z2764,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2764,Z2764⟩,⟨Z3773,Z7679,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4175 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1133,(R (R Z5156 u78 78) u96 96),Z1133,Z1133⟩,⟨(R u43 Z2221 43),(R (R Z5608 u90 90) u96 96),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z2995 u90 90) u124 124),(R (R Z7033 u64 64) u128 128),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨Z270,Z4596,Z270,Z270⟩,⟨Z1498,(R (R Z5239 u90 90) u102 102),Z1498,Z1498⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5775 u96 96),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3260 u128 128),(R (R Z7334 u16 16) u30 30),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z402,Z4783,Z402,Z402⟩,⟨Z1853,(R (R Z5376 u84 84) u96 96),Z1853,Z1853⟩,⟨(R u113 Z2605 113),(R Z6264 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3589,(R (R Z7487 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5070 u78 78) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2049,(R (R (R (R Z5513 u23 23) u87 87) u90 90) u102 102),Z2049,Z2049⟩,⟨Z2815,(R Z6820 u30 30),Z2815,Z2815⟩,⟨Z3827,(R Z7777 u30 30),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4279 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1212,(R (R Z5175 u78 78) u124 124),Z1212,Z1212⟩,⟨(R u43 Z2245 43),(R Z5637 u90 90),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7171 u64 64) u128 128),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z328,Z4676,Z328,Z328⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),(R Z5271 u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,⟨(R Z2485 u128 128),(R Z5795 u102 102),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3378,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R Z4816 u23 23) u87 87) u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1879,(R Z5406 u84 84),Z1879,Z1879⟩,⟨(R Z2675 u124 124),(R Z6460 u30 30),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3653,(R Z7569 u30 30),Z3653,Z3653⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R (R Z5089 u78 78) u90 90),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z2065,(R (R Z5541 u23 23) u87 87),Z2065,Z2065⟩,⟨Z2844,(R (R Z6877 u64 64) u128 128),Z2844,Z2844⟩,⟨Z3874,Z7823,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4408 u23 23) u87 87),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R Z5191 u78 78) u124 124),(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96)⟩,⟨(R u45 Z2312 45),(R (R Z5714 u96 96) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3143 109),Z7227,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z359,Z4720,Z359,Z359⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z5300 u124 124),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z5836 u102 102) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3455,(R (R Z7410 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R u45 Z634 45),Z4857,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1939 u102 102),(R (R (R Z5428 u23 23) u87 87) u124 124),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2719 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3712,(R (R Z7631 u64 64) u128 128),Z3712,Z3712⟩⟩,⟨⟨Z1042,(R (R (R (R Z5112 u23 23) u78 78) u87 87) u124 124),Z1042,Z1042⟩,⟨(R Z2096 u102 102),(R (R Z5558 u23 23) u87 87),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2873,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2873,Z2873⟩,⟨(R Z4000 u90 90),(R (R Z7850 u64 64) u128 128),(R Z4000 u90 90),(R Z4000 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4150 u78 78) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1111,(R Z5144 u78 78),Z1111,Z1111⟩,⟨Z2202,(R (R Z5580 u23 23) u87 87),Z2202,Z2202⟩,⟨Z2949,(R Z7003 u30 30),Z2949,Z2949⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4558 u96 96) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 (R u91 Z1391 91) 92),(R (R (R Z5222 u23 23) u87 87) u90 90),(R u92 (R u91 Z1391 91) 92),(R u92 (R u91 Z1391 91) 92)⟩,⟨(R u45 Z2334 45),(R (R Z5762 u96 96) u102 102),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3208 u128 128),(R Z7305 u16 16),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z390,Z4769,Z390,Z390⟩,⟨(R u43 Z1792 43),(R (R (R Z5339 u23 23) u84 84) u87 87),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2554 113),(R Z6066 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3519,Z7464,Z3519,Z3519⟩⟩,⟨⟨Z764,(R Z4901 u124 124),Z764,Z764⟩,⟨Z2028,Z5489,Z2028,Z2028⟩,⟨Z2775,Z6785,Z2775,Z2775⟩,⟨Z3799,(R (R Z7686 u64 64) u128 128),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4184 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1137,(R Z5161 u78 78),Z1137,Z1137⟩,⟨(R u107 Z2226 107),(R (R Z5612 u90 90) u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2999,(R (R Z7059 u16 16) u30 30),Z2999,Z2999⟩⟩,⟨⟨Z285,Z4616,Z285,Z285⟩,⟨Z1506,(R Z5245 u90 90),Z1506,Z1506⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5779 u96 96),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3322,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z414 1),(R Z4795 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1862,(R (R Z5380 u84 84) u96 96),Z1862,Z1862⟩,⟨(R u113 Z2617 113),Z6300,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3615,(R (R Z7511 u64 64) u128 128),Z3615,Z3615⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5075 u78 78) u84 84) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2053,(R (R (R Z5517 u23 23) u87 87) u90 90),Z2053,Z2053⟩,⟨Z2821,(R (R Z6838 u64 64) u128 128),Z2821,Z2821⟩,⟨Z3831,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4370 u23 23) u87 87) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1217,(R Z5179 u78 78),Z1217,Z1217⟩,⟨(R u107 Z2269 107),(R Z5645 u90 90),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3105,(R Z7177 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z335,Z4687,Z335,Z335⟩,⟨Z1582,(R Z5275 u96 96),Z1582,Z1582⟩,⟨(R u49 Z2495 49),Z5807,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3388,(R Z7392 u16 16),Z3388,Z3388⟩⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4823 u23 23) u87 87) u124 124),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1884,(R Z5411 u84 84),Z1884,Z1884⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R Z6532 u64 64) u128 128),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3671,(R (R Z7587 u64 64) u128 128),Z3671,Z3671⟩⟩,⟨⟨(R u91 Z982 91),(R Z5097 u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2069,(R (R (R Z5545 u23 23) u87 87) u96 96),Z2069,Z2069⟩,⟨Z2852,Z6889,Z2852,Z2852⟩,⟨Z3878,(R (R Z7832 u64 64) u128 128),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R (R Z4412 u23 23) u87 87) u124 124),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R (R Z1253 u84 84) u96 96),(R (R Z5198 u84 84) u96 96),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨(R u109 Z2316 109),(R Z5740 u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3151 109),(R Z7263 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z366,Z4732,Z366,Z366⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5308,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,Z5843,Z2522,Z2522⟩,⟨Z3462,Z7419,Z3462,Z3462⟩⟩,⟨⟨(R u109 Z663 109),(R Z4861 u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1956,Z5455,Z1956,Z1956⟩,⟨Z2734,(R Z6715 u16 16),Z2734,Z2734⟩,⟨Z3735,(R Z7653 u30 30),Z3735,Z3735⟩⟩,⟨⟨Z1076,(R (R (R Z5117 u78 78) u90 90) u96 96),Z1076,Z1076⟩,⟨Z2100,(R (R (R (R Z5563 u23 23) u87 87) u102 102) u124 124),Z2100,Z2100⟩,⟨Z2882,Z6938,Z2882,Z2882⟩,(R Z4018 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4158 u78 78) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1124,(R (R Z5148 u78 78) u96 96),Z1124,Z1124⟩,⟨Z2206,(R (R (R Z5584 u23 23) u87 87) u124 124),Z2206,Z2206⟩,⟨Z2960,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨Z247,(R Z4570 u96 96),Z247,Z247⟩,⟨Z1466,(R (R (R Z5227 u23 23) u87 87) u102 102),Z1466,Z1466⟩,⟨(R u45 Z2338 45),(R (R Z5766 u96 96) u102 102),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3232 u64 64),(R Z7312 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z394,(R Z4774 u96 96),Z394,Z394⟩,⟨(R u107 Z1819 107),(R (R Z5348 u84 84) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),(R (R Z6098 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3545,(R (R Z7473 u64 64) u128 128),Z3545,Z3545⟩⟩,⟨⟨(R Z776 u75 75),(R Z5062 u78 78),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z2035,Z5498,Z2035,Z2035⟩,⟨(R Z2784 u102 102),Z6794,(R Z2784 u102 102),(R Z2784 u102 102)⟩,⟨Z3813,Z7716,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4200 u23 23) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1141,(R (R Z5165 u78 78) u102 102),Z1141,Z1141⟩,⟨(R u107 Z2232 107),(R (R Z5616 u90 90) u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3016 43),(R (R Z7117 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4632 u102 102),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1514,Z5261,Z1514,Z1514⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5783 u96 96) u124 124),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3351,(R (R Z7362 u16 16) u30 30),Z3351,Z3351⟩⟩,⟨⟨(R Z455 u75 75),(R Z4800 u90 90),(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1867,(R Z5386 u84 84),Z1867,Z1867⟩,⟨Z2646,(R (R Z6346 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3619,Z7541,Z3619,Z3619⟩⟩,⟨⟨Z904,(R (R (R Z5080 u78 78) u84 84) u102 102),Z904,Z904⟩,⟨Z2057,(R (R (R Z5532 u23 23) u87 87) u96 96),Z2057,Z2057⟩,⟨(R Z2835 u87 87),(R Z6854 u30 30),(R Z2835 u87 87),(R Z2835 u87 87)⟩,⟨Z3860,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4382 u23 23) u87 87) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1221,(R Z5183 u78 78),Z1221,Z1221⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z5649 u90 90),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u45 Z3115 45),Z7188,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z348,(R Z4698 u124 124),Z348,Z348⟩,⟨Z1614,(R Z5282 u124 124),Z1614,Z1614⟩,⟨(R u113 Z2508 113),Z5816,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3394,Z7399,Z3394,Z3394⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R Z4829 u90 90),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1888,(R (R Z5420 u23 23) u87 87),Z1888,Z1888⟩,⟨(R u49 Z2687 49),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3680,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3680,Z3680⟩⟩,⟨⟨Z993,(R (R (R Z5104 u23 23) u78 78) u87 87),Z993,Z993⟩,⟨Z2082,(R (R (R Z5549 u23 23) u87 87) u96 96),Z2082,Z2082⟩,⟨(R Z2861 u64 64),(R (R Z6916 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩,⟨Z3882,Z7837,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4420 u23 23) u87 87),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u91 Z1292 91),(R Z5204 u84 84),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u109 Z2321 109),(R Z5747 u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7277 u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z378 u16 16),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1755,(R (R (R Z5313 u23 23) u84 84) u87 87),Z1755,Z1755⟩,⟨(R u49 Z2526 49),Z5858,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3488,(R Z7425 u30 30),Z3488,Z3488⟩⟩,⟨⟨(R Z693 u16 16),(R Z4866 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1965,(R Z5473 u102 102),Z1965,Z1965⟩,⟨Z2750,(R Z6739 u30 30),Z2750,Z2750⟩,⟨Z3759,(R (R Z7666 u64 64) u128 128),Z3759,Z3759⟩⟩,⟨⟨(R Z1091 u87 87),(R (R Z5121 u78 78) u90 90),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5567 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2889,Z6959,Z2889,Z2889⟩,(R Z4040 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4122 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1098,(R (R Z5126 u78 78) u90 90),Z1098,Z1098⟩,⟨Z2176,(R (R Z5573 u23 23) u87 87),Z2176,Z2176⟩,⟨(R u113 Z2921 113),(R Z6973 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4452 u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1317,Z5211,Z1317,Z1317⟩,⟨(R u109 Z2327 109),(R Z5754 u96 96),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3201,(R (R Z7292 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨Z383,(R (R Z4760 u78 78) u102 102),Z383,Z383⟩,⟨(R Z1778 u102 102),(R (R (R (R Z5332 u23 23) u84 84) u87 87) u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2531 49),Z5871,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3496,Z7439,Z3496,Z3496⟩⟩,⟨⟨Z724,(R Z4876 u102 102),Z724,Z724⟩,⟨Z2006,(R Z5478 u124 124),Z2006,Z2006⟩,⟨Z2757,(R Z6767 u16 16),Z2757,Z2757⟩,⟨Z3764,Z7675,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4172 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,(R (R Z5153 u78 78) u96 96),Z1129,Z1129⟩,⟨(R u43 Z2216 43),(R Z5601 u90 90),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2989,(R (R Z7026 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z267,(R Z4588 u96 96),Z267,Z267⟩,⟨Z1494,(R (R Z5233 u23 23) u87 87),Z1494,Z1494⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5772 u96 96),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3252,(R Z7327 u16 16),Z3252,Z3252⟩⟩,⟨⟨Z399,Z4780,Z399,Z399⟩,⟨Z1837,(R Z5372 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3557,(R (R Z7482 u64 64) u128 128),Z3557,Z3557⟩⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z5067 u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z2046,(R (R (R Z5510 u23 23) u87 87) u90 90),Z2046,Z2046⟩,⟨Z2804,Z6803,Z2804,Z2804⟩,⟨Z3823,(R (R Z7732 u64 64) u128 128),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4252,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,(R (R Z5171 u78 78) u102 102),Z1146,Z1146⟩,⟨Z2242,(R (R (R Z5629 u90 90) u102 102) u124 124),Z2242,Z2242⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R Z7162 u64 64) u128 128),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨Z315,Z4656,Z315,Z315⟩,⟨Z1554,(R Z5268 u96 96),Z1554,Z1554⟩,⟨(R Z2482 u128 128),(R Z5789 u102 102),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3372,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z477,Z4812,Z477,Z477⟩,⟨Z1875,(R (R Z5396 u84 84) u102 102),Z1875,Z1875⟩,⟨Z2652,(R (R Z6446 u64 64) u128 128),Z2652,Z2652⟩,⟨Z3639,(R (R Z7560 u64 64) u128 128),Z3639,Z3639⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (R Z5086 u78 78) u84 84),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z2062,(R (R Z5538 u23 23) u87 87),Z2062,Z2062⟩,⟨Z2840,Z6869,Z2840,Z2840⟩,⟨Z3866,(R (R Z7816 u64 64) u128 128),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),(R (R Z4400 u23 23) u87 87),(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1227,(R Z5188 u78 78),Z1227,Z1227⟩,⟨(R u45 Z2309 45),(R Z5710 u96 96),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3137 109),(R (R Z7214 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z354,Z4706,Z354,Z354⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5293,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),(R Z5830 u102 102),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3451,Z7406,Z3451,Z3451⟩⟩,⟨⟨Z618,(R Z4837 u90 90),Z618,Z618⟩,⟨(R u109 Z1930 109),(R (R Z5425 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2713 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3707,(R (R Z7622 u64 64) u128 128),Z3707,Z3707⟩⟩,⟨⟨Z1002,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1002,Z1002⟩,⟨Z2093,(R (R Z5554 u23 23) u87 87),Z2093,Z2093⟩,⟨Z2869,(R Z6925 u16 16),Z2869,Z2869⟩,⟨(R Z3980 u78 78),(R (R Z7845 u64 64) u128 128),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1105,(R Z5141 u78 78),Z1105,Z1105⟩,⟨Z2195,(R (R Z5577 u23 23) u87 87),Z2195,Z2195⟩,⟨Z2942,Z6990,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z227 65),Z4534,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 (R u91 Z1387 91) 92),Z5215,(R u92 (R u91 Z1387 91) 92),(R u92 (R u91 Z1387 91) 92)⟩,⟨(R u45 Z2331 45),(R (R Z5758 u96 96) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3205 u128 128),(R (R Z7298 u16 16) u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z387,(R (R Z4765 u78 78) u124 124),Z387,Z387⟩,⟨(R Z1782 u102 102),(R (R (R Z5336 u23 23) u84 84) u87 87),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2551 113),(R Z6037 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3505,(R Z7457 u30 30),Z3505,Z3505⟩⟩,⟨⟨(R Z749 u16 16),Z4885,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2021,(R Z5484 u102 102),Z2021,Z2021⟩,⟨Z2769,Z6779,Z2769,Z2769⟩,⟨Z3793,(R (R Z7681 u64 64) u128 128),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4176 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1134,(R (R Z5157 u78 78) u102 102),Z1134,Z1134⟩,⟨(R u43 Z2222 43),(R (R (R Z5609 u90 90) u96 96) u102 102),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7035 u64 64) u128 128),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z272,Z4604,Z272,Z272⟩,⟨Z1500,(R Z5241 u90 90),Z1500,Z1500⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5776 u96 96) u124 124),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3261 u128 128),(R Z7338 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z403,(R (R (R Z4785 u23 23) u84 84) u87 87),Z403,Z403⟩,⟨Z1856,(R (R Z5377 u84 84) u96 96),Z1856,Z1856⟩,⟨(R u113 Z2613 113),(R Z6274 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3591,(R (R Z7488 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5071 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2050,(R (R (R Z5514 u23 23) u87 87) u90 90),Z2050,Z2050⟩,⟨Z2816,Z6824,Z2816,Z2816⟩,⟨Z3828,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4297 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1213,(R Z5176 u78 78),Z1213,Z1213⟩,⟨(R u43 Z2247 43),(R Z5639 u90 90),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7172 u64 64) u128 128),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z330,Z4680,Z330,Z330⟩,⟨Z1572,(R Z5272 u96 96),Z1572,Z1572⟩,⟨(R Z2486 u128 128),Z5797,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3380,(R Z7388 u16 16),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4820 u23 23) u87 87),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1880,(R Z5408 u84 84),Z1880,Z1880⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z6490 u64 64) u128 128),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3654,Z7574,Z3654,Z3654⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z5093 u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z2066,(R (R (R Z5542 u23 23) u87 87) u96 96),Z2066,Z2066⟩,⟨Z2846,(R (R Z6880 u64 64) u128 128),Z2846,Z2846⟩,⟨Z3875,(R (R Z7826 u64 64) u128 128),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4409 u23 23) u87 87) u124 124),Z164,Z164⟩,⟨(R (R Z1250 u84 84) u87 87),(R Z5192 u78 78),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨(R u109 Z2313 109),(R Z5722 u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3145 109),Z7236,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z360,(R Z4724 u124 124),Z360,Z360⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5301,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2517 113),(R Z5837 u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3456,Z7411,Z3456,Z3456⟩⟩,⟨⟨(R u109 Z657 109),Z4858,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1950,(R (R Z5429 u23 23) u87 87),Z1950,Z1950⟩,⟨(R u113 Z2720 113),(R (R Z6709 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3713,(R (R Z7632 u64 64) u128 128),Z3713,Z3713⟩⟩,⟨⟨(R Z1064 u23 23),(R (R (R Z5113 u23 23) u78 78) u87 87),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z2097 u102 102),(R (R (R Z5559 u23 23) u87 87) u102 102),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2876,Z6933,Z2876,Z2876⟩,⟨(R Z4010 u96 96),(R (R Z7851 u64 64) u128 128),(R Z4010 u96 96),(R Z4010 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4152 u78 78) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,(R (R Z5145 u78 78) u124 124),Z1114,Z1114⟩,⟨Z2203,(R (R (R Z5581 u23 23) u87 87) u124 124),Z2203,Z2203⟩,⟨Z2950,(R Z7004 u30 30),Z2950,Z2950⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4560 u96 96) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 (R u91 Z1393 91) 92),(R (R Z5224 u23 23) u87 87),(R u92 (R u91 Z1393 91) 92),(R u92 (R u91 Z1393 91) 92)⟩,⟨(R u45 Z2335 45),(R (R Z5763 u96 96) u102 102),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3209,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z391,(R (R Z4770 u23 23) u87 87),Z391,Z391⟩,⟨(R u43 Z1793 43),(R (R (R Z5342 u84 84) u90 90) u96 96),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2555 113),Z6085,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3521,(R (R Z7467 u64 64) u128 128),Z3521,Z3521⟩⟩,⟨⟨(R Z772 u75 75),(R (R Z5057 u78 78) u84 84),(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z2029,(R Z5491 u124 124),Z2029,Z2029⟩,⟨Z2778,Z6788,Z2778,Z2778⟩,⟨Z3800,(R (R Z7687 u64 64) u128 128),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4186 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1138,(R (R Z5162 u78 78) u124 124),Z1138,Z1138⟩,⟨(R u107 Z2227 107),(R (R Z5613 u90 90) u96 96),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3005 43),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z294 u78 78),Z4620,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1507,(R Z5258 u96 96),Z1507,Z1507⟩,⟨Z2435,(R (R Z5780 u96 96) u124 124),Z2435,Z2435⟩,⟨Z3325,(R (R Z7344 u16 16) u30 30),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z437 65),(R Z4797 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1863,(R (R Z5381 u84 84) u96 96),Z1863,Z1863⟩,⟨Z2626,(R Z6314 u30 30),Z2626,Z2626⟩,⟨Z3616,Z7517,Z3616,Z3616⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5077 u78 78) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2054,(R (R (R (R Z5518 u23 23) u87 87) u90 90) u124 124),Z2054,Z2054⟩,⟨Z2827,(R Z6849 u30 30),Z2827,Z2827⟩,⟨Z3854,(R Z7787 u30 30),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4372 u23 23) u87 87) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1218,(R (R Z5180 u78 78) u124 124),Z1218,Z1218⟩,⟨(R u107 Z2270 107),(R Z5646 u90 90),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3108 45),(R (R Z7179 u16 16) u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z341,Z4688,Z341,Z341⟩,⟨Z1588,(R Z5276 u96 96),Z1588,Z1588⟩,⟨(R u49 Z2505 49),(R Z5811 u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3390,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4824 u23 23) u87 87),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1885,(R Z5414 u84 84),Z1885,Z1885⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6572 u30 30),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3672,(R Z7599 u30 30),Z3672,Z3672⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z5099 u78 78) u124 124),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2072,(R (R (R Z5546 u23 23) u87 87) u96 96),Z2072,Z2072⟩,⟨Z2853,(R Z6892 u30 30),Z2853,Z2853⟩,⟨Z3879,Z7833,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4414 u23 23) u87 87),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1254,(R Z5199 u84 84),Z1254,Z1254⟩,⟨(R u109 Z2317 109),Z5741,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,(R (R (R Z7264 u30 30) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z369,(R Z4751 u78 78),Z369,Z369⟩,⟨Z1731,Z5309,Z1731,Z1731⟩,⟨(R u49 Z2523 49),(R Z5851 u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3464,Z7421,Z3464,Z3464⟩⟩,⟨⟨(R u109 Z664 109),(R Z4863 u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1959,Z5459,Z1959,Z1959⟩,⟨Z2737,(R Z6722 u30 30),Z2737,Z2737⟩,⟨Z3739,(R Z7655 u30 30),Z3739,Z3739⟩⟩,⟨⟨Z1077,(R (R Z5118 u78 78) u90 90),Z1077,Z1077⟩,⟨(R Z2101 u102 102),(R (R (R Z5564 u23 23) u87 87) u102 102),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2885,Z6942,Z2885,Z2885⟩,(R Z4020 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4160 u78 78) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1125,(R (R (R Z5149 u78 78) u96 96) u102 102),Z1125,Z1125⟩,⟨(R u43 Z2210 43),(R (R (R Z5585 u23 23) u87 87) u124 124),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2961,Z7012,Z2961,Z2961⟩⟩,⟨⟨Z256,(R Z4572 u96 96),Z256,Z256⟩,⟨Z1477,(R (R Z5229 u23 23) u87 87),Z1477,Z1477⟩,⟨(R u45 Z2339 45),(R (R Z5767 u96 96) u102 102),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3234 u64 64),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z395,Z4775,Z395,Z395⟩,⟨(R u107 Z1827 107),(R (R (R Z5349 u84 84) u90 90) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2575,(R (R Z6100 u64 64) u128 128),Z2575,Z2575⟩,⟨Z3546,Z7474,Z3546,Z3546⟩⟩,⟨⟨(R u76 Z808 76),(R (R Z5063 u78 78) u96 96),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z2038,(R Z5500 u124 124),Z2038,Z2038⟩,⟨(R Z2785 u102 102),Z6795,(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3816,(R (R Z7717 u64 64) u128 128),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4220,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1142,(R (R Z5167 u78 78) u102 102),Z1142,Z1142⟩,⟨(R u107 Z2233 107),(R (R Z5617 u90 90) u102 102),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3037 107),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4636 u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1515,Z5262,Z1515,Z1515⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5784 u96 96),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3352,(R (R Z7363 u16 16) u30 30),Z3352,Z3352⟩⟩,⟨⟨Z459,Z4802,Z459,Z459⟩,⟨Z1869,(R Z5389 u84 84),Z1869,Z1869⟩,⟨Z2647,(R (R Z6348 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3620,(R (R Z7551 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨Z906,(R (R Z5082 u78 78) u84 84),Z906,Z906⟩,⟨Z2058,(R (R Z5533 u23 23) u87 87),Z2058,Z2058⟩,⟨(R Z2836 u87 87),(R (R (R Z6855 u30 30) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩,⟨Z3861,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4384 u23 23) u87 87) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1222 u23 23),(R (R Z5184 u78 78) u124 124),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z5651 u90 90) u124 124),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u45 Z3117 45),Z7190,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4700 u124 124),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u91 Z1617 91),(R Z5288 u102 102),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u113 Z2509 113),(R Z5818 u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3395,Z7400,Z3395,Z3395⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R (R Z4830 u90 90) u102 102),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨Z1889,(R (R (R Z5421 u23 23) u87 87) u96 96),Z1889,Z1889⟩,⟨(R u49 Z2688 49),(R (R Z6628 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3683,Z7608,Z3683,Z3683⟩⟩,⟨⟨Z995,(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96),Z995,Z995⟩,⟨Z2083,(R (R (R Z5550 u23 23) u87 87) u96 96),Z2083,Z2083⟩,⟨(R Z2864 u64 64),(R Z6918 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩,⟨Z3883,(R (R Z7839 u64 64) u128 128),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4429 u90 90) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u91 Z1293 91),(R (R Z5205 u84 84) u124 124),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u109 Z2323 109),Z5749,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7282 u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4755 u78 78) u90 90),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1756,(R (R Z5324 u84 84) u124 124),Z1756,Z1756⟩,⟨(R u49 Z2527 49),Z5862,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3489,Z7429,Z3489,Z3489⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4867 u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1966,Z5474,Z1966,Z1966⟩,⟨Z2751,(R (R Z6747 u64 64) u128 128),Z2751,Z2751⟩,⟨Z3760,Z7668,Z3760,Z3760⟩⟩,⟨⟨Z1093,(R (R Z5122 u78 78) u90 90),Z1093,Z1093⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5568 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2890 u128 128),(R Z6962 u30 30),(R Z2890 u128 128),(R Z2890 u128 128)⟩,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4124 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1099,(R (R Z5138 u78 78) u96 96),Z1099,Z1099⟩,⟨Z2177,(R (R (R Z5574 u23 23) u87 87) u124 124),Z2177,Z2177⟩,⟨(R u113 Z2924 113),Z6977,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4456 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1327,(R Z5212 u96 96),Z1327,Z1327⟩,⟨(R u109 Z2328 109),(R Z5755 u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3202,(R Z7294 u16 16),Z3202,Z3202⟩⟩,⟨⟨Z384,(R Z4761 u78 78),Z384,Z384⟩,⟨(R Z1779 u102 102),(R (R (R Z5333 u23 23) u84 84) u87 87),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2532 49),(R Z5994 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3498,(R (R Z7443 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R Z746 u16 16),(R Z4879 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2017,Z5480,Z2017,Z2017⟩,⟨Z2759,(R (R Z6770 u16 16) u30 30),Z2759,Z2759⟩,⟨Z3765,(R (R Z7677 u64 64) u128 128),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z35,(R Z4173 u78 78),Z35,Z35⟩,⟨Z1131,(R (R (R Z5154 u78 78) u96 96) u124 124),Z1131,Z1131⟩,⟨(R u43 Z2217 43),(R Z5604 u90 90),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2993 u124 124),Z7027,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z268,(R Z4589 u102 102),Z268,Z268⟩,⟨Z1495,(R (R Z5234 u23 23) u87 87),Z1495,Z1495⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5773 u96 96),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3255,(R Z7330 u16 16),Z3255,Z3255⟩⟩,⟨⟨Z400,(R Z4781 u124 124),Z400,Z400⟩,⟨Z1849,(R (R Z5373 u84 84) u96 96),Z1849,Z1849⟩,⟨(R u113 Z2603 113),(R Z6234 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3560,Z7484,Z3560,Z3560⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5068 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2047,(R (R (R (R Z5511 u23 23) u87 87) u90 90) u96 96),Z2047,Z2047⟩,⟨Z2808,(R (R Z6805 u64 64) u128 128),Z2808,Z2808⟩,⟨Z3825,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4274 u84 84) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1147,(R Z5172 u78 78),Z1147,Z1147⟩,⟨(R u43 Z2243 43),(R (R Z5631 u90 90) u102 102),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3066,(R (R Z7166 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨(R Z321 u23 23),Z4673,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R Z5269 u96 96) u102 102),(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨Z2483,(R Z5791 u102 102),Z2483,Z2483⟩,⟨Z3373,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z478,(R (R (R Z4813 u23 23) u87 87) u90 90),Z478,Z478⟩,⟨Z1876,(R Z5399 u84 84),Z1876,Z1876⟩,⟨Z2660,(R (R Z6448 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3641,(R (R Z7563 u64 64) u128 128),Z3641,Z3641⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5087 u78 78) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2063,(R (R (R Z5539 u23 23) u87 87) u124 124),Z2063,Z2063⟩,⟨Z2841,(R (R Z6873 u64 64) u128 128),Z2841,Z2841⟩,⟨Z3868,Z7818,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4402 u23 23) u87 87),Z141,Z141⟩,⟨Z1243,(R Z5189 u78 78),Z1243,Z1243⟩,⟨(R u45 Z2310 45),(R Z5712 u96 96),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 Z3139 109),Z7225,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z356,Z4708,Z356,Z356⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5294,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2514 113),(R Z5831 u102 102),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3452,Z7408,Z3452,Z3452⟩⟩,⟨⟨(R u45 Z622 45),(R Z4849 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u109 Z1931 109),(R (R Z5426 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),(R (R Z6698 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3708,(R (R Z7626 u64 64) u128 128),Z3708,Z3708⟩⟩,⟨⟨Z1005,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1005,Z1005⟩,⟨Z2094,(R (R Z5555 u23 23) u87 87),Z2094,Z2094⟩,⟨Z2870,(R Z6926 u16 16),Z2870,Z2870⟩,⟨Z3982,(R (R Z7847 u64 64) u128 128),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1107,(R Z5142 u78 78),Z1107,Z1107⟩,⟨Z2198,(R (R (R Z5578 u23 23) u87 87) u124 124),Z2198,Z2198⟩,⟨Z2946,(R (R Z6991 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z231 65),(R Z4542 u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u92 (R u91 Z1388 91) 92),(R Z5219 u124 124),(R u92 (R u91 Z1388 91) 92),(R u92 (R u91 Z1388 91) 92)⟩,⟨(R u45 Z2332 45),(R Z5760 u96 96),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3206 u128 128),(R Z7299 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z388,(R Z4766 u78 78),Z388,Z388⟩,⟨Z1784,(R (R (R (R Z5337 u23 23) u84 84) u87 87) u124 124),Z1784,Z1784⟩,⟨(R u113 Z2552 113),Z6044,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3506,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3506,Z3506⟩⟩,⟨⟨Z752,(R Z4891 u124 124),Z752,Z752⟩,⟨Z2022,(R (R Z5485 u102 102) u124 124),Z2022,Z2022⟩,⟨Z2771,Z6781,Z2771,Z2771⟩,⟨Z3794,Z7682,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4178 u78 78) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1135,(R Z5158 u78 78),Z1135,Z1135⟩,⟨(R u43 Z2223 43),(R (R Z5610 u90 90) u96 96),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2997 u90 90),(R (R Z7036 u64 64) u128 128),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z273,Z4608,Z273,Z273⟩,⟨Z1501,(R Z5243 u90 90),Z1501,Z1501⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5777 u96 96),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3262 u128 128),(R Z7339 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z404,(R (R Z4789 u84 84) u96 96),Z404,Z404⟩,⟨Z1858,(R (R Z5378 u84 84) u96 96),Z1858,Z1858⟩,⟨(R u113 Z2614 113),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3613,(R (R Z7500 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5072 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2051,(R (R (R Z5515 u23 23) u87 87) u90 90),Z2051,Z2051⟩,⟨Z2818,(R (R Z6828 u64 64) u128 128),Z2818,Z2818⟩,⟨Z3829,(R Z7782 u30 30),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z87,(R Z4299 u84 84),Z87,Z87⟩,⟨Z1215,(R Z5177 u78 78),Z1215,Z1215⟩,⟨(R u43 Z2248 43),(R Z5641 u90 90),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7173 u16 16),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z331,(R Z4684 u124 124),Z331,Z331⟩,⟨Z1575,(R Z5273 u96 96),Z1575,Z1575⟩,⟨(R u49 Z2490 49),Z5798,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3382,(R Z7389 u16 16),Z3382,Z3382⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4821 u23 23) u87 87),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1881,(R (R Z5409 u84 84) u124 124),Z1881,Z1881⟩,⟨(R Z2677 u84 84),(R (R Z6492 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3656,(R (R Z7577 u64 64) u128 128),Z3656,Z3656⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z5094 u78 78) u102 102),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2067,(R (R (R (R Z5543 u23 23) u87 87) u96 96) u102 102),Z2067,Z2067⟩,⟨Z2847,(R (R Z6883 u64 64) u128 128),Z2847,Z2847⟩,⟨Z3876,(R (R Z7829 u64 64) u128 128),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4410 u23 23) u87 87) u124 124),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1251 u87 87) u96 96),(R (R (R Z5194 u23 23) u84 84) u87 87),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨(R u109 Z2314 109),(R Z5727 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3147 109),(R (R Z7237 u64 64) u128 128),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z363,(R Z4726 u124 124),Z363,Z363⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5302,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),Z5838,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3458,(R Z7414 u30 30),Z3458,Z3458⟩⟩,⟨⟨(R u109 Z659 109),(R Z4859 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1953,(R (R Z5430 u23 23) u87 87),Z1953,Z1953⟩,⟨(R u113 Z2725 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3715,Z7641,Z3715,Z3715⟩⟩,⟨⟨(R Z1065 u23 23),(R (R (R Z5114 u23 23) u78 78) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z2098 u102 102),(R (R (R Z5560 u23 23) u87 87) u102 102),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2878,Z6934,Z2878,Z2878⟩,(R Z4012 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4154 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1122,(R Z5146 u78 78),Z1122,Z1122⟩,⟨Z2204,(R (R Z5582 u23 23) u87 87),Z2204,Z2204⟩,⟨Z2958,(R Z7005 u30 30),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z239 65),(R Z4562 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 (R u91 Z1395 91) 92),(R (R (R Z5225 u23 23) u87 87) u96 96),(R u92 (R u91 Z1395 91) 92),(R u92 (R u91 Z1395 91) 92)⟩,⟨(R u45 Z2336 45),(R (R Z5764 u96 96) u102 102),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3210 u128 128),(R Z7307 u16 16),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z392,(R Z4771 u90 90),Z392,Z392⟩,⟨(R u107 Z1815 107),(R (R Z5343 u84 84) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),Z6088,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3524,Z7469,Z3524,Z3524⟩⟩,⟨⟨(R Z773 u75 75),(R (R (R Z5059 u23 23) u78 78) u87 87),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z2032,Z5493,Z2032,Z2032⟩,⟨(R Z2781 u102 102),Z6790,(R Z2781 u102 102),(R Z2781 u102 102)⟩,⟨Z3810,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4188 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1139,(R Z5163 u78 78),Z1139,Z1139⟩,⟨(R u107 Z2228 107),(R (R (R Z5614 u90 90) u96 96) u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3007 43),(R (R Z7081 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4624 u102 102),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1509,Z5259,Z1509,Z1509⟩,⟨(R Z2456 u64 64),(R Z5781 u96 96),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3326,(R Z7351 u16 16),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z440 65),(R Z4798 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1864,(R (R Z5382 u84 84) u102 102),Z1864,Z1864⟩,⟨Z2628,(R Z6316 u30 30),Z2628,Z2628⟩,⟨Z3617,(R Z7534 u30 30),Z3617,Z3617⟩⟩,⟨⟨Z883,(R (R (R Z5078 u78 78) u84 84) u96 96),Z883,Z883⟩,⟨Z2055,(R (R (R Z5519 u23 23) u87 87) u90 90),Z2055,Z2055⟩,⟨Z2830,(R Z6850 u30 30),Z2830,Z2830⟩,⟨Z3858,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4378 u23 23) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1219,(R Z5181 u78 78),Z1219,Z1219⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z5647 u90 90) u124 124),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u45 Z3111 45),(R Z7186 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z344,Z4692,Z344,Z344⟩,⟨(R u91 Z1610 91),Z5279,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u113 Z2506 113),Z5813,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3392,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R (R Z4825 u23 23) u87 87),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨Z1886,(R (R Z5415 u84 84) u124 124),Z1886,Z1886⟩,⟨Z2681,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2681,Z2681⟩,⟨Z3675,(R Z7600 u30 30),Z3675,Z3675⟩⟩,⟨⟨Z990,(R Z5101 u78 78),Z990,Z990⟩,⟨Z2080,(R (R (R Z5547 u23 23) u87 87) u96 96),Z2080,Z2080⟩,⟨Z2856,(R (R Z6900 u64 64) u128 128),Z2856,Z2856⟩,⟨Z3880,Z7834,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4416 u23 23) u87 87),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1278 u27 27),(R (R Z5200 u84 84) u102 102),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 Z2319 109),Z5745,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7271 u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z372,(R (R Z4752 u78 78) u84 84),Z372,Z372⟩,⟨Z1742,(R Z5310 u124 124),Z1742,Z1742⟩,⟨(R u49 Z2524 49),Z5855,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,(R (R Z7422 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R Z665 u78 78),(R Z4864 u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1962,(R Z5461 u124 124),Z1962,Z1962⟩,⟨Z2748,(R (R Z6730 u64 64) u128 128),Z2748,Z2748⟩,⟨Z3756,(R Z7656 u30 30),Z3756,Z3756⟩⟩,⟨⟨(R Z1089 u87 87),(R (R (R Z5119 u78 78) u90 90) u102 102),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5565 u23 23) u87 87) u102 102),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2887 u128 128),Z6944,(R Z2887 u128 128),(R Z2887 u128 128)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4166 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1126,(R (R Z5150 u78 78) u96 96),Z1126,Z1126⟩,⟨(R u43 Z2212 43),(R (R Z5586 u23 23) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2962,(R (R Z7015 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨Z261,(R Z4576 u96 96),Z261,Z261⟩,⟨(R Z1489 u30 30),(R (R Z5230 u23 23) u87 87),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2356 109),(R Z5768 u96 96),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3235 u64 64),(R Z7321 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z396,(R Z4776 u102 102),Z396,Z396⟩,⟨(R u107 Z1828 107),(R (R Z5363 u84 84) u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),(R (R Z6168 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3547,(R (R Z7478 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z810 76),(R Z5064 u78 78),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z2041,Z5502,Z2041,Z2041⟩,⟨(R Z2786 u102 102),(R Z6797 u30 30),(R Z2786 u102 102),(R Z2786 u102 102)⟩,⟨Z3817,(R (R Z7726 u64 64) u128 128),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4238,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1143,(R (R Z5168 u78 78) u102 102),Z1143,Z1143⟩,⟨(R u107 Z2235 107),(R (R Z5622 u90 90) u124 124),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R (R Z7151 u64 64) u128 128),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z4640 u102 102) u124 124),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1516,Z5263,Z1516,Z1516⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5785 u96 96),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3353,(R (R Z7365 u16 16) u30 30),Z3353,Z3353⟩⟩,⟨⟨Z465,Z4804,Z465,Z465⟩,⟨Z1870,(R (R Z5392 u84 84) u102 102),Z1870,Z1870⟩,⟨Z2648,(R (R Z6400 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3632,Z7552,Z3632,Z3632⟩⟩,⟨⟨Z907,(R (R Z5083 u78 78) u84 84),Z907,Z907⟩,⟨Z2059,(R (R (R Z5534 u23 23) u87 87) u102 102),Z2059,Z2059⟩,⟨(R Z2837 u87 87),Z6858,(R Z2837 u87 87),(R Z2837 u87 87)⟩,⟨Z3862,(R (R Z7807 u64 64) u128 128),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4388 u23 23) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1223 u23 23),(R Z5185 u78 78),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u45 Z2299 45),(R Z5652 u90 90),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3119 45),Z7197,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z350 u87 87),Z4701,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R Z1622 u87 87) u96 96),(R (R Z5289 u102 102) u124 124),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u113 Z2510 113),(R Z5819 u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3399,(R Z7402 u30 30),Z3399,Z3399⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R Z4831 u90 90),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨Z1890,(R (R Z5422 u23 23) u87 87),Z1890,Z1890⟩,⟨(R u49 Z2694 49),(R (R Z6652 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3684,(R (R Z7611 u64 64) u128 128),Z3684,Z3684⟩⟩,⟨⟨Z996,(R (R (R Z5106 u23 23) u78 78) u87 87),Z996,Z996⟩,⟨Z2084,(R (R (R Z5551 u23 23) u87 87) u102 102),Z2084,Z2084⟩,⟨(R Z2865 u64 64),(R Z6919 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩,⟨Z3884,(R (R Z7841 u64 64) u128 128),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4431 u90 90) u96 96),Z194,Z194⟩,⟨(R Z1305 u90 90),(R Z5206 u84 84),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 Z2324 109),(R Z5750 u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3189,(R (R Z7286 u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨Z380,(R Z4757 u78 78),Z380,Z380⟩,⟨Z1771,(R (R (R (R Z5327 u23 23) u84 84) u87 87) u90 90),Z1771,Z1771⟩,⟨(R u49 Z2528 49),(R Z5867 u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3491,Z7430,Z3491,Z3491⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4868 u102 102),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1967,Z5475,Z1967,Z1967⟩,⟨Z2754,Z6750,Z2754,Z2754⟩,⟨Z3761,(R (R Z7672 u64 64) u128 128),Z3761,Z3761⟩⟩,⟨⟨(R Z1094 u87 87),(R (R Z5123 u78 78) u90 90),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z5569 u23 23) u87 87) u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2891 u128 128),Z6963,(R Z2891 u128 128),(R Z2891 u128 128)⟩,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4126 u78 78) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1101,(R Z5139 u78 78),Z1101,Z1101⟩,⟨Z2178,(R (R Z5575 u23 23) u87 87),Z2178,Z2178⟩,⟨(R u113 Z2928 113),Z6978,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4468 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1330 u28 28) u30 30),Z5213,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨Z2329,(R Z5756 u96 96),Z2329,Z2329⟩,⟨Z3203,(R Z7295 u16 16),Z3203,Z3203⟩⟩,⟨⟨Z385,(R Z4763 u78 78),Z385,Z385⟩,⟨(R Z1780 u102 102),(R (R (R Z5334 u23 23) u84 84) u87 87),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2549 113),(R (R Z6026 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3500,(R Z7455 u30 30),Z3500,Z3500⟩⟩,⟨⟨(R Z747 u16 16),(R Z4881 u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2018,(R Z5481 u102 102),Z2018,Z2018⟩,⟨Z2762,(R Z6771 u16 16),Z2762,Z2762⟩,⟨Z3769,Z7678,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4174 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1132,(R (R Z5155 u78 78) u96 96),Z1132,Z1132⟩,⟨(R u43 Z2218 43),(R (R Z5605 u90 90) u124 124),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z2994 u90 90) u124 124),(R (R Z7030 u64 64) u128 128),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨Z269,(R Z4592 u102 102),Z269,Z269⟩,⟨Z1497,(R (R Z5237 u90 90) u96 96),Z1497,Z1497⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5774 u96 96),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3258 u128 128),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z401,Z4782,Z401,Z401⟩,⟨Z1850,(R (R (R Z5374 u84 84) u96 96) u102 102),Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R Z6250 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3570,(R (R Z7485 u64 64) u128 128),Z3570,Z3570⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5069 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2048,(R (R (R Z5512 u23 23) u87 87) u90 90),Z2048,Z2048⟩,⟨(R Z2810 u23 23),(R (R Z6817 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩,⟨Z3826,(R Z7776 u30 30),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4277 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1201,(R Z5174 u78 78),Z1201,Z1201⟩,⟨(R u43 Z2244 43),(R Z5632 u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3073 u64 64),(R (R Z7169 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z323 u23 23),Z4675,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R (R Z1568 u78 78) u90 90) u96 96),(R Z5270 u96 96),(R (R (R Z1568 u78 78) u90 90) u96 96),(R (R (R Z1568 u78 78) u90 90) u96 96)⟩,⟨(R Z2484 u128 128),(R Z5792 u102 102),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3375,(R Z7386 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4815 u23 23) u87 87),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1877,(R Z5404 u84 84),Z1877,Z1877⟩,⟨Z2666,(R Z6458 u30 30),Z2666,Z2666⟩,⟨Z3652,(R (R Z7566 u64 64) u128 128),Z3652,Z3652⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R (R (R Z5088 u23 23) u78 78) u87 87),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z2064,(R (R Z5540 u23 23) u87 87),Z2064,Z2064⟩,⟨Z2843,Z6875,Z2843,Z2843⟩,⟨Z3873,(R (R Z7822 u64 64) u128 128),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4404 u23 23) u87 87),Z160,Z160⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R Z5190 u78 78) u124 124),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨(R u45 Z2311 45),(R Z5713 u96 96),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3141 109),(R (R Z7226 u64 64) u128 128),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z357,(R Z4712 u124 124),Z357,Z357⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5295 u124 124),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z5832 u102 102) u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3454,Z7409,Z3454,Z3454⟩⟩,⟨⟨(R u45 Z628 45),(R Z4851 u102 102),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u109 Z1936 109),(R (R Z5427 u23 23) u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2718 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3710,(R (R Z7629 u64 64) u128 128),Z3710,Z3710⟩⟩,⟨⟨Z1008,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1008,Z1008⟩,⟨Z2095,(R (R (R Z5556 u23 23) u87 87) u124 124),Z2095,Z2095⟩,⟨Z2872,(R Z6927 u16 16),Z2872,Z2872⟩,⟨(R (R Z3996 u23 23) u87 87),(R (R Z7848 u64 64) u128 128),(R (R Z3996 u23 23) u87 87),(R (R Z3996 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4146 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,(R Z5143 u78 78),Z1108,Z1108⟩,⟨Z2201,(R (R Z5579 u23 23) u87 87),Z2201,Z2201⟩,⟨Z2947,(R Z7002 u30 30),Z2947,Z2947⟩⟩,⟨⟨(R u65 Z232 65),(R Z4556 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 (R u91 Z1390 91) 92),Z5221,(R u92 (R u91 Z1390 91) 92),(R u92 (R u91 Z1390 91) 92)⟩,⟨(R u45 Z2333 45),(R (R Z5761 u96 96) u102 102),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3207 u128 128),(R Z7302 u16 16),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z389,(R Z4767 u78 78),Z389,Z389⟩,⟨(R u43 Z1789 43),(R (R (R Z5338 u23 23) u84 84) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),Z6052,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3517,Z7463,Z3517,Z3517⟩⟩,⟨⟨Z758,Z4900,Z758,Z758⟩,⟨Z2026,(R Z5487 u102 102),Z2026,Z2026⟩,⟨Z2773,(R Z6784 u30 30),Z2773,Z2773⟩,⟨Z3795,(R (R Z7684 u64 64) u128 128),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4180 u78 78) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1136,(R Z5159 u78 78),Z1136,Z1136⟩,⟨(R u43 Z2224 43),(R (R Z5611 u90 90) u96 96),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z2998 u90 90) u124 124),(R Z7056 u16 16),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨Z276,(R Z4612 u124 124),Z276,Z276⟩,⟨Z1503,(R (R Z5244 u90 90) u124 124),Z1503,Z1503⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5778 u96 96),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3263,(R Z7340 u16 16),Z3263,Z3263⟩⟩,⟨⟨Z405,(R (R Z4791 u84 84) u102 102),Z405,Z405⟩,⟨Z1861,(R (R (R Z5379 u84 84) u96 96) u124 124),Z1861,Z1861⟩,⟨(R u113 Z2616 113),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3614,Z7507,Z3614,Z3614⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2052,(R (R (R Z5516 u23 23) u87 87) u90 90),Z2052,Z2052⟩,⟨Z2819,Z6834,Z2819,Z2819⟩,⟨Z3830,(R Z7783 u30 30),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z88,(R Z4312 u84 84),Z88,Z88⟩,⟨Z1216,(R Z5178 u78 78),Z1216,Z1216⟩,⟨(R u43 Z2250 43),(R Z5642 u90 90),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7175 u16 16),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z333,Z4685,Z333,Z333⟩,⟨Z1576,(R (R Z5274 u96 96) u124 124),Z1576,Z1576⟩,⟨(R u49 Z2491 49),Z5805,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3385,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4822 u23 23) u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1882,(R Z5410 u84 84),Z1882,Z1882⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z6530 u64 64) u128 128),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3660,Z7586,Z3660,Z3660⟩⟩,⟨⟨(R Z960 u27 27),(R Z5095 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2068,(R (R (R Z5544 u23 23) u87 87) u96 96),Z2068,Z2068⟩,⟨Z2850,(R Z6885 u16 16),Z2850,Z2850⟩,⟨Z3877,(R (R Z7831 u64 64) u128 128),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4411 u23 23) u87 87) u124 124),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u96 96),(R Z5197 u84 84),(R (R (R Z1252 u84 84) u87 87) u96 96),(R (R (R Z1252 u84 84) u87 87) u96 96)⟩,⟨(R u109 Z2315 109),(R (R Z5729 u102 102) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3150 109),(R (R Z7247 u64 64) u128 128),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z365,(R Z4728 u124 124),Z365,Z365⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5307 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),Z5841,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3460,Z7415,Z3460,Z3460⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4860 u96 96) u102 102),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1955,(R Z5442 u90 90),Z1955,Z1955⟩,⟨(R u113 Z2726 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3733,(R (R Z7642 u64 64) u128 128),Z3733,Z3733⟩⟩,⟨⟨Z1067,(R (R Z5116 u78 78) u90 90),Z1067,Z1067⟩,⟨(R Z2099 u102 102),(R (R (R Z5561 u23 23) u87 87) u102 102),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2879,(R Z6937 u30 30),Z2879,Z2879⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4156 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1123,(R Z5147 u78 78),Z1123,Z1123⟩,⟨Z2205,(R (R Z5583 u23 23) u87 87),Z2205,Z2205⟩,⟨Z2959,(R Z7007 u30 30),Z2959,Z2959⟩⟩,⟨⟨Z244,(R Z4568 u96 96),Z244,Z244⟩,⟨(R u91 (R Z1412 u75 75) 91),(R (R Z5226 u23 23) u87 87),(R u91 (R Z1412 u75 75) 91),(R u91 (R Z1412 u75 75) 91)⟩,⟨(R u45 Z2337 45),(R (R (R Z5765 u96 96) u102 102) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3211,(R (R Z7311 u16 16) u30 30),Z3211,Z3211⟩⟩,⟨⟨Z393,Z4773,Z393,Z393⟩,⟨(R u107 Z1818 107),(R (R (R Z5344 u84 84) u90 90) u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),(R (R Z6097 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3525,Z7472,Z3525,Z3525⟩⟩,⟨⟨(R Z775 u75 75),(R (R Z5060 u78 78) u90 90),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z2034,Z5494,Z2034,Z2034⟩,⟨(R Z2783 u102 102),(R (R Z6792 u64 64) u128 128),(R Z2783 u102 102),(R Z2783 u102 102)⟩,⟨Z3811,(R (R Z7711 u64 64) u128 128),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4198 u23 23) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1140,(R Z5164 u78 78),Z1140,Z1140⟩,⟨(R u107 Z2229 107),(R (R Z5615 u90 90) u96 96),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3011 43),(R (R Z7106 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4628 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1513,(R Z5260 u102 102),Z1513,Z1513⟩,⟨(R Z2457 u16 16),(R Z5782 u96 96),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3328,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4799 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1866,(R Z5384 u84 84),Z1866,Z1866⟩,⟨Z2645,Z6336,Z2645,Z2645⟩,⟨Z3618,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3618,Z3618⟩⟩,⟨⟨Z894,(R (R Z5079 u78 78) u84 84),Z894,Z894⟩,⟨Z2056,(R (R (R Z5520 u23 23) u87 87) u90 90),Z2056,Z2056⟩,⟨Z2834,(R Z6851 u30 30),Z2834,Z2834⟩,⟨Z3859,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4380 u23 23) u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1220,(R Z5182 u78 78),Z1220,Z1220⟩,⟨(R u107 Z2273 107),(R Z5648 u90 90),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u45 Z3113 45),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z347 u87 87),Z4696,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u91 Z1611 91),Z5281,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u113 Z2507 113),(R Z5814 u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3393,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3393,Z3393⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R (R Z4828 u90 90) u96 96),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1887,(R (R (R Z5418 u23 23) u87 87) u90 90),Z1887,Z1887⟩,⟨(R u49 Z2682 49),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3677,(R Z7601 u30 30),Z3677,Z3677⟩⟩,⟨⟨Z992,(R (R (R (R Z5102 u23 23) u78 78) u87 87) u90 90),Z992,Z992⟩,⟨Z2081,(R (R (R (R Z5548 u23 23) u87 87) u96 96) u124 124),Z2081,Z2081⟩,⟨Z2859,Z6915,Z2859,Z2859⟩,⟨Z3881,(R (R Z7836 u64 64) u128 128),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4418 u23 23) u87 87),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1279,(R Z5202 u84 84),Z1279,Z1279⟩,⟨(R u109 Z2320 109),Z5746,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7276,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4753 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1754,(R Z5311 u124 124),Z1754,Z1754⟩,⟨(R u49 Z2525 49),(R Z5857 u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3467,Z7423,Z3467,Z3467⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4865 u96 96) u124 124),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1964,Z5463,Z1964,Z1964⟩,⟨Z2749,(R Z6732 u16 16),Z2749,Z2749⟩,⟨Z3758,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3758,Z3758⟩⟩,⟨⟨(R Z1090 u87 87),(R (R Z5120 u78 78) u90 90),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5566 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2888 u128 128),(R (R Z6945 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4168 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1127,(R (R Z5151 u78 78) u96 96),Z1127,Z1127⟩,⟨(R u43 Z2213 43),(R (R Z5598 u90 90) u96 96),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2965,(R (R Z7021 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨Z262,(R Z4584 u96 96),Z262,Z262⟩,⟨(R Z1490 u30 30),(R (R Z5231 u23 23) u87 87),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2358 109),(R Z5769 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3236 u64 64),(R (R Z7323 u16 16) u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z397,Z4777,Z397,Z397⟩,⟨(R u107 Z1830 107),(R Z5368 u84 84),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2579 49),(R Z6170 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3550,Z7480,Z3550,Z3550⟩⟩,⟨⟨Z812,(R (R Z5065 u78 78) u102 102),Z812,Z812⟩,⟨Z2043,(R Z5503 u124 124),Z2043,Z2043⟩,⟨Z2787,Z6798,Z2787,Z2787⟩,⟨Z3818,Z7728,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4240,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1144,(R (R (R Z5169 u78 78) u102 102) u124 124),Z1144,Z1144⟩,⟨(R u107 Z2238 107),(R Z5624 u90 90),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3042 107),(R (R Z7157 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z300,(R Z4644 u102 102),Z300,Z300⟩,⟨Z1517,Z5264,Z1517,Z1517⟩,⟨Z2476,(R (R Z5786 u96 96) u124 124),Z2476,Z2476⟩,⟨Z3357,(R (R Z7368 u16 16) u30 30),Z3357,Z3357⟩⟩,⟨⟨Z466,Z4809,Z466,Z466⟩,⟨Z1873,(R (R Z5393 u84 84) u102 102),Z1873,Z1873⟩,⟨Z2649,(R Z6416 u30 30),Z2649,Z2649⟩,⟨Z3633,Z7558,Z3633,Z3633⟩⟩,⟨⟨Z908,(R (R Z5084 u78 78) u84 84),Z908,Z908⟩,⟨Z2060,(R (R Z5536 u23 23) u87 87),Z2060,Z2060⟩,⟨(R Z2838 u87 87),(R (R Z6862 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩,⟨Z3863,(R (R Z7811 u64 64) u128 128),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4392 u23 23) u87 87) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1224 u23 23),(R Z5186 u78 78),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u45 Z2300 45),(R Z5708 u96 96),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3121 45),(R (R Z7201 u64 64) u128 128),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z351 u87 87),Z4703,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z5290 u102 102),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2511 113),(R Z5821 u102 102),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3417,Z7403,Z3417,Z3417⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R (R Z4835 u90 90) u124 124),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨(R u45 Z1892 45),(R (R (R Z5423 u23 23) u87 87) u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2708 113),(R (R Z6669 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3688,Z7613,Z3688,Z3688⟩⟩,⟨⟨Z999,(R (R (R (R Z5107 u23 23) u78 78) u87 87) u102 102),Z999,Z999⟩,⟨Z2085,(R (R Z5552 u23 23) u87 87),Z2085,Z2085⟩,⟨(R Z2866 u64 64),(R Z6920 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩,⟨Z3885,(R (R Z7842 u64 64) u128 128),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4449 u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1315,(R Z5207 u84 84),Z1315,Z1315⟩,⟨(R u109 Z2325 109),(R Z5751 u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3191,Z7288,Z3191,Z3191⟩⟩,⟨⟨Z381,(R (R Z4758 u78 78) u96 96),Z381,Z381⟩,⟨Z1772,(R (R (R Z5329 u23 23) u84 84) u87 87),Z1772,Z1772⟩,⟨(R u49 Z2529 49),Z5868,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3493,Z7432,Z3493,Z3493⟩⟩,⟨⟨(R Z696 u30 30),Z4869,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1969,Z5476,Z1969,Z1969⟩,⟨Z2755,(R (R Z6763 u64 64) u128 128),Z2755,Z2755⟩,⟨Z3762,Z7673,Z3762,Z3762⟩⟩,⟨⟨Z1095,(R (R (R Z5124 u78 78) u90 90) u124 124),Z1095,Z1095⟩,⟨Z2155,(R (R Z5571 u23 23) u87 87),Z2155,Z2155⟩,⟨(R Z2892 u128 128),Z6967,(R Z2892 u128 128),(R Z2892 u128 128)⟩,Z4047⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30040 ok30040)
