import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s15777 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 666609714691473420) (lf 57349) (lf 57349)) (lf 16443023509) (lf 1585320401457315920) (lf 131954482855966)) (node (node (lf 7453250302387237781643) (lf 1062942981286101034) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12953575585) (lf 16040943819) (lf 1080976071358775326)) (node (lf 101715631349911) (lf 100344827885064449117683724) (lf 66528440295481) (lf 1080973874214535226)) (node (lf 10847144912192639614982) (lf 972894631594852500) (lf 3424537) (lf 950352991003951142))) (node (node (node (lf 10000343173) (lf 7674611223571009454092) (lf 10000343173) (lf 10000343173)) (lf 9076653869361651826838) (lf 7315726437) (lf 16107700291)) (node (node (lf 122893) (lf 936838887815741476) (lf 122893) (lf 122893)) (lf 7822338331541218279556) (lf 1135037413930598604) (lf 131956429095008)) (node (lf 10671579275) (lf 1062962225558880396) (lf 16980599019) (lf 131955623985236)) (node (lf 828755251310133384) (lf 1630359) (lf 3350935) (lf 1062965522885083192))) (node (node (node (lf 13355786375) (lf 765699907113009166) (lf 13355786375) (lf 13355786375)) (lf 12416524441) (lf 7047274535) (lf 9150422813661565763608)) (node (node (lf 10268876947) (lf 936842186350624810) (lf 10268876947) (lf 10268876947)) (lf 57729796874309) (lf 16175177961) (lf 16107765832)) (node (lf 10551960982613777399822) (lf 1712209) (lf 139105000128748) (lf 1080987070099095636)) (node (lf 2885984269) (lf 15101272217) (lf 3375457) (lf 6272523563778688778248))) (node (node (node (lf 110512261243017) (lf 1062930883168141332) (lf 110512261243017) (lf 110512261243017)) (lf 1126004372998078618) (lf 136904835899593) (lf 1135039057694261272)) (node (node (lf 10671562903) (lf 1062950674377441336) (lf 10671562903) (lf 10671562903)) (lf 8560262138234951729288) (lf 16712114389) (lf 131954281726006)) (node (lf 15101075617) (lf 1080978823360118984) (lf 1843393) (lf 1062965519932293132)) (node (lf 11289668611578869858322) (lf 2056347) (lf 3178869) (lf 7674611221371986198536)))) (node (node (node (node (lf 1204357) (lf 87970325954572) (lf 1204357) (lf 1204357)) (lf 134152365310100) (lf 942187) (lf 16107724968)) (node (node (lf 13758472325) (lf 104464342564924) (lf 13758472325) (lf 13758472325)) (lf 1614019) (lf 9224444023324234301610) (lf 1135039058096914462)) (node (lf 119309428072601) (lf 130306155323595) (lf 13872496543863466033208) (lf 1080987068354265146)) (node (lf 819747502366670982) (lf 974937) (lf 3162407) (lf 950357389318963242))) (node (node (node (lf 11074117765) (lf 855760899175579660) (lf 11074117765) (lf 11074117765)) (lf 171527639580696) (lf 15906709733) (lf 7822131139562495524888)) (node (node (lf 663565) (lf 7674611237864660615206) (lf 663565) (lf 663565)) (lf 1630279) (lf 1648378493627318350) (lf 16107618358)) (node (lf 10805797013) (lf 100949364644900102929465358) (lf 2056379) (lf 1135030264285593696)) (node (lf 1044936279962452104) (lf 8120901717) (lf 3342661) (lf 127557509644348))) (node (node (node (lf 11208417415) (lf 738668408241160206) (lf 11208417415) (lf 11208417415)) (lf 1531963) (lf 16577781927) (lf 1008911879848591384)) (node (node (lf 1253525) (lf 1098971775351881770) (lf 1253525) (lf 1253525)) (lf 99135164195684672269221896) (lf 1085498367919587536) (lf 16107864148)) (node (lf 105014166282383) (lf 6510223439) (lf 2023615) (lf 950352988990685192)) (node (lf 7315218445) (lf 9150593986187708924056) (lf 3514795) (lf 720654014831771656))) (node (node (node (lf 900812294652502150) (lf 936838893184614436) (lf 900812294652502150) (lf 900812294652502150)) (lf 8389107771) (lf 132506789159081) (lf 123155906297886)) (node (node (lf 12282159251) (lf 1062957271447273532) (lf 12282159251) (lf 12282159251)) (lf 5302231115) (lf 9298276040563618513108) (lf 1080976072969388086)) (node (lf 417827) (lf 696403) (lf 16712081601) (lf 1062965520066510862)) (node (lf 16308953267) (lf 8389402717) (lf 3424633) (lf 936823494652952584)))) (node (node (node (node (lf 1204363) (lf 738667308729532428) (lf 1204363) (lf 1204363)) (lf 31339772796967) (lf 1990885) (lf 1966275)) (node (node (lf 5301854223) (lf 129753110380604) (lf 5301854223) (lf 5301854223)) (lf 46734412161093) (lf 132507057873101) (lf 131953878958138)) (node (lf 7969822186296669536392) (lf 130305886871693) (lf 16712114409) (lf 1135017070146060360)) (node (lf 1035927981061849222) (lf 1777875) (lf 3326247) (lf 950367284923760682))) (node (node (node (lf 13221798021) (lf 1062926485121630220) (lf 13221798021) (lf 13221798021)) (lf 12416639145) (lf 16443613413) (lf 12886147096)) (node (node (lf 10134659219) (lf 1062940778772791334) (lf 10134659219) (lf 10134659219)) (lf 15503794375) (lf 16175194319) (lf 13423345736)) (node (lf 87971266199692) (lf 114912858267791) (lf 68727329366077) (lf 1080976074177347656)) (node (lf 128654337392778) (lf 5973286937) (lf 3490125) (lf 950373883335802942))) (node (node (node (lf 4899020807) (lf 936826793187835918) (lf 4899020807) (lf 4899020807)) (lf 34638576115755) (lf 1621361843598311524) (lf 9150485864056349065240)) (node (node (lf 14295408773) (lf 8707746001783609655338) (lf 14295408773) (lf 14295408773)) (lf 114912455614601) (lf 9224480056519836713138) (lf 16913399932)) (node (lf 855771900802187414) (lf 6510223433) (lf 2072817) (lf 950349690724188172)) (node (lf 499725) (lf 1007691) (lf 3211625) (lf 1062937482117349384))) (node (node (node (lf 10403029131) (lf 91270203015206) (lf 10403029131) (lf 10403029131)) (lf 106115691372703) (lf 1925227) (lf 9297978755151535980574)) (node (node (lf 1253401) (lf 1062977062656868412) (lf 1253401) (lf 1253401)) (lf 13758980235) (lf 2040055) (lf 1135039059707527222)) (node (lf 1466531) (lf 1728659) (lf 3293443) (lf 116009886548010)) (node (lf 8929061901273685835922) (lf 794719) (lf 3219847) (lf 7231979435594699227144)))) (node (node (node (node (lf 1409359877) (lf 6567806579146423091212) (lf 1409359877) (lf 1409359877)) (lf 7010591510958326464662) (lf 1892515) (lf 131954483052598)) (node (node (lf 927828394254614662) (lf 765702100633337892) (lf 927828394254614662) (lf 927828394254614662)) (lf 117111747322053) (lf 139104127590605) (lf 138551351378044)) (node (lf 1269907) (lf 130305886822541) (lf 2056315) (lf 1117004870659801164)) (node (lf 101716168335497) (lf 1728711) (lf 3178809) (lf 1098994318964588586))) (node (node (node (lf 2617368583) (lf 8560226075896518934540) (lf 2617368583) (lf 2617368583)) (lf 136901614297241) (lf 16443547813) (lf 1080963976328036376)) (node (node (lf 1220629) (lf 7674674290458467172394) (lf 1220629) (lf 1220629)) (lf 15503777927) (lf 132507192107217) (lf 15033958496)) (node (lf 10738630796) (lf 1071971074416656582) (lf 16980599029) (lf 1080977173957427276)) (node (lf 499755) (lf 16711885013) (lf 3359063) (lf 1062977069569114216))) (node (node (node (lf 110511187370119) (lf 765693304540315668) (lf 110511187370119) (lf 110511187370119)) (lf 138001528610987) (lf 136904835915977) (lf 1080980469002698776)) (node (node (lf 3691192343) (lf 8707908131370195288106) (lf 3691192343) (lf 3691192343)) (lf 128107132035209) (lf 13724936101522781798484) (lf 900825490804768822)) (node (lf 12953329823) (lf 132505178595529) (lf 2040033) (lf 950360685840629772)) (node (lf 7315365925) (lf 2056403) (lf 3162479) (lf 8707601867903835865096))) (node (node (node (lf 11476787339) (lf 855777398426681386) (lf 11476787339) (lf 11476787339)) (lf 12819325087) (lf 16846266603) (lf 954868684722700318)) (node (node (lf 10330573011789929414664) (lf 7674728344649111994430) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 8634004080183119200394) (lf 16577880247) (lf 954868686601748538)) (node (lf 1026913085091496068) (lf 102762974726248130400632852) (lf 3195157) (lf 950352990869733412)) (node (lf 16443138213) (lf 12986944728738600517712) (lf 3383707) (lf 720654015100207116))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8707529812508821061644) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 101167016476820) (lf 15101206689) (lf 109962438402120)) (node (node (lf 1155085) (lf 97867272781874) (lf 1155085) (lf 1155085)) (lf 12953526433) (lf 16040943787) (lf 1080980469405351966)) (node (lf 101715094462601) (lf 100344827939109294114947084) (lf 66528306077753) (lf 1080977172749467706)) (node (lf 100616656707719) (lf 1098997070630109332) (lf 3490073) (lf 116009617293350))) (node (node (node (lf 11074084997) (lf 8560054939110678544396) (lf 11074084997) (lf 11074084997)) (lf 9076653868811560468630) (lf 7852597349) (lf 16107724992)) (node (node (lf 122889) (lf 1044925280483246116) (lf 122889) (lf 122889)) (lf 8412634141899923931268) (lf 1135039063399366860) (lf 136355549347960)) (node (lf 12550660251) (lf 1062963875027648652) (lf 16980598971) (lf 1117009268706312276)) (node (lf 1044936279962468516) (lf 2023575) (lf 3547567) (lf 116011630624828))) (node (node (node (lf 10134610055) (lf 87970460172302) (lf 10134610055) (lf 10134610055)) (lf 16711622825) (lf 7449927719) (lf 900825488791502872)) (node (node (lf 10268876947) (lf 1044928579018129450) (lf 10268876947) (lf 10268876947)) (lf 44535120437257) (lf 132507057856721) (lf 116561923440716)) (node (lf 10551960982613777367054) (lf 5436465229) (lf 2056439) (lf 1117024663211278420)) (node (lf 7315218469) (lf 16711885001) (lf 3408225) (lf 630578718649188360))) (node (node (node (lf 756688309476966532) (lf 765702107344224292) (lf 756688309476966532) (lf 756688309476966532)) (lf 1126004372998013082) (lf 128108474212521) (lf 105564391850014)) (node (node (lf 10268893319) (lf 1062953972912341052) (lf 10268893319) (lf 10268893319)) (lf 8560262142083443769480) (lf 16980549861) (lf 1116998272918945846)) (node (lf 1008911880453079192) (lf 1080987069898670284) (lf 16980582593) (lf 1098994316951322636)) (node (lf 11289920813158002606098) (lf 137453047988378) (lf 3277173) (lf 8560054936911655288840)))) (node (node (node (node (lf 1138823) (lf 936836692819181580) (lf 1138823) (lf 1138823)) (lf 134152767963284) (lf 106994141370981130044981282) (lf 1573027)) (node (node (lf 112159649513604) (lf 107762877497404) (lf 112159649513604) (lf 112159649513604)) (lf 1630403) (lf 8389501005) (lf 1573032)) (node (lf 6789122479188201341064) (lf 114912724082829) (lf 13872496543862660726840) (lf 1117024661466447930)) (node (lf 1035927981128999074) (lf 729111) (lf 3211559) (lf 950360687853895722))) (node (node (node (lf 13221601413) (lf 882782497342455820) (lf 13221601413) (lf 13221601413)) (lf 1405189058262908952) (lf 16443580645) (lf 1080950782188306456)) (node (node (lf 663561) (lf 882796790993616934) (lf 663561) (lf 663561)) (lf 5302198343) (lf 16175194347) (lf 12886425658)) (node (lf 10805797005) (lf 100949364644900102929432590) (lf 16846315707) (lf 136355549544568)) (node (lf 1400875) (lf 6510288969) (lf 3293511) (lf 129756532932668))) (node (node (node (lf 13356032135) (lf 765690006005432334) (lf 13356032135) (lf 13356032135)) (lf 34638710399027) (lf 15503777959) (lf 131954281480216)) (node (node (lf 14295441557) (lf 8707718980185845383210) (lf 14295441557) (lf 14295441557)) (lf 99135754527527676485877768) (lf 7852679219) (lf 138552693194836)) (node (lf 105014032031887) (lf 53331750395977) (lf 1958079) (lf 116007604027400)) (node (lf 499749) (lf 761931) (lf 3539297) (lf 639585917903945736))) (node (node (node (lf 900812294652502148) (lf 1044925284241702948) (lf 900812294652502148) (lf 900812294652502148)) (lf 1564735) (lf 136904835670185) (lf 16107421726)) (node (node (lf 10671546503) (lf 1071964470836232252) (lf 10671546503) (lf 10671546503)) (lf 7181279307) (lf 2023543) (lf 1080977172481032246)) (node (lf 1351843) (lf 1745107) (lf 1135043461647171776) (lf 950352989795991572)) (node (lf 12550824083) (lf 6241820749) (lf 3449251) (lf 1044909887320457224)))) (node (node (node (node (lf 1335435) (lf 7674584201973245181964) (lf 1335435) (lf 1335435)) (lf 34638441930791) (lf 1876131) (lf 105565331415094)) (node (node (lf 113810124955787) (lf 1062957274937262148) (lf 113810124955787) (lf 113810124955787)) (lf 97926681079912863791333380) (lf 139104127639757) (lf 116561118822484)) (node (lf 7969822190145161560200) (lf 130306155323589) (lf 16712114393) (lf 927853686309896268)) (node (lf 101716168335525) (lf 1777863) (lf 3162419) (lf 950373881993625642))) (node (node (node (lf 1105927) (lf 1098955282677465100) (lf 1105927) (lf 1105927)) (lf 12416639129) (lf 15906676933) (lf 16107372568)) (node (node (lf 10403094675) (lf 1071947978161750054) (lf 10403094675) (lf 10403094675)) (lf 13490512007) (lf 16040943823) (lf 13691781196)) (node (lf 10738679956) (lf 131405666967695) (lf 14020088513050675347548) (lf 1080977173688991816)) (node (lf 1053944578863022218) (lf 8120901657) (lf 3359055) (lf 950373883738456132))) (node (node (node (lf 4899151881) (lf 1044913185855340558) (lf 4899151881) (lf 4899151881)) (lf 105015911276715) (lf 1621353597059760200) (lf 9298059816646293913624)) (node (node (lf 1745045) (lf 8560226092389193351210) (lf 1745045) (lf 1745045)) (lf 128107132035269) (lf 2007157) (lf 138555109113976)) (node (lf 855771900802187406) (lf 114912858317001) (lf 2072801) (lf 950350790235832332)) (node (lf 892989) (lf 614427) (lf 3260777) (lf 6272631650169745866760))) (node (node (node (lf 11476770955) (lf 801734202898137130) (lf 11476770955) (lf 11476770955)) (lf 12953575607) (lf 7449976939) (lf 1080966175753977886)) (node (node (lf 31337759301653) (lf 1071984262045827132) (lf 31337759301653) (lf 31337759301653)) (lf 15772278987) (lf 16712130791) (lf 9298276005921082507318)) (node (lf 1351717) (lf 64327135043605) (lf 3318163) (lf 14161281084)) (node (lf 12416606373) (lf 778319) (lf 3391869) (lf 7674701293364533772296)))) (node (node (node (node (lf 4630585349) (lf 765688906493804556) (lf 4630585349) (lf 4630585349)) (lf 9076653869361651925158) (lf 1990891) (lf 113262583898190)) (node (node (lf 113259295359110) (lf 7674611236765148987428) (lf 113259295359110) (lf 113259295359110)) (lf 125907840344261) (lf 1135039063399416036) (lf 131955086917708)) (node (lf 1269899) (lf 1062963875027697860) (lf 8389615675) (lf 1135019269169315916)) (node (lf 101716168319113) (lf 2023635) (lf 3211577) (lf 116010422599730))) (node (node (node (lf 9597689991) (lf 8707800028486463782924) (lf 9597689991) (lf 9597689991)) (lf 12953526441) (lf 15369543845) (lf 864793393237540888)) (node (node (lf 1243006692703223812) (lf 8707691958588081111082) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 8486430125394151096454) (lf 16175194345) (lf 1966272)) (node (lf 1302559) (lf 936862535504150670) (lf 16980599021) (lf 1080980472492359756)) (node (lf 352269) (lf 14564368537) (lf 3359067) (lf 1071986467847127148))) (node (node (node (lf 110512261111943) (lf 7674611227969055965204) (lf 110512261111943) (lf 110512261111943)) (lf 138001260109995) (lf 128108608430249) (lf 9150539907251877609496)) (node (node (lf 2080563219) (lf 9003074050948594499626) (lf 2080563219) (lf 2080563219)) (lf 8560262142083443769540) (lf 13724936103172250566740) (lf 918839889314283574)) (node (lf 15100813471) (lf 123709085556937) (lf 2040001) (lf 116007872462860)) (node (lf 7315169293) (lf 1728667) (lf 3285391) (lf 747672308961034248))) (node (node (node (lf 13624270987) (lf 882798996190953514) (lf 13624270987) (lf 13624270987)) (lf 12819292319) (lf 15906726091) (lf 1116998271308333086)) (node (node (lf 10330573028832560988180) (lf 8560172060188781084734) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1679437) (lf 2023655) (lf 131954281758778)) (node (lf 1368103) (lf 119311307415701) (lf 3277077) (lf 116009483075620)) (node (lf 16443138197) (lf 12986944728738600517712) (lf 131952335323160) (lf 639588116927201292))))) (node (node (node (node (node (lf 1106053) (lf 738678309214519308) (lf 1106053) (lf 1106053)) (lf 134152768077988) (lf 123709555343520) (lf 123156577935456)) (node (node (lf 630797) (lf 855781796473192498) (lf 630797) (lf 630797)) (lf 106115624272032) (lf 16846250155) (lf 1080987066475216926)) (node (lf 88520954912905) (lf 100344827939109294114897932) (lf 13872496543863466164312) (lf 1080980471284400186)) (node (lf 127005875314855) (lf 1098995421161226388) (lf 3359007) (lf 1062965521677123622))) (node (node (node (lf 13221568645) (lf 8707628891700623392780) (lf 13221568645) (lf 13221568645)) (lf 1515577) (lf 7047258181) (lf 6862900447727854010392)) (node (node (lf 663567) (lf 1062939679261163556) (lf 663567) (lf 663567)) (lf 8412670170696942895236) (lf 1957999) (lf 12886392886)) (node (lf 12550627475) (lf 1695823) (lf 2056435) (lf 1135023667215827028)) (node (lf 1044928033423917192) (lf 1108004269683425430) (lf 3195205) (lf 114354779979836))) (node (node (node (lf 11208351879) (lf 936836692953399310) (lf 11208351879) (lf 11208351879)) (lf 16711622809) (lf 16040927463) (lf 918839887301017624)) (node (node (lf 1220755) (lf 1062942977796046890) (lf 1220755) (lf 1220755)) (lf 57729259970569) (lf 16175177937) (lf 16107798604)) (node (lf 88521357615247) (lf 53331750412361) (lf 2056431) (lf 1135039061720793172)) (node (lf 4093992973) (lf 14564270233) (lf 3440993) (lf 7674476113383164837896))) (node (node (node (lf 900803497552822404) (lf 90170691387428) (lf 900803497552822404) (lf 900803497552822404)) (lf 1126002723126591642) (lf 136905372803273) (lf 131952670916638)) (node (node (lf 12282175639) (lf 936856480001851452) (lf 12282175639) (lf 12282175639)) (lf 8560262142083443753096) (lf 16980549845) (lf 1135012671428460598)) (node (lf 319523) (lf 1080987069898670280) (lf 16980517089) (lf 950352989393338382)) (node (lf 12550856883) (lf 6510321749) (lf 3309941) (lf 8707628889501600137224)))) (node (node (node (node (lf 1204359) (lf 1062937482385784844) (lf 1204359) (lf 1204359)) (lf 1499191) (lf 1892581) (lf 1597632)) (node (node (lf 1171471) (lf 114359947362364) (lf 1171471) (lf 1171471)) (lf 1663171) (lf 13429788191944845590604) (lf 1966248)) (node (lf 7969714099905612644488) (lf 130305886871749) (lf 13872496542763149099064) (lf 1135039059975962682)) (node (lf 1035920284480454790) (lf 581655) (lf 3227943) (lf 116009885728810))) (node (node (node (lf 11074183301) (lf 936825693676208140) (lf 11074183301) (lf 11074183301)) (lf 171531867463704) (lf 15638241477) (lf 9297870665461944008728)) (node (node (lf 1225023080049508360) (lf 936839987327369254) (lf 1225023080049508360) (lf 1225023080049508360)) (lf 98531217785703672605851654) (lf 16175194343) (lf 123157785346106)) (node (lf 10403094669) (lf 131405666967755) (lf 16846250171) (lf 138554572800124)) (node (lf 102266058326154) (lf 8120967257) (lf 3424585) (lf 130856044576828))) (node (node (node (lf 7305658333200028598407) (lf 7674611224670521081870) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 34638710399019) (lf 9076870068535266164902) (lf 1116998270905679896)) (node (node (lf 10268876933) (lf 7674728333653995716650) (lf 10268876933) (lf 10268876933)) (lf 99135754527527676485861384) (lf 16846332147) (lf 16107962464)) (node (lf 105014031999119) (lf 5436448841) (lf 137455464202430) (lf 1062965519663857672)) (node (lf 303117) (lf 761883) (lf 3309923) (lf 765699906710355976))) (node (node (node (lf 2885804043) (lf 1062939682751217700) (lf 2885804043) (lf 2885804043)) (lf 34638576148511) (lf 9150666052579048063176) (lf 6863008537417445982238)) (node (node (lf 12282224791) (lf 1044949469739221052) (lf 12282224791) (lf 12282224791)) (lf 13893214411) (lf 8121147447) (lf 1080980471015964726)) (node (lf 1368227) (lf 1728707) (lf 3195139) (lf 116008409333780)) (node (lf 16308986035) (lf 8389369941) (lf 3506553) (lf 1062924286098374664)))) (node (node (node (node (lf 1597579) (lf 8707601870102859120652) (lf 1597579) (lf 1597579)) (lf 93696104703966975552176150) (lf 1925351) (lf 107215270101046)) (node (node (lf 113810124955783) (lf 1062963872007028816) (lf 113810124955783) (lf 113810124955783)) (lf 97926681115941660810297348) (lf 132507057823949) (lf 16107700392)) (node (lf 3959676955) (lf 114912724033677) (lf 16712114361) (lf 1008918479602712652)) (node (lf 92919941079177) (lf 2023641) (lf 3195187) (lf 1044951123436044330))) (node (node (node (lf 2617319431) (lf 7674728317161321299980) (lf 2617319431) (lf 2617319431)) (lf 106115288719529) (lf 15906676901) (lf 136349643374616)) (node (node (lf 12013756563) (lf 801734196187250730) (lf 12013756563) (lf 12013756563)) (lf 15503843527) (lf 16040911055) (lf 13825998926)) (node (lf 10738679948) (lf 113813078204559) (lf 14020088513050675216444) (lf 1080987069293789256)) (node (lf 1053944578863022218) (lf 15101272277) (lf 3457359) (lf 1062965523690389572))) (node (node (node (lf 9740205143286557491204) (lf 1062927584633257998) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 105015911276699) (lf 132506789404873) (lf 1080976070956122136)) (node (node (lf 1237015) (lf 8707800044979138199594) (lf 1237015) (lf 1237015)) (lf 114912455598217) (lf 66528306159701) (lf 1080966177364590646)) (node (lf 855771350710796430) (lf 123709085573325) (lf 2072769) (lf 950352989259120652)) (node (lf 892941) (lf 104576584825608356753915930) (lf 3342697) (lf 738665109706276872))) (node (node (node (lf 13624254603) (lf 828755800662409258) (lf 13624254603) (lf 13624254603)) (lf 105015911309471) (lf 7449960491) (lf 918839887703670814)) (node (node (lf 31337759285257) (lf 1071986461069115452) (lf 31337759285257) (lf 31337759285257)) (lf 13893197963) (lf 16712130743) (lf 900825491073204282)) (node (lf 11342749829) (lf 102762974726248130400632900) (lf 3326217) (lf 116012436684880)) (node (lf 12416606357) (lf 778271) (lf 3416479) (lf 8560145008904202862600)))) (node (node (node (node (lf 4630683653) (lf 7010528436916257636364) (lf 4630683653) (lf 4630683653)) (lf 9076653869361651925142) (lf 1925283) (lf 123158188548192)) (node (node (lf 113260302033034) (lf 8560054952304818077732) (lf 113260302033034) (lf 113260302033034)) (lf 117111478853765) (lf 1080994218402152652) (lf 131955221135438)) (node (lf 1532059) (lf 936861435992506508) (lf 2072827) (lf 1008919579114340430)) (node (lf 128105521160357) (lf 1728663) (lf 3277113) (lf 1062965522482430002))) (node (node (node (lf 10134560903) (lf 8707908114877520871436) (lf 10134560903) (lf 10134560903)) (lf 12953526425) (lf 7449944167) (lf 8264979098121896673304)) (node (node (lf 1243039678052057092) (lf 855777391849996330) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 1646665) (lf 132507192074449) (lf 16644571256)) (node (lf 10551960965571011592206) (lf 1071971074416656526) (lf 139105067245805) (lf 1080987069562224716)) (node (lf 892971) (lf 15101272265) (lf 3391835) (lf 5239505895649074839560))) (node (node (node (lf 92919001325701) (lf 8707628896098669903892) (lf 92919001325701) (lf 92919001325701)) (lf 855786745484361882) (lf 132506789388489) (lf 9298113859841822457880)) (node (node (lf 3691241495) (lf 1062947375842558002) (lf 3691241495) (lf 3691241495)) (lf 7969930299079227113608) (lf 16980549875) (lf 927847088569040950)) (node (lf 12953329817) (lf 132505178579145) (lf 1974497) (lf 950367282910494732)) (node (lf 7315365901) (lf 2056395) (lf 3342703) (lf 765686707470549000))) (node (node (node (lf 11476885643) (lf 936842191719497770) (lf 11476885643) (lf 11476885643)) (lf 864796144299327646) (lf 15906726059) (lf 1135012669817847838)) (node (node (lf 10330573028832560988168) (lf 8560226103384309628990) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 59928551710789) (lf 2023607) (lf 1116998273187381306)) (node (lf 1324114369164140578) (lf 134704470204565) (lf 3293461) (lf 950373881590972452)) (node (lf 12416491669) (lf 1585320401457348696) (lf 131954482806808) (lf 7674485122781442850828))))) (node (node (node (node (node (lf 1138821) (lf 765699906978791436) (lf 1138821) (lf 1138821)) (lf 134152768077972) (lf 942183) (lf 16107503779)) (node (node (lf 13758472331) (lf 101165807665208) (lf 13758472331) (lf 13758472331)) (lf 565315) (lf 15772246187) (lf 1117024659587399710)) (node (lf 101715631349897) (lf 114912724082885) (lf 13872496543863466164280) (lf 9150539925943575281722)) (node (lf 127004935774343) (lf 729159) (lf 3473695) (lf 1071972720931880998))) (node (node (node (lf 10000375941) (lf 9002776796880513089548) (lf 10000375941) (lf 10000375941)) (lf 66524279136281) (lf 7852564549) (lf 7379409281792660979736)) (node (node (lf 106505) (lf 765703200144965670) (lf 106505) (lf 106505)) (lf 8412670172895966150788) (lf 201218077835366) (lf 123157516910646)) (node (lf 12550627467) (lf 100948774286038799349235726) (lf 2056427) (lf 131956429291616)) (node (lf 1044936279962468488) (lf 6510288981) (lf 3260741) (lf 116012436029500))) (node (node (node (lf 13355835527) (lf 1062937482520002574) (lf 13355835527) (lf 13355835527)) (lf 9150449853405433495704) (lf 16040911015) (lf 954868684320047128)) (node (node (lf 10268876933) (lf 1071950177185005610) (lf 10268876933) (lf 10268876933)) (lf 57729796874249) (lf 16175145169) (lf 16107814990)) (node (lf 88521357582479) (lf 5436465225) (lf 2056383) (lf 1135039062526099552)) (node (lf 7315365931) (lf 16711884953) (lf 3490145) (lf 8707493781512778776584))) (node (node (node (lf 900812293645844612) (lf 882795697656070180) (lf 900812293645844612) (lf 900812293645844612)) (lf 9224227823600260169882) (lf 136905372803241) (lf 12886196254)) (node (node (lf 10671546515) (lf 1044942872669356092) (lf 10671546515) (lf 10671546515)) (lf 1663051) (lf 16443547861) (lf 1080973873946099766)) (node (lf 352291) (lf 1080987069898653896) (lf 16980517057) (lf 116008006680590)) (node (lf 12282388627) (lf 6510321741) (lf 3408249) (lf 882780298319200264)))) (node (node (node (node (lf 1335431) (lf 6272631652368769122316) (lf 1335431) (lf 1335431)) (lf 34638441930803) (lf 1925349) (lf 1966243)) (node (node (lf 5301723147) (lf 127554087092284) (lf 5301723147) (lf 5301723147)) (lf 1613893) (lf 139104396091627) (lf 131953610522678)) (node (lf 7969822190145161576596) (lf 112713566560397) (lf 16712130805) (lf 131954818678856)) (node (lf 8486322021408760414342) (lf 103367511432038938879508502) (lf 3309863) (lf 950363986388828202))) (node (node (node (lf 13221666949) (lf 1044912086343712780) (lf 13221666949) (lf 13221666949)) (lf 12953526455) (lf 15638241445) (lf 131952670867480)) (node (node (lf 3422724115) (lf 1044926379994873894) (lf 3422724115) (lf 3422724115)) (lf 13893181639) (lf 132507192058063) (lf 16107651130)) (node (lf 10805747853) (lf 114912858300559) (lf 2072701) (lf 1135043458425127032)) (node (lf 128655344099490) (lf 6510288921) (lf 3391821) (lf 134154579509308))) (node (node (node (lf 1122313) (lf 882783596854083598) (lf 1122313) (lf 1122313)) (lf 33539064487979) (lf 1908841) (lf 1135012669415194648)) (node (node (lf 1220741) (lf 8560172049193664806954) (lf 1220741) (lf 1220741)) (lf 110514274869385) (lf 16846315699) (lf 16644964472)) (node (lf 720663361889681550) (lf 6510223437) (lf 2072825) (lf 950337596096102412)) (node (lf 892965) (lf 680011) (lf 3178857) (lf 87970057519112))) (node (node (node (lf 9597722763) (lf 765703206855852070) (lf 9597722763) (lf 9597722763)) (lf 12953575611) (lf 8855486620552901755048) (lf 1080963976730689566)) (node (node (lf 12282159239) (lf 1062963868517138492) (lf 12282159239) (lf 12282159239)) (lf 15772262603) (lf 16712130803) (lf 1080987068085829686)) (node (lf 1400995) (lf 1990867) (lf 3252619) (lf 1062965520469164052)) (node (lf 16308920467) (lf 8389369933) (lf 3187075) (lf 1071931485487333384)))) (node (node (node (node (lf 7158066364012550996100) (lf 747674507984289804) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 135802102669479) (lf 1990887) (lf 131953610481718)) (node (node (lf 86871016292486) (lf 1062977066146562152) (lf 86871016292486) (lf 86871016292486)) (lf 97926681115943859833552900) (lf 139104396091597) (lf 136352328122488)) (node (lf 1302683) (lf 130306155323533) (lf 9187586568371679461560) (lf 131955087114316)) (node (lf 128104447402149) (lf 1777815) (lf 3359031) (lf 1062965521945559082))) (node (node (node (lf 4764803079) (lf 8707745985290935238668) (lf 4764803079) (lf 4764803079)) (lf 136901614297257) (lf 16443547845) (lf 138548666662936)) (node (node (lf 7748434236364146507923) (lf 828755793951522858) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 13893165191) (lf 16175194349) (lf 14228652116)) (node (lf 10335977612) (lf 131405532717199) (lf 14020088513050138345532) (lf 1135039060915486792)) (node (lf 352293) (lf 14564368585) (lf 3391829) (lf 1044951125986181200))) (node (node (node (lf 92919001325703) (lf 765699907515662356) (lf 92919001325703) (lf 92919001325703)) (lf 105015911211163) (lf 132506789404841) (lf 8265096191712208519192)) (node (node (lf 2080579607) (lf 9002947950159027896362) (lf 2080579607) (lf 2080579607)) (lf 119311039013001) (lf 68727597867093) (lf 9150422830154240180278)) (node (lf 10805829785) (lf 132505178595533) (lf 2040049) (lf 950357387305697292)) (node (lf 4093943821) (lf 1728715) (lf 3244397) (lf 7674584199774221926408))) (node (node (node (lf 10403045515) (lf 93469226270762) (lf 10403045515) (lf 10403045515)) (lf 12819325111) (lf 16040960235) (lf 927847086958428190)) (node (node (lf 48932092846101) (lf 1099008059235991612) (lf 48932092846101) (lf 48932092846101)) (lf 15772246155) (lf 2023667) (lf 927847088837476410)) (node (lf 15369314469) (lf 102762089264516544363790356) (lf 3522833) (lf 129756533358700)) (node (lf 12013838485) (lf 1843297) (lf 3506557) (lf 8707800026287440527368)))) (node (node (node (node (lf 9463472261) (lf 7231889365801174908940) (lf 9463472261) (lf 9463472261)) (lf 9076626847213796245654) (lf 8929278100447367282850) (lf 16107700259)) (node (node (lf 113260302033030) (lf 8707628904894762926116) (lf 113260302033030) (lf 113260302033030)) (lf 125908377247941) (lf 1135039063399416012) (lf 131955623788628)) (node (lf 10671579283) (lf 1062963875027697804) (lf 16980599027) (lf 131955221332046)) (node (lf 128104447385737) (lf 2023623) (lf 3309881) (lf 116010825252920))) (node (node (node (lf 11208302727) (lf 9003074034455920082956) (lf 11208302727) (lf 11208302727)) (lf 16711688377) (lf 7047274567) (lf 1080966175351324696)) (node (node (lf 1243039678253408260) (lf 882798990016872490) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 57729259987013) (lf 16175194321) (lf 16913006716)) (node (lf 10551960982613777399830) (lf 1071970524325265550) (lf 16980549869) (lf 1080987069696442446)) (node (lf 4093992997) (lf 16711950553) (lf 3318163) (lf 720652915320127496))) (node (node (node (lf 110512261111941) (lf 936830091722719252) (lf 110512261111941) (lf 110512261111941)) (lf 1126004372998078634) (lf 132506789388457) (lf 1080987066072563736)) (node (node (lf 10268893331) (lf 936849882932019256) (lf 10268893331) (lf 10268893331)) (lf 8560226109437932765320) (lf 16443662549) (lf 954868686333313078)) (node (lf 15100813465) (lf 1008921229322191048) (lf 1974465) (lf 1044951121422778380)) (node (lf 1466419) (lf 1663131) (lf 3482023) (lf 7231889363602151653384))) (node (node (node (lf 13624500363) (lf 1044928582776586282) (lf 13624500363) (lf 13624500363)) (lf 12953575609) (lf 16846282987) (lf 1080973872335487006)) (node (lf 88520954929301) (lf 100344237589254090412032012) (lf 2039929) (lf 1135012671696896058)) (node (lf 1324114368157466630) (lf 1098997070630109380) (lf 3326229) (lf 1062965521542905892)) (node (lf 16443187365) (lf 1585320401457348688) (lf 131952335372318) (lf 6272559594774731063308))))))
set_option maxRecDepth 524288 in
private def p15777 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x22a4e5c52907c5272600f831c938f021c4dc49c580f2128a4e1c38d0a0603f24e0c01f0116002c03249af89a626ba4dfc481066e0a32285c2270a1526f6076827b09fa08824ddc2af067526661db899893730bc418e49b781b2089c07e49a38862126a4c3c28f06e903a607780e892c70f9426b89071237246c1ba495f86ee16dc2e183fa92b3034c27440e781ce005a4abc04f059124de21b82a2925f0f4c193490387ca135c2fcc3fb12360de22fac0e7016d17c61c08931041517be0c189368bd7135c48545e986120f8a2eec021004a0be2270c041074903a6074801687e70fcc27045db87e2240a089c16f022517661f889868bab05bc4ac45cd82de24ba0f0c16903c105061fa814088030fc420041e382d2078a0bfc16502fd05f60b2817c85270a1c149432787e60c9a1bcc36906f10dd61b4837487ff0fc41ff413d87ea04f20a1c3f502850cae1f9832a86530fcc194456d8be215b22d2c5f10b4915e62f885788b7f17ac2f445ab8bea16aa2d7c5f50b5d0f562fc83d48b4316842ee45bd8b4217522d4c5a10b510ab62df82ac8b3b176c2ce457b8bb615ea2ddc5ef0bb1102e2e6840a87ab16ec1ea45ab8b7a0f52156c5ab055906060b28180827f03741fa813e87f70fc41fd437f876e0dfa0a8c11702ae03840a8490b89da242a4a9c36b12c50a5e00e82968a5b05bc4a94237846e255a295c16f12bd13460b7852c854b05bc295425f82de097a144c28905490e161b784d0816f0dc405b417982d605e20c7c16d031d06460b68190835b05bc0d6418d82da06320c5c16d031506260b6818887030dac1c242f986d60e02146c28d05f10a8614482a085470a2415142bb85160aea0d7c16f035d06ce0b781b2836305bc0d847d78fee1f5a0f8c17103e117261de85c88bc709d44d1427182b209c227bc4f70bc506d60b781b48b0b05bc2c249b5822e09ec076815487070ee41b580d30705138609e83d3064d0e0e270838287f30ebc1f880fd13060fe24d9c01f00c526661b580d3133126c615783a48b930d6c20245b18b9216c2237c42f08dd0ff61f883fc93570d144d549af817225e228fc5210a3e107a2d6c5eb0b5926b627e827c8a1713b428549a9877626a21bbc36906ed26ae15582ca931705ac1024571840a262c1034003800616fc2b849a989ca25ca251c16f0945269e06b80fa934b049c17883e28b470e8408645778b4615da2d9c5f90b6524d60b7893486ff0dac1bf496186d625824b9c36b12e5160e1d985828bcf179c28449a381da2686091815492e314a408e8970933f148c4b8499d811204da2c1c0fb0b06142210dc8ff12a2022a10cc2190746086a4cdc36909ae0de24ccc4e50705265e076827b1209265648e81308bcf16dc2f3496787e20eb41f4896692570dac4954993803e022a2cbc5f90b2d16e608e8132871f17e42dc838e932313dc27d841e8bbf0dac06583bb070516d62ef85b484e3045c138498f86de0f8a4c6c8ff002d262e067817893130e3407c498787560d441fd498581f6260e2e285818bd61602277c4f309de107a4c0c2ed12ff12c419c497d8a4e149420f45e386de178a4bdc52904f215324bcc36b07050dfe14c837e92ef10a424d497586d60dfa2e3c5c90b8d25ce065838280d7045c0aa406980d20014035497183ca0982138c27101da05424b7c0c9026525b6065813292d7031c060801692d3245c29a45f38bea17ca4b3c53507fa245e48b85f292cb09dc0f2821c8bdb171c2e485ec85ef049c17b83e292c70edc1c0496185320e024afc0730945112622584490749160e2f685c90b052576188833892b701f41f1492f888e120c497819092b311f40d7425580860e920a5c255029609f24abc4f512ab0f0c235851692a701e40d8495186220f8a4a7c2b105c5253618783e2836b01cc0da494b8566005a14ac28706e60a524a4c3b70749251e23b849a928b049c09280168adb15b40014943886a126a0a6c14d012d1fde0b587e903a206e40e987c50fc21fdc0398934928312141f142a785120c641534297850e109c1b982968bcb0c341f145938bde164a26cc3dd063d02f626c80bd0ae6179249fc047074924f614482a69277012c1d245e38a4a13422c6c5a70bb6178a2c4c5ef0b1115be2b7858c927311e423d83e2926f03bc110493588fa06c20f0c0af03c124ce08e826092630a24018843b054515f6144803108760a922b9c5730af916562f88594925f002c0d8492d923a04da495c3b7070524a60b58031087605e22c2c48700fe06ca251c4830361127e24f840f0945027e2fc8584813b0274005809e8e6724a439883430e6524a61a683470e71249e01a844102fd249608d892380fe0f8a296c079036b11f40da435586aa0bb419d414f822e053a295c48503610b96296852b083d0b7e172839305bd1206240847f07c5248617983e308fe0cfa48fc3c50221247608c811b002d246e2e185b78bea16da48cc1210101245e2fa85c2922b0bd419f4913874a150c1f14911855e0bb41a9833a921f148c2a0490d85da0c6a12fc4830369044e0d681b1023a121424383e28217044c1cb810a84bb097c1f0825c885710ac236490b8766089c284490984820442483c3f1074e0f941fe4905822e0542481c3e7069e0ffa17fc3e7069e0bfa480c3e707e20d3c1fcc3af07f123fe038807507c5) (q (ReplayFast.packedGroup 6 0x102e1dd840b12da016448e43b389ce18ac2f6866f0d0a2a141d983ef07fa170c2f989710ce6146c11783ef0a5e0bec31f868301a617c426985328c7f17cc1f7852f09ae14ce53e85328bdb1a143158a8507de0bec1d983fd0bda171434185bf01a6242c26985f104761992273c4e70d9908d611a85ee8c130cf419f82af06cd0fb605c80d307da1d02303c5291246098a273c4e7150a0eb41f783fd0b8616dc30380b91336034c36443d587de0eb41fe8369074e135c1ea460795120bec11785f109a617f22f8c5f112f117f61f783ad0bf70ff42e1834f05590f562e185f30b820fd41f781150a360f5417ec2fd0a65139e2738a8485cf0b9c17f44e787de0eb41fe85c50b020d3c27380b901a6240c32c86ed044e269a273c3ef075a0ff42e285bf0b8616bc2e0809f0bf6089411d868f09da04fc28484d70d3e1a44303860909cd17ee1f783ad07fa170c2d785c1013e2a244d785fb0bfa18e4273813f0c7d26be1d683fd0b8a16fc17d80d70d52089c48589af09a617c61db85f089cf0dac17d811d0a5209bc14e813704c60f8c0f6808300e60b9c243828d05fe0a3c1c082f909ce0e5425989ec95131b241a783ef075a0ff42e18a8789ae0ab62f985af07de122c1564a858aaa1b424f2c26f023a14a4131815d019208f451789e500e6128c4f64a8392620e02510c34f14412a060b5820294ff034c27285f094fb122c3444a77819229da4b9c8bb0a06236a49bc1c9077624dc4b94a7b83d629ea086c391073a043253dc0df016d27961ca89e494f30f8409845ab82e205b410f45a38726168a286c03b003e019a205c0c903920eec4b984370546102c09c450782360324120899302150fae1b483eb0b550e2628383890a1901660718059021929de03089ee821f0324120810e945b034c4bc496381d602c400b45f987ca17e21d3c3a712c5142e1d9850a936f0ecc4db437d886e0df217ac2f51459267e03c81ac92e309dc4b8427584ea267a4afc3a707ca257a1dac3b505f129d608b8157026525261b5894894e70f8c4dfc07b137d259627e896494e30db414583c709e20e9246ac8d5037223ba537c11d04de27d20ecc0c9027105ce0b981c103b2071212bc25707c529ae27e8a6a94db047429183e283930eec0e44a6b81ca0e92534c07303650df61be828888ff111423f841e92070eb44814a67800a2996005808a854f00ac21982a694c707dc1304927835a06bc0038a5e899701cc49a416582ca249a05ec4cb017929860148a2894bf103c0bc4a5d80e606b252dc42f14b300a40bc4a57885e067c52ac02302f116ee2dd85ce94a70b640334a51807e063a527c03f00c5293604886c69497024435a4a49807e0632523c0c902c5291601a8a3c8427084c0be4a438b1205f2083c10702c5290621e8452947f00e451ec44302fd28ee03c825e8d3b0d2434e4a3983fa04da51bc201026d27ce1d389f2946b16f42c84a3380760262518c47d0a5928be0ae8138856b12bc15a8338853f0bb41ab8495053e0c6a516c0931231228e1d58400913b011422341db88fa075e21a849c8393032c17c41c38386230c0db88a2838706e40e5889c838307040e4881b038620420e4c1c903b5070641888a5038223120e2ca2d038a075c44f4a2d904a06fc40a4a2b804628a621a81788bf30e9c2fc4a279142073441641db83b62262512c483035d288e1d683fc94430f9c1fd4a1f812a024c00b4a1d875e0d440298401130626da27dc16d02d60692223c19109f6111c2a649af8b7e16044d74953876e254a50dc2b305b903ee1d980fa9433047409a49af8766242c4d780fa8b0713b42c14961876e258250bc3b705c514d620a846c8817009c01582f887a3045c09a43cf8a3614d2175c06f01350ab6299808507a100de1e782e905d60e3c2058037055928561ee831a93b7056450a45f587ca0e9c4ed411f823e17d250ac1170265284e199836293b70d3c4ed40e781d6039a508c41b0939283e0d68a08941b122c29b4a09941206dc0e681cb10352826504880f03a22262505c1b7039e072c4624a09837606e4408498587d60de2480c9851201179e13082a504b90fb61d484d707da179a2c1c0d90b051f263fc80a70f91254e157835905c50a7608e89f481a30a740688952940f001c0324a0580f2005a501c47d1285280603981b093ff0d5c19e49fd887213a22f6c5eb0bda241a4fdc28f063927ce1f283fa83cf081c10581e702ea27cc00b49f9890e01fc0d8499f8246267a231c45b08c6107a4fbc00713e527d6294826093e7021c49644b5810604da07ec5c50b0217042cb80d901f603f405c804f040e069c0ef817b042912ce25a84b3083d27c621982a293df090408549ed8a5215324c0c357130127ae1cf82e293d30abc19c49e780ae038c08643d187a20c0a150c02b054127961d1810e93c7247409943f385560fca486c35712190f4e1c983a102210cae21d893c827f09b408a813e86530cac194838d07a604f24f0c2af06c5277e23b849c93bb00fc0d145e78bce0de24edc98507f5276628e854093af00ac151498980de022a166c3bd08090b2e16682cb06e626224e1c0d3026d0ec61d884d307020a3c16689c305910096012806493ab13f413d854c8b6b00ec03243f381220fca2c3c5b50b0d274e18b808a93a3023405649cf89f207a41c249cd91fe) (ReplayFast.packedGroup 6 0x135c15f850485cb0bb41ab82b5121a125424882e481fb157c07e4283862e2572117c3df02560c820c5c0b9025e27ec1bb40fd845e14a413783f702ba03f41bc8375075a2a1436a85c50b7e170c2db85c1053a0fd44b8863901ba13b40c582830a0a18bc22782bf0cb20e044a480d303f202244b0834a857f0fa41d6836913360e9c1c7801d084a10fc15f845305260dfe2d285d08317134c26b83810cb103f61d68a850daa17142df822f07ee03f40c5890b06ea25c4374418b81fa2a141fb84d309ae0dd434d818b0e7503f606b83ad150a1b542e285bf0b8216cc04f822f023a14a4137829d0bde183c07e890b0dda0dac1f182ed0dd60d241f986e706fe07ec4b0465585de06c207ec22f0a52183c2f783ad150a1b5426985c50b7e0e04376869f09da089c285823b01f9183e2f783ad150a1b542e285bf0bd61aa2194c09106510e0608e836b1292034c4a683808bdf25c4117437986ea1952117c22f07ee0dd4362418b8476062a07ec44f01f908d60698380845f15540ae83ad027608bc1a0834906a217bc38687030e020fa436a85c10b86027c2db898506f213f413982350d2117be1d686c705da18cc06b85ef013e170436a89070e6e252c3a245ef822a04f40468962845f08bc357437985da0d4c488894b012e1c144e384d7130d08be4c683ad080217142c085c1013e15540ae811512e613f413986d10c66183c308851b01ae04f4346822f011a17bc48886c100a603e405c81e709a60de24c7c2ed06a627a24c6c15d0d5e0eb420085c1013e18cc08a80d7149a04f24c2c6af12e704fc354496392221b02337c16b14110a7e14f866e85cb107c172898e92970a644b0812f0639252606986848b1f163c18e40cd84820332098c3df026124de1ce80e31319248e219893c923700dc38b437d805e0df2085c5a10b21030e061810a9207105424d43458e020d143814901819228ba12ac41d0935011e1e4804704a9228e26f89ce8f631b6409f86f4824b00ec00b410b824a29ea066c05d019a042a150c31505411d1e014807314be06c23a0c4df07091cb647f828c8de3011404b46ef86a2228a36ac3e907f91b26364856a859f032416781c88bbb0eec49b85dd02211b2625f86a189fa09dc4f642cf81ca13f41198949059e247a347c52b04c51a1608e81368c430394119811089d713ac32f86208cff121c146466f85ca0f8a332c2a7026d0a2e145894a8cc308c42f7465f8aba1aea325c469099118fe491811285ff0fbc17f458f87be04da001c0030b1d0ae615c844c8c57046c1f1462189d61ae230fc3e1026d18661eb833e831f11240c7446d882610640b6816b08da068a30bc33f097e0cea300c06f0c010bf61fa81150a360bf2300c03b012d0cae018832a897312e44ef45ff823207c22fec06f012d17c61a5805b0351062e06985f0831306240c58049089117ee06981388bf304b41f1430588222842180c30107960c122fac26f050917ce23e81b28bdb0acc02d82e08b07024419345338076018a274c40f083613a2283c01f075113ae2b0837489cf07fc1c444d5823606b2268c58500e60f8c1f6c52703650ec615982e2875301cc045438992562a0a15bc2b7067d0d2e1a581a886f309a44b343758abe00da1a5c9dd00c90bfe28d82fe860725cc46c42ff84d22832165c073071109d62458085060500de1d4803704e3055c08b896e806f0ea413887270c9600dc3878275143a1b8213ac70f00a609d439080d307ce1c3c34a8231075a0d2c1fd85c50b0216b42e182fb00a609d439083b1055a29fc3964275875a0f9c1a583fb0b8a16042d684e705220b2c1648503071a0fe201bc3a904e21c9c1d6864b04ea1b841138037017214ca01bc0d9044e13b415e83ad07ce0fc430f8621022e0ff42e085c30b8a0d3c29985af0b7e0fe4285890b0846134c495872106d213541b9838f087e00dc09b808305fd09d61d482710e4e0f9c1d683fd0b8616dc08b83750172034c390899b130a1cb426982750df603b439382fb069e09ec0aa84fd0a3a15342a08a1314e613443c987b1049a1e9a1bac3a904e21c9c1d683750e4224ac4cc84d306f21cb21bac3a901da09c439383ad07ce192c08b82fb07da1cb409b808307fa172c1a7857704f60554046806f015a1a54118837509a6082c1c4c02901150dd60278727075a0ff42e285bf0b8616dc2fc8375051e03d4284838909d6113c16f851d142615321f6c3a904e2135c2fe872686f30f9c2fd427186f2197c13886ef09da089c4ed83ed0aaa1d1a1bcc37913b6141c05c83ad01a61964113853381b22402283c27101a61bb21bcc37909ae276c05c85070aaa198411380d90be9141e13885550de1102e08b850712090de61bc840a8a0f054c0378962881709c40ac8117026602e406986590dda089c2c14379875a0f9c4ed80b906f216dc2e18a2087ab0b844f082de87530ea435d43b393320a9c16f43a9950a0ecc1ea8685075a18042ff815d07de0bec064823d145e042c00f83a90d06135c273867f14ee19921eac15d047a0f54139828487d700fc03343d5819228bc0ae82fb07aa1a8428381328753032420542fd8be616dc1f783a909ae0dd417e83ea89cf0d2c148891b07f50f561d689e5019228bc0ae823d0216007c1f783fd0b82027c1ea813f0d5d0f5606482fb0c2e186436a83d50dda))) (q (q (ReplayFast.packedGroup 6 0x22120b9c17303810eee1dd82f888c30eac4d54459805a05e2223c0a10f7d0506002814081f7036411380fb1306288a11ec98b0ae1085e11e8216877f0efc132427787c60c2c4e6426787be0c6a0a7c6a104ee14a409185e3138a079413340e181c2053a21fc16d02d6068a21bc4f50749035e00d80d686f309cc110421781920de20c7c3a5042e063a14ac01d05290aa62c485e082070a5c00e83730551018e01e810300c501562d4857500a9102e01582a3125624f21c6c38d07ff0ffc0e881bb10ed0ffe40481b9100d0e361c683ff03720a6a154c2a9017d100615e806487ff0e3443181cb10ed0e361c68301005210d4045877107fe127c24e852111fd0ffe1c68029011601bc4208301014a131443e438d8052022c18081b9086a1dcc47f84790a761282180c301110206e4448430183a606f443b40bd86e6007405780bc82bf057c1c642e981ce0e92042c08509160c0213ac2e904e9035e21280d687ef048c294827904c5053e0ab814e87eb05fc51a8450879b233416287e08483036c27541c58b0a11f44ad81b2821f004c04d410d8ac215740af85590192043453c80c902be0f0434a824114ee043c066846d0c460f32086c0c90ac215741e0815f021a279c34a410d8782057c1c6855d0ac204342ac8695048229dc08780cd08da037c3118016821b043453b8694821b01bc043811b002a004c008800701920d841fa89150a8a0a3449b81c502190fd606483a10b46071608781c487e703244f7428d8a8a23fc14683e287ab103448143d389d2268a1e6c15f01c60cb44ca43cb8d56199c13686a4865b037c49b428d89020cb414643bf823a096431f43a7941622940de88988213052404e4101821204041d241a1834217da15dc0cf05750e361e0840487170e741c889088703125420f4251884e0dcc14a858d09b5093e0e388890496094443b41c78496093c43c41c58016001c03341c1838207140ee81c7101d0bae01d82ea817702bc05d437787aa0d9a19fc43713ad0ca61e183bf06cd0bce179833e864f0034008809a857704bc20542b7884a059414985a50b150a6e4328299836e21da137c07903650506003809a827b050409e426b824614a44bd89c504c508e6223889d01d605520fdc77507c5062e01c817e8283073c0e581cd106104f609e81d304dd04f640a81d1114904ee24281ae822b13f42a640fd82b6241206bc2c5052503561bb8726813f0e041034091828204ec048834902ba155c38f4091812204ec0ae86b4812303f40a0813b02ba153c04889f307fe1bbc1f482990e4902460a0826b01ae09b408a809109e204ec1e3815d0b82170c04f85b3056e16dc09e84a50aae03541c5838d0a9a29c419383d907ba0f841e5891307061adc0c582b10dc208e42d5821d065225f428b829b03f610c408882d10635062e135826d02ba0fdc1b2818b0dc213c41e382390442044401f84490575035e06b813b02ba05042ab86fa8653118422c897c856f16cc04f8328827705041fb813b0ab6058a0a0c2b702ba036c35e40fd81fa17040a0438787ee04ec07881630ab603c415b42fd87be26fa02cc3c500b1079e1bc81e685cf0fa42ec42b782760fdc0b180db0abe1b3a0a0c09106920adc20083cd07960e1c0a085870b050b3e064868481af035c0ae86bb0aae036c06b815d0d790ade1a483ff01fa170214fc4c709820c8a137c1d5102107d605387fc8343171c36a414385da0ada06bc13b07ee058c2ad80db0c6a04ec1fb816304de0a744b8811d0ab6155406d80d70abe0a7c09b894903ee07d41d780b9028617142c080f9009e047429482630c7e0e6c4f685cd03421a8a14fc26f027d050e36a83a681fb16cc04f8091028605041c6892e81cb090414f40db81fa039406d83f70aa2246a119c4c5121d039607e80e507ee04ec523413f8a520474131863f0a560e6c4f640e581b603f41fb813b02c61afc1d683d30b82027c2e182330d6604fc07286b705fa1aaa09fc6ab027e1a92119c529075a0f4c2e185af0d660d3c1198a870d6d08ce08e836b039225241f1828f01060b9a072c23301ca0b3c2ee43d38daa0ff41f3871a81030bc4040430f8a520c3c4f643a7920e1d121c0c9fd04050a660e482990e210dde1a8870e86d323dc0de88c8861f047434740db81fa0da418780fd01b6146c134896709a6135c2ef86b681b7036c18780fd06ed0de60b88a8086ef08cc07289650d550da635f85510d75036e06d80fd0d750c3e07e83f70276058a15fc3e90daa245c29b42a98af6169a06ec37106de07c206dc55101fa036c27686a481b7036c07e86be81b704ec1fb80fd02c6036c1d686d50b8a16b42df85c10b66027c06482fb07ea1a9406e8369027e1be40e485df12c20a3c26987b10a120d4411283f30dee2604154895707a50a7e030891e81b703f409d83f702c60ddc17d83f501b603741b486b7023a0324342836b03920c3c4e540db81921a14044808701860eb436a85c50b7e170c2db85c107d21854309801701c60a7c36f899b074e135c00e85090a0a0afc06d80bb0ae6167c11442bf85f60fd415f429f8c26185408e85ad0b7e0eb41dd81c90bbe258414f828f09a61b6436e850906a20aac11282c9009e04421bbc0fd07ee04ec078816286eb0bb44ff429f86d60bb41ab82b5053d0da61d686d50b8a16fc2e185b70b82) (ReplayFast.packedGroup 6 0x10e02180988bbb02ac44645d98292058a2ebc7af0f460dcc3b64063807e007c03145cd887a110c457452d933e14b4378812312810a8e15e82a28b8f02ac05188508953110c2548a44897b04ac1f1446f81ea02ea1bfc52903610a4e2e785d10b1216940bf800180020a4a16bc37f14810b4601d8066831f0b6425e846e8137011404d406380c6019c16882d7031d16ee00f8a528a6f0d3c29b418d881a06322dbc073022516ce03c811288df11140cf846e8b5710cc4eb45a9857a0d7a2d3ca4b0ccd167e2c289408823104420d849a8b371be437e84d70dfd16660e688648697007c1a5459382fe042e08584a68b0f0e0418d437989fa0de2114c4b70451004e0058012895b12b4255841f89d2107a223c7c90146111a2c1c28b05c503be0778183043d0d8649c849a85e70bcc1b0426f8a4e09ba27cc9690da90d161a28708843b13e410e457f8c120d8a2b9c3dd07be09822b7c3dd06390e0624883808acf0d7432544ff89e2153227dca5d0279136e27d82df0c060d44302446d88da13fc0df84da89ff13fc450453184762982284c393072a113227fc1b908d9136e0db88c085370a6c25ac1cb0372218a1d3c3a7141606e40e9889e88a3067452d4449889220cc0dd88c8889307440dc88268847108c22481bb0add112621188c503a22092211c1d303aa06f440d42b585da0ad20fac0ab014607d21b6c89711260b0444a4263823a098a127c449149107060e0824f06da093443941b1836227e40d7812707c5101e0d7850903610ade13c82b6813701e404d43f583de0e120a6c04302990db61278882855316ec2534039807211041fa40038072000a150c3db09690a560ea87aa84a30844354424187ae0dac195857d05a60c7a116c16f06de0db423e8435083d08a623b84310a7e126a0f0c43d0846140c228417d8422110c0be40bf81421d9a00ac0150b0616aa00ac01503c21dac2d5878d0b0e1de41ed83d906d6074c1348797054e1e4405f81f303fe09943cc83730df102fe3c6801503c2161c3bc82690ed60f6c1ec839d07221e2c114879514ae1d2408880f5017e08b431d42298b560dac3c681e10b0e1de42e381d30f2e0a9c3c8816b084a08a409281950eca1e0422085a30b2216f412082bd08a509062e385870ef205ac2d581250eca06543c085a30b1616941b5878d03a61e5c1538791002a14bc12082c10f260c5c262849e848316ac1b5878d03c2161c3bc81d30f2e0a9c3c8801504d21dac1ed83d90dea0a54116c26503f21e62114c44f0f161dac2c38779073a0e443a481110b4e03d41508642802b1e342db876b0b56161c3bc836b054e1e4411481f303fe1e2400a8798845316ac2c3877914c207841cd839d0f1608a40fc8789045a06543c0821f042214fc372422d8ed608a40f0878b073a0e443a4811101ea14fc32742298f1616ac1b582a70f22161c3bc8a6103c21dac1ce83910f3208b41b984270c8e0aa408841e18ed6161c3bc85ab06d60e741c885cd0f1607840fc8799045208b4120879106e6109c1288a610552044432e85670cb10aa62d585870ef205ac0928a57032a1d943ca87810a06168c15484da84a31dac2c3877903c207e43cc822904821e441b983d906d6150436542418b561e341b582a70b6d08b63c585ab0b0e1de40b5836b01ea1d240928765045a1e442be82d5014a1e4a116c7990f1a16dc2c3877902d616ac07a8749024a1d94052879301e20c5c52b89c10f2a0af4281825084531e642e6878b0b561e342c3877907b60f641b5839b072214c43cb8a61054e1e441b980bf01ea1d243b8819f05021e5428b826904c6140c38340bf8b561e34298879706d60a9c3c88373003a14bc05f857f0ae616a42cf8297045a0bec281849f09821e520f0c76b0b9a1e2c2d585870ef205ac1b7836b0f12175c0f082290a5e027c27f822d0b32166c2c48579017600643a48125032a067c3b287810b461e520f0c5cd0f1616ac3c685870ef205ac07a87490ee204940ca819f0eca1e043ca82110b46162c2ca85b303c108a63b58789015e17343c582410f02084411485990b3616242c9857903c602ec2038001030109062eb87890ed617342d585870ef20f6c1b5839d072206540cb87490222169c3ca8019054215f405d86530f2215fc2b1813302b210942d486510c4e090414945d78b9a161c3bc8207087229642d545cd8476171e3c685ab0b0e1de453085b783a61e5a2d9c24b05021e3a2d5c78d03a21d522d3c36b07320e4417082e3062a0caa2d1c441031501a615e806885430dac1504275858a09d22c6c3db026d0a8615e82c5058e1e4415087928b0f072c3c64583825e1dc2092c01f06da0dc403781248af71db407a874a8aeb0e441f14571888628fc254c10b095115be0dc88308ab31ecc16287b68a6f0d44398433587320cd41f1409780f2025a1f7c00d0022025a12cc56f0bad095e12c8256856f048c4fa4251803a0942135c27904d509d600d82b6817b0fbc13a4015884e02f2009c01500250a56213829485fb0f5c17e452b80fe19fa0f3c23103cd001600285f08a13049c3034013802627da273c0d309cd0f1e0c8804912750f061e083c70ad5141601582a70632285c4f84275868609d227ac67d0cf2135c33d44eb92ea080417c44e98c22157c306446d9182072c44d41c7878a29aa0e0c889038e)) (q (ReplayFast.packedGroup 6 0x1d6a32ec39907220b7452b82da8cb7197432141c58c3e1a1409b83db0389195e0dd86a68c53195c31480db0cb51bc60dd81d1117d1abe125863c8d3b06e440f468d904606e441741a983521bc232ec1cb0ea110ae32e88c0816702d40598206877708fc3d38938876b072c35742f987b62732141c1b910b509fe1cd873684ab157c2aa849e847f24e4114c1b9002906a60e881b9103900162af8a09074e1cc429f849f062e11b418c89a308f20f5411481b7025a0eec00283d3076a258417c842b07260e54141854d04fe1b340d4869c800b0e9c3988a090a7e268c23c81b7025a0eec24f84310e6e095411f85110256022436c80050d190eee504853f093e0c641dd855b07a51cc639a83a7141206dc39882850416151c09647318e6a1cc4504473792720d8424e853b12a11cd611d855f0d191cc6097820a842f085c38b472d8a9a27b409d40558a6e26ec1a1401b858a035c00d805489ab04d450c84d48e5721f444681bf10d11c9e016802902711c1e1ce839906e21c1a392c139026a008436247178a2e1c5a22cc43508b11c5e362813484af27e412b87128d1f11f4347471393f204ec4ad81ac80130044004808a89df04cc09a80270751087610e84ee82db06bc1d3404582da0112032c16f00c918d601486348a5b01e42964067833e019a209c41302d6107425083a68e230054387c1b9037a1eaa386c0290046178a012c2ed00491c2652185ce8e0f013400b47058e0a1dfc0e9877a8e0b072c0e787aa8e0300ec35046dd8e02029405487f88ce3033c06280168ca7194c0e781d30fa9194e3ec81cb0fd9166633881d10b31179e06280cf0d41120e0e9883a888b01e42f3899e808b01bc022801686ab1b7413241f586aa07d43fb4111872204421aac1f50ca501962228482804b0d54012806486ab00ec1aa470390e6084443a422389fa088a380c80b0142211237fc7010dfe0352380c34f0d991bfe3668655131e1c5a080c10102c51bf649c8433094102de05b801684c7148c13146fb8df6074c0dc88ca8df7238c0de88bc8df310d44a346f78baa246237ac44d083d1bc641481bb1179147e21a816b025624e40eb83610a3e2542344c1170d1204d201bc717006e1caa122c17102d6032412282028ddf06e43e646238aaa1c9a28bc0890c4513be2778516836f00540dc81b70ef5086e0e9883c825b009c096821a817715e405d46ed83a6203231ec1d103722062312c6250c791bae0e881b90f811ba6470850311e11a560dc81d311b11a0634081d103a620dc41f8373100518be22486950c5e06ec42c8373117d1a560e886948dcf00dc3a146818c5e075443088e906e623da274c6811122073c43244838906107a110c0e90441016627480588dc313a450f462389d2188a301c4e90c050ba627482e882ab13a40aa458789d2161a1c0c4e9070113be27484ee81cf13a4073432d89d20cb2172c4e905c90aee27482ba81d313a4074447f89d211fa36ec4e91289079e27481e688c713a423146d989d2278a259c4e90965147e274851e8dab13a44c846cb89d225f2363c4e912591b16274891c802f13a400b46c183ee0972181c1b90605095620982548d5f06e43e943a589d20e94174814712311a26043808909d2039c482448b89161a22356c77d07c50d0e356834306921cf2356c73f069e1ce2353c82303a2230a352c4fd02da05c413d80ed04451a8e097866f82de19ba350c4e902de28120d0c26903410efe16087f4853b14a408e83bf05390cfe19f81388d3f074c0de88c31192140c45b469b868e1c3a34ac1b90ffe0dcc40f469190ea215c07a87cc8d03072c0e9886c8ce320240e588048cd301e44fc82a507c519060fc869089f713ec1d345378a6e1cd41a6873c80b301644b6459f81b619c22b9c59f03650f962b9868104b90ec602d83b084db09b435640d187ce0f9436140598196034402c46258c82036c312405980b22472136c6a704da19a2348c1f712f11a0618d84cb06390df62be837d040919561a4871e843b05c44c541e983d208720ccc2f10ca9018e0cc806282330dc408c4605884229022fbc1950c0916ae18c85aa89b70d0426d44f986921c4a1e7c3e909f106861f481a1079d11be00c846e8b6316c42fb4025804a27221aac04106a9122e24586808a6b103c29a45b18b620212329c0a501521ef20f7c1ef016d184630886528d1f10d4250467f862e0d9a33dc343069e1c7208cc11907c5194e47687e9058a2392325c64b0ca519760dd882c8ca7194c3fd465988fa18e42ea4653814a20b2328c00b140d0cbe197852a8c9702a405088508c871dec0e6875a8c73148c0d8463580de274a30ac615027118be400882b06e620ca088c39d0221189e4c780988c47021c4b589e28c2b04dc08b816285b3065c16c802307d5138642a81bd1095063e01e84e080cf008c0c782d906ca019c168814287730ee41e1857c8af715ec3cf4613826e004c1ed81128c23184447382c70fcd184616082c30fd5183e3d384bd1119183609584810c11178e30385e282ab039c0aa46098e5a12f2303c0ab014e20b22e3c5c70fd202943e5434b84b6133c0f841a9869606a2302c023149d180e074821e8b27110c2c940438132010c49f45f1873612f22f7c2a10eb5053603c814c8bc71f0c05487f68bc317843e180a10f95178605180a70ff5) (ReplayFast.packedGroup 6 0x6fc19a81fb052a04ac28f80030e660eea14ac029080a0e444e641fb83f611e423b847b037e0cd4249847d091e1ccc166812b036e0a520fdc47d08d906fe23d8477037e27a423e847903f604ac14a8003036d07ee23d8477037e27a4249847d091e11e420e8a67068607ec39580290d8908fe0dc8690837f124c23d848f08f214dc3078479092606fc11f802905f108fe23e823e837f196c249848f08f211ec207847d0a6e195c39b86ad037e005232dc493091e11e423d847d0a6e1e9c25e872a866b0cf419c8335072604ac202465782561caa32ac16305350a4e220829308a5190e013808a8c530f6c08e87128a2f145c1d345698ad2119c3454067803e01bc0334609872a27aa1d4c31500560ea22fac4310bdf11f424d45ed91be06e445c43bf877e1fcc47c82c511f90efe1df87f1058e23ea1dfc2c3077d104e0b784128baf066c52a421780ae085a2e8c1d10f8d167e3a681d30e9516363dc81d30f5114c63da81d30f4513f61d3842314b2296c21c8302896b06e43f2441b83722172181c3c70d3e0c0c37443c786d2074c0dc88da85730f1c0c781a68533195c346400184fe00040398935022606063bb81d30ee5000613f830104aa02d418c831700020a64432888d1106222c5308531110e17743e7819f032a223c438842505821104108870908a50006180825505f609fc18b8319016a12d45308531037221f443d800101561f32000c19f032a21fc43784250582110438184530b9e17442c485a50002060213fc4d507fd09ce09a8a19023617ca131c26311220744406426384c60774376426383aa2022065c6c5019619c20c6c629070e1a0a06ec18d14b102d609d858d0a620374095828504e602d20f3c4c1096e0ae41c040b58276037408e80b503e2106c2aa855f128503762c6813b04aa07e40fb8a6101ba079c09d81f70b1a298406e8133050213f206ec13b0b1a07dc21a81330502157c13f80dd08ee11e42a640dd8b1a04ec21a855f03ee04cc14089430e6e037426582628b1b15542c641158abe250c37c84790229163609d858d125200c40fb817102721a1409b86c7050202d427e81f10abe104227ec4fd0cc1163609d81f704aa04e4342861f0b1e04dc14084c5016a1be4208811503e1096e26584e88277001409d844508fa132c2c6413b84b604ea2c6c1e5036115ee03989b88a2f01cc22d42e185c21ca21b7c39906de1bd2277c67b0e2913ae32a86cc826304c4190422384f6088a10fc4fd043d088e076822289a3045411c445b8e0a044a222c705074e16dc09e4437853a13420c4c39509d5012e49c849c8093012c02484370311109e0b5816f074d0cfe0ca8a5083931a6c38f40cb810e04d202cc5df0196072402c833e818f145c38b80c702710fb6378869c8763103c0d942e181b619f216ec02913110a8629183ec852b24e44a8860884eb167c3794251921e0804342424191e209d4474419983320c82116ca010279079632d81d10c85019e01d801680cb015c00b400380060194033819d1251019e001803100ca0dac195816b125207f4116406580ce0944033836b00060f6c0fb866500ce01940f2800304822974388406580ce000c14a837106de07c421d839b0542094c03289ec85430dac00a8711054e1a9a14ac06704a307dc001803106d60cac0b58929045b0f6c1b88391026e004c18a83b1002d01b637282270c9d019e001803106d60cac0b5837107360e44494806d0e220a5403381d30f3e1e6c3ad831500e6005c07783b108d2065c35482110f0501b6001839b12520dac1958399073a0e4415383130d4e0054116845b05c6065410f844d00da094425b86a904221e6c0e8875684a31e7c0e8875880db1d4c0e8878280cf000c494803106d60cac0b5837107360e443d0879d0e220a543b0831500e6005c07783b108d2065c1288784800701b4001806708b2059e14a865d0eb5019e1cd8391000607f4100816707320b6c170806d0d4e0054016806706e205dc2f681950d42109c14a857b04590a560e8829482cf01b43538015000607dc10081fd005a019c1ec836f07320e6c1c88a57085e019416e81790bea255423485410d4e00541ed84ef02ce100c2b5416787b613bc1eb81610afe0a042224109832e296a036c00300ce04bc165838c8007175c0fc82a1021200542c6870f02d604940b38a610372295c0ca876d0f461ea43cd87670f06007414380af00da000c2d1410987b6042409b457b89721132150c2a100ce0e641c882e105ba15ec08485ef0bea19760e987608beb130c0ed457b8bae07fc1ce891f00ce08a42bd871104aa18c22ebc58d0bea175c1b5810900ce1c4412a86b68beb163411481098596019e1ed8067026e019c32e835302d60f6c1ec836f073600a418b85f514ae10bc52d81970e2201cc03281330e0e04242a64111822215ec31945f58cba0c5c014816b06e20e4438880730e62005a033c1fd005a080432e835b06ba05ac1ec83d700ce0c842a0812f010e1c4439c8a5714b6065c23587070ad617d44cf473987220f5c033832102d6021c33887110e6317b43a340678cba05ac1b7839907220c5c22c806705c2118c23e80bf8d4e0052033c20103fa116432e831701920d6c1ae80670bee016c35380150bce109c0e880be884f1d8c3ae87590ea61d7c3a784270a0600e2353c1bb0372)))) (q (q (ReplayFast.packedGroup 6 0x454211853f13461be42b585270a1e144428984ff0276000421183d5017e19bc1b0811f04fa03bc363411f84f6047c09082b9002d04ee05f829c822b0804309410b82d605bc06f40ff81fe04da002c27d0003001409d80010e6a080c102812f001e04f2002c10b000902d61f1853d06c1027e184858508450016000809f02c2001204fc13f0ac2027c5378004813f157c2ad80b5084607e40fb80051292184c19586810dce1b0a04bc363032101560e881d5003500162aa8097000a015404f81b50452000409584350abe1cda04fc055016a042c04b815d047600040ac800504aa156c2af81150df2250c501841103ba11e423d863d035204a42a6824b040e027c1cf817d12c20c4c19c826d068a063410785ec812f057411d800102b2001402a8255021602d42af86f9128611e423d80970a9a07741cf8129040e05f41898339013a192a0eec943140611e423d80bf07c5057602a8005086a095453084591252163c39a80b5098a05f411e4005800a015412a85f30026003c39a80b50409015602a8a5d00aa0004097815d0317078400d81bd10b1057602a83a700521cd4000815902ba157c2aa818b03ba006c0fd8211150a146c31983af079e134c109848b010e0e9c213855b0d0e13f411383030d52065c0748378842705741c38632842306f445b41fb8c660e1c33941dd82161cd40af855f0aaa062c14281dd01ea05740fd855b0c4907ee134863683bb0a140ae81e30c660a140ae855b074e17dc52b815f03f6089c18181f90432063413481dc83f71c2c13486d283c7074c25a41e183a6106a0eec2750da6036c113862c80ab1cd4211813d00aa249a0c6c6d701b619b202ac00102b224040c5855f084606b4005899f144a161402a818d0afd06461a1819c831b0d0409e817702ea108c2c2842706421b1c14780b90402034c4af8289031a0b4c16a8955046e069c279819080ab067418f8054833b06740ee81d5105907760ee8482833b006c0e8883a8317157c366415f8372057a0c4c1d5105d05f64a184790df2042c2ad854d03120f4a0afc1d31175050e1e688d282170a0400040f785e218aa06fc3a70a7628240db8311097a0a6a013c0271411035e5048317074d020608d8080818702542598142818307ec1f140a5837a1f72050c52904dd025e2f8854c80cb09e40aa40638186019200dc063003623d404b84bf0d75025e47780a9014a02ac41888550fda224404b815b0c01025e4778891015220c4052885501561fb4031801b11ea1eac04b82eb02561204097842700ce00ec00f806f066e12bc25e85fd023e0be426783a7083e10ec18d808a812f13ac19b85450979018e00d88f500c62714211889102b2025c47780ab0c021fb204bc01b11ea0ccc03780df02b228cc25f87350fda18cc14a88e080c7037c00d88f50f56215405180a501421fb444888ef1062007c0b0812b025e09dc4308519097e1cd431986cd11c203dc15f81610d9a056433586d101b6158c367401b803623bc22284a501520294055870d106221543f6889100de0b7401d8a570182132437f815f02b6189c2da401b888a006c04b88b1032e23c403187ed01462154053883105ba0bcc17d88e901ae109416282d6812f006c03187ed014e20c40518855088a2244522858b0af2169416e82f3025e0bec474886104820a5c0ce88f711c207e423788dc80371a2c44880df00c61fb422281590e6a238404b80a7106201bc17982dd052a23a417d8633098e0d5c47880990066006a04bc063059a1fb2031c44500c6295c478809710aa037c2fb88b10e6a078c47040df82ba000204bc4a5088a018c01d80c1084600040ac80968183008c0b5806705ba03044c78326818314342da815d042d018e222816b02fa108c03180670046037c2da80c114ea0fba06fc4450316067c47880df1162018c0be8423057a0b54085418b81be22c4031803b02fa108c222802305a216ec15e82d511e2042e474842505260bec16e40df888a05ac0be842300c6019c01187ab032a17dc1f583c501bd018e0be8423088a008c3d5810b116206542fb83eb05b2018c07882bd05aa23c447088e9084a29042e9859d04d613f4106822a8217215446284750886042c0c540df81be093a0bec44514ae23c421e868b0336065447088b103c6215410888f703c2173c2c4821302fa238c46e8253133d0846222802314ae23c40cd88e1032a22c40f1885500761a8410081f9023e025a0f1c43d088a168c2c585910b2a16f42d081e111ee080443081f911ba084405781e30812129a17cc2a509790bce18a802b13110b360518854852b03d4430812f112109ae011833f032a10340bc424584f20e741cd826b134101260248a26801f003c1008a0903cf11f40f281af86fe06ba024c1cb03a2204a013c1b70259003e29f800f0402132c24f89a3036e0c4423c85f8801f009c10084310a7e132c0db82450942003c20c81e70a1e144c024812f0195079e29f8201099606dc122800f082e10c44ac40498832105c0f381870091091623c847b0bf1003e10084c50a7e132c23681b7098210c425083190622003c2fc84cd12b1003e2ae85150bf2133420f800f09b6091421f89b283f70e6c1b741bf88fa06fc249838c837f06fc249847d091e04ac49c81b7073211dc31a800305e506fe249847b08ee11f42478479082a) (q (ReplayFast.packedGroup 6 0x5360d981cf0bc216cc211409b8542150201bc1b3039e178405480370846075404d8263138a01e4201813f06c60d9c19484f1054a13fc0a689b0813700dc09e8423003606cc2f080a9098e05940c4809b06b206ea0b2c0a9098e05920eac5e1006e108c0e6c99f04a204f201bc037039a127a0e7c0a70eb500de05481b3039a153c0538809080600da0e6c4c5015106ee0ae8931058a029c41541b38bc202a43a587c303aa07340dd801b0faa1f7423e80790366073c347832f14d9073e18484c514da280a01ac035038506ae00d8653037a0b2c3ee4035866e00d43a584c5003606f41924035866e028c01a84c50036073c0de834103560b741d38705065e14b20d5c35706ba026c0d5815c8683213c42984e110920b14165833f86ba0572154c28d0afd014629484bc806b0dec26284450aba0dec25f816505520c541ae815d06820cfc262803500a21d2c192c5b70fb9014600d847300a2164a0d5c8c3058a22fa01ac16506f60c541ae815d067e12fc1a084c5003606ac01a80a4855305941bd84c5003612fc1658325057a02941af88b3115e11cc2e682a90c090d7e0de8035118d0c960ae893106be0cfc1a0832508e612a4052403588e600d42c9416586f6131400d816502ba0754262801b03120b14053882b001e0df20b2c01b0312108415e837f0882114c2e7858902ca07560ea87c286ff1f6c053881686fb04f4195892909ce069a1bdc3370b8e02a4015806f06f605ac1be89310656254c1db83270b050df6007833686f7069410740a98c0e02a43f442bf800a0afc3014379826a047408d8139141e1c9c22c81790762108a1b0c9d9027d0cb6073832d02c50d161b988e48687223444582c1111d0d063f788eb058a23ca19fc7db11560b14457404d809a108a19cc005059a1bea19bc2df0c22057219ac457083d08ae118826904550cce162815c83cb0e9c382863e81ff28240f2865881c7038c362832d01fe04d218fc05b02b90c36157815c860f00a45308179081e138c4878a69078d0c0e1de815c85f309240b6400180021952170c00105c1072600081c8820f00040834037800200da080c00102010bc6000861485b300042d342d780021762168c00109e90b3600083ca857f00044d642b980020f0206ac00101a90ac600086c8852f000430d42958002182a149c0010c39058e0008162851700043724289800219d2142c0010e310a0600086da84fb000438a427580021ad2137c0010ced09b6000871c84d70004323425580021b7a129c0010e45093e000871a84970004331424780021a4a121c0010d2d09060008698847b0004322423b80021932118c0010c9d08be00086488457000431d422780021afa111c0010d55085e00086b2841f0004345420580021ada0f4c0010d71070e00086ba83630004318419f800219e20cbc0010ccd064e000867c830f0004123418580021b8a0c1c0010e41052e37582c507d903a65188a0880e30004523404d82560c02007c071009a24a42228071009a24a40078319092206145044071884e0c64337404d801e0f841ef83db009a124425584890e260474007404d801e0f841ed804d092a10ec0d883a6809b003c0c2818300560c5418c8071009a12ec256854b01d2052c0f6825c8297045c0e140e9846203a40f4404d8002003c0c2818306320e9c038831500561b541f084c90ace15340cf819708ae15f420f84df0e82228c1fa8641002e0e4c1cb814b009906161f083db0361060e36a800f07c215742118a09098212dc018854d030a061c0d3811700020474362818304f9061e504800100620f6c362805b00ae063c30a837b0af9061618981fd0bae064c0f981ff09ee0e04284822f12f215f2007c205044e061c2198491092e12dc260866f044608dc10786cb0a52151c2a18217147206140ca8509089a0ac42be861f001e28b20c2c0010352080c018866f061a0c4c0d3818508960f2c34483a50c3e003c1bd81f70892178c357859a815302a43e1420f877228dc1074223830e0814111822a846f080c2f2422f8a12253a0c3c22f030e0814101830707c612fc21185470a861cb20c3c20509b208bc1018031087605ac1138137063e03dc06280d303ee07f4100867106fa0bbc145805b08d218241c284ad083e061c226422f840a04f2113c2051252089c189813c844f24a41028227045704f40f285e4844f081426c89290447282410bc5290ba9083e2338243043908161078929087605ac102821708ae1b2a10bc20506320c542a284c884270004397420f86321112102c319129a1c14101c36b000615f20fdc4cd099e081a098c13103c30b7c0ae41c3800213242a583cb0df50186030815c833317240ae419192c205720c6c2ed13d205720bec9bd03e6088a0bac0010d7905861fb8529022e091431f40cd92de0fcc06680570d89057600086b082b3000432f413f800215aa036c00100d904ee00f8023027900960008025039104c623681c3058e0ed43084121823a17fa08fc11702a902de36280b6822b0004277834f09f103be0008115040210e40778a5503f2047c21180bf0a7e15ac289829d0002108c2b589430a4e1be427f8001026e045c13e86210c29047e08a80ef1252047c29f8198823f045407789290402280c09b822f02610456504813d0a7e17d2077c001040210e40ff81f902ea) (ReplayFast.packedGroup 6 0x6f44614009801200542ea40098aa200245048001004619bc012800d002200d2012c53b0aa6002450484350002008c05f866f004a005c07b86c50095009600480270062282421a8001004605e402d80250a6d009e0048a09086a00042eb802302f202fc33780270a7614fc262802b0166005c02b8097022e02aa015c9390bd2075a013c53b001202fc07b84c50012282421a80bf0972075c23d893900ee154c2bf4015801219bc0008523004e008c21a80150056002c02380bf06aa269417b81f904661272023c12700fe0f8c00182cf0ca100ae49a80270a4600240154015804e148c004801500571a140fb8110802b00ac24b8001004e10d40118179032a148c00a80090cde24d403e80c0806310ac0e881b9104100ae0138523001200ac342811d03ee08dc088857b126900ae01384350012076c24e80bf08f629b2013c00901fd005600482650001002626580010012042c24b80df003e05345308499010e005402d81d5002d00960ae800106a20094311401582ba0004004810b092e037c18b8319062200545308195029a295c24c802b004e0354012c10d004900ae00080670a3a0462013c5ed004e06e4466884d1152234c212803910fa140c09580b511ad009e05d8342802b0e640018015024a0cec0dc81c90f4d0026000801f0116073c2a880cc8003154401880470002002401380a3085210cc1538403071a000401880470012154401380a3085210cc153840300e6060c0da40278012011c01880a48013011c01885168003011c01885510012009c05284cb014610cc21481310cfe0ddc1e283f70001009e00480310e0a0e9c013848714d9009e01883a70e0a18e4004c0310012148429d816c8013011c018855109f606d400480df0852028a004c0470062154429f81b501be06dc01389cd00120c1401581310cfe0ddc1e28001022e0a344ea81f10411011e01880ff027900c60b5851d009a154403a855301de150421a84930daa153c01883d102ae045c1788237005a07dc06984f7056e175405f80f70bd219c40fa8207008d00c628e804d0aa201d42a980ef0a8200c40e2807104e500c60268553015600c406481368063013403a8553015607642a880ef0bbe14742a084930062086c094810080630f7c0b5831d07fe00c4494857d0252038c0724075809a154403a843503b612744ef80bf08f624e42a78553029604b40fa89e900ee0e340a2816301320f140538a1a825b01d4026855103b602fc21a849d1272154c4ef847b0afe0d8c198854f0296047408b80ab038e0012055c16307fd025e20183fe80eb013421181cd009a15440fa84470806108c03a83df00fa128c2bf4075809a07d42a8844708060d9c04b82af02ce108c49081ae809b0134165838d0032013416582dd0aa203340f180ab0e2200a4045807502d6299c36284030551033621a80a2809b013429d8203062e0c4412b8229025a29840b580cd0aa209dc0ae83b308a218cc11f801884ef006431980530ddd08a6114801884af006411484bc809b080c01480190e22078c4ec8539009a09dc055c1d301562352101c073054200a40b585510996150426984dd040210e40fc83070c5204cc1018437073a000c1c581ab016e030e0b180c306c9080e03982a1099615041008629026607e420182031266095c0d5c3d70355080e2c285730357080c18d414b829606aa103c16b040e0b7a159c523121e07e408842a7899604c214cca3107fd099652b80fe84a30f3416082c70fbd08b646988cf05861f8a10dc433062612720a5c01902ba24c40ed814a818310d423e81db00fe12dc060421182ce04f421182510e2506a60d48018840f10bc231817883f710bc19a8a5a83ab0dc429f80b30e6d073e0db853b11fd06fe0e588668377072c43541b3839621a20d5c43503b6127429a829880ab015410d882e8353074c2e8418b80aa20dc0e9882a831320d43e2883905be0cca0c1ca190c8616e20b2c2e1042505360cd8a60824308b41d34111823a0992081c3bf03c103d6007856e80c701740314037858a0a6201ac6710d8d006600c8037006a0a9c1b584330b560c6401580a301ea104c081811109821412088c4c50031040e15986c50df903d601b8019006a16ac4cc82a6814b132c06f4035806a0cdc00c8429014a006401b80f5003200dc3a580bb0f9d03d605585dd0f4e02ee0958736814b130400c4035803200dc01a83170852130c051c49d037e127a00cc037029a029400c8109024200d417983150752138405181aa814b05340908037040600d40c08451025e131c088401982ca0c040b28037029a00a4090812f025609dc00d80a5031600640a68121084e00dc0de80a3114e138417982dd117e00d417d8451085e03d40fd847f0206231c1b48a4503f2162c05d88b482cb16dc01b414d8a2e00da090c0370b8e01bc00d81bd02421e9c08988c08243006c0de80370b8e01bc055874b02261f7207ac01b014a062c07a8210814f24c44cc832a800b0b3400281a8808714a408e85e8806f02a401b814d098a0c4c0d981cf0bc2029c0778a3107fe010c29d85e9028a058c09489a9020318bc0c140438366073c01b814d0152131405385e11462282421a83ff01de19bc37c813f03ba0f5420886cb09e213fc03b814505ae04a415c8043066204045358121040d029e20180a71011))) (q (q (ReplayFast.packedGroup 6 0x41c1104009800a021c0038317084e0c2c3a38a5d054a100c03184bd048a058a003c0c101ad00160028403000a001c08e8137020a05840b14007800e00242118a2b01ad002649385d50279001e04f8223000a19bc00d80750016001c00984010012011c0b183210022052437b40758cde006c00281ad141e108c03a84c5018501d608b840302c500163378135143204e439284d506f2045c08d8a0f004200fc002819b03ee0afc10c406f8996128c06f402d803206e4016406b801e0a7a015c02b03850136219842d01bd012e2fd80d51385010e02681c2807b09e4111402f856e088a016c1e104a208b2001c01104460adc016816f000603ac07680b1073a0d2c4928670802300b400180eb0bce00b41248a250492004400183a1073a045c01689150ae500b601680cf0022000c17a866f01cd00b609782bb02e2032a008c00301d6045c008812f0576043c0a94011805a282421184350022000c1ce8117015500b60018011022e0e7429583e3090a0e740d74011800603ac07680b1073a00440b88689028e19c407b834b01010046016800f00060e5c1d18011022e054c016839d07421a8c01782e901ee0204242804300060e5c1d18011022e054c097815b005a0e741d086a3005e0ba407b8081090a04f401e843b00ea012c10081fd043a0d82021c43300f900b60088003073a00b407b8081090a101a016c1170022054c351812f00060e74073802d141204f42b9804307c900f600183a307420e741cb81170646136401780f704c20ba42b9816b02e5004600181470d1205bc065400380d6241403c802102a214cc001819b007604bc0374003800601fc03d400380d601e401d81510042100429980fd007a0044001407f80d601e401d815100422414299812f032a01ba03dc06b00f200ec050816b012602a4050807900d6241401d812f00f613142f3842280f701e4035890500420544299816b007604bc08b83270e02005c0bb842300f602fc49c83e301ea01fa054c0a100f201ac482812f022e031401087010186108a050c07900d600840a881a30a6501e648280cf01c604bc08b80a100f2282421181fd096e130426881a7145101e6050806b120a04bc08b8079126a04f4531857304be0392050c0cf00d6031448286a30dc2038c069812f01fa028421180b3098a130411180a901ea248c0f08103049a04540a140e3920a04bc035811701c60f640508a09018619a421140e587361532071c905025e03f4035811701c6030c07440e3884604f403c820114c6150412f84ff027d02ce3608a08815f0fdc111406d800209a40b28157137a01b2055c93900fd025e00f8a65080101b60368212811f10d404b405f872e0e8402f408b869a0d4413e406f8bce2822014c0290536096c2cc402980de023c107816b011602bc1ff802906320664055800103c2004401e813e81570c7c05540af899628c436e408b811e083c131830100e6128c06f8077807a070a037c08f041e01dc037826305960c02037c20f011e01dc05780010d1e10d41ff807f005211dc23d808b00de038c19e811480ef0a6c2cc84e900e611f403b807f007a10cc4c982a6811f083c04780af01660a6c274847d00ee01fc22f80e48167023c057820f0166098c077802902ee0a8a059c08f015e0004347843507fe00a415180b3037203fa059c87b05820b0c43f8a570f9902be000888d015e074c0dc88950d1e21f2047c08f111a074c0dc81d1112a21f4265880a811f023c05980ef0203003c0e140ef81de074c07fc34314ae0062077c36d1126295c16187d08167070c05982990db902ce18c84c1068606e405984cb10f502ce16084cb10fd023e14d859909d211f418c808f0165039621980b381660d0c16081be81c70c0c202408f8982023a06fc4c90385032e0e0825d044503262d7834f055a0dcc042405d861a01344bf4025804a28b202bc2ed0191006e02e80570036031a01ac1c3006a032a06ac11702c503362ab81c281970134186805e8127024c33840c9861a0cea055c0ab0db1030e00081dc818324d422d40bb8c5218fa05ac16b03f502ce0dd888e815f06cc446406582460192055c0cf0195029e141885e814b0004115409f8616027a051c1e30031026e37580188103021c0404097800217ba047c00112ed01fe00084a080fb000424d40778002127a03ac2bd06c901c6171815c80bf0b6c0ae405b86a60572026c35902b9012e169815c808f0b540ae403d88d2057201ac46502b900ce02f815c805711540ae402788ba0572012c3b702b900761e1815c80370414363401587321862008c46b02b900261ad815c800704fc000c0090422153c00880730012116c00880090002141c039809b09a604ec2138201087207e418384dd002a16dc1ce83db0356000c05b813300ae100c06140158002002428380730136134c09d8307032a07e421c820114ae0a8417d84270a5e15940078015006600ec2db839b0a6206ac2c68425097e0dbc238801b088210f43c3401b80360a1c0e9879d0ede1e143b487bb02fe05a4057801d0ae2162c047856c8037006c3c187ad091a096451e401180120e9c1598711000204ec213851d0aa6150447f84d3040207fc0fc84e5060e004400ac0b7065a1b62008c3a7032a1c4409d8427007a00ec02d8057043e0f2419c818f0a92047a006c6950036) (ReplayFast.packedGroup 5 0x36c14a80588013001400b85c305120d3c0008193055a134c2ef800905a1005e00285db05110026002800103260a241a78383033e27cc2e185af010a02f41478291001209ba006c00507d20f9c127400b800a025a004c01d0069001e002800100620124347819c800b0564002800702d605bc213829308da00441a88349031a0a5a003c00d020205640048005000e078419b802d03960744134800b00ea005c1a8834704d9005e002800903c206243eb85590b6d001e0ac81e902020024002801f00be01544e3800d041e09d4019831f00c20d2400b81b106e20ebc0148113006204bc0c880b7014e08140038269068a068200fc0050202271c0118351003e0c8c49a8030803f015413a802306a200140048101138e0154010803b00de11b40cd85ed032a013c00682e70b8a16b423083ab05560b2421280830b9615dc2e0801f07e200a4056812f0122029c0cb80e1036203cc01c826900c900e63d288ad071e140401c403b800a01a4070824b012200a2011c15903d1007e011801f0091008601d8099022e011c2008021133901560ac81e902020014176831d0106015c02a800d06a20b9c2e5857700ce00440394067809e274202bc00502020bb418e8089013e01fc004805f00ae00ec03386c5018a07ba023c15701c200ec063400d8002089a004c00d001200140808323142a099c22881e4801300240028159001a01ac080808704ce0c6c177804705f2295c0848a5b0032028c03b815f00a601b44b7809280130014080800d00f60c6c1778121000a040418d82ef07ae026c004808080d701ac0e1409f856a070a02ec05d0385009e01381c2813702d40e1409384920292047c30f044501960328222810f15a40e14081853a088a03fc587038501f61248a3a80f70a7c0e140798492267a03ac1c305ca088a039c3750385018e158822280b7185c0e14055921a070a028c14f0445011e1248584807f14a41114037898a070a00dc4bf0385004e25d81c2802312dc0e1400f8962070a006c4c10385002e08e8222801307b4111400783d6088a002c00501ae001c18b81e6800f035c09e8073000d001600481c30016001419f800f001a01cc15280bb0a62167c16284c70b1900360d4818b058a131c02a400b898a023a004c00500320024189831701360fb40e184c3006e0cfa004c0050032028c21183150372074c0e188d1067e0b14263800c800b001418b800903020014004808702260c5c1804009800a0c5c0438007002204bc00980090e220c2c044800b06160142009c08905d600ec300805b14ea1002008c195007e0372005c4030e2204ac21384bd0a8e150c37d8155059a)) (q (ReplayFast.packedGroup 4 0xc9c4ea80790c3e0e9c022817c803b001400e80cd00120ebc000800d07fa170c0c2828b05020ab4000828b09ae009412a401f801203c40ac801e803b033400480f102b2007400fc1630052010c04e82d9108600dc0e98846803b0024000800d003a02e407d8174803b001400080270712008400483af001a0ff42e285bf003e045c106802b007e00f4057802f047200740f981a6805700141c48005000200241d7800d07fa17142c080d90b8600ac02789b701f2084c14280c904a500ae00c8269044d009e00483af000200341fe85c50b7e007c06c820d0b82165c078820b041208940c381df07f2013c0d2817b042a13b40ba402180120ebc00683fd0b8a16fc12082430bd6091a00fc009089e01dc2858242803b00141c4832b00021a3c00483af001a0ff42e28581009e141c4db868104a5005e013802b083d0026066800502b20074016804b001200041188021047a0d3c01884d3046a28b41478017003d00c6002801d0476008411e83e7069e0eb41fd85c300020ab4118402d800a008400e823d07ce0d3c11d83ad07f6170c0008231150e09aa010c159003a08ba00fc03d072a023a00ec271001306c40ac800903d1005e2d882fe8013002406681748013001410b800500120eb400b80d107fa170c1a7820500022a1c1134017800a) (ReplayFast.packedGroup 3 0x282170046176c1a785c30006134c00082ad044d000e0ac81e90002000c002815901160024078800d001609fc0038163006e16a409d84230802025402089f900b5003600483af001a0ff42e58577000a0564045800900a600640e581d10fae02b42d4808d003600dc00a81a90b6e028a001c00500060d3c10b4003803e045c0668001003a26d44cb80210006003c2a280130022005c211807d00a1005e00282fd05d618342ba839900e1000e0028001019a007c00e8021136a09ec00186a513aa0f7429285270c3e017400b82eb03c20134205402184f6000c4da8159008600dc00d80630282)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15777 : (runProg 6 (evenMask 217) (s15777,get4 s15777 0) p15777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h8 h16 h22 h24 h64 h78 h87 h90 h94 h110 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u24 (R u22 (R u8 Z1204 8) 22) 24)
  have u20 := (R u24 (R u22 (R u8 Z1213 8) 22) 24)
  have u32 := (R u24 (R u22 (R u8 Z1215 8) 22) 24)
  have u56 := (R u24 (R u22 (R u8 Z1217 8) 22) 24)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s15777 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6908 u94 94),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u90 Z1353 90),(R (R Z2460 u16 16) u64 64),(R Z4240 u56 56)⟩,⟨⟨Z244,(R Z7328 u16 16),Z244,Z244⟩,(R u128 Z1661 128),(R u113 Z2719 113),(R Z5288 u56 56)⟩,⟨Z597,Z1966,Z3061,(R Z5721 u56 56)⟩,⟨(R Z960 u20 20),(R Z2203 u110 110),Z3434,Z6350⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6965,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1411,(R u49 Z2523 49),(R (R Z4575 u32 32) u56 56)⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z7455 u94 94),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,Z1779,(R Z2785 u86 86),(R (R Z5408 u20 20) u56 56)⟩,⟨(R u109 Z659 109),(R Z1994 u110 110),(R u109 Z3139 109),(R (R Z5775 u32 32) u56 56)⟩,⟨(R Z1036 u88 88),(R u107 Z2239 107),Z3613,Z6554⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7055 u16 16),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u90 Z1453 90),(R u49 Z2579 49),Z5009⟩,⟨⟨(R u78 Z486 78),(R Z7599 u94 94),(R u78 Z486 78),(R u78 Z486 78)⟩,Z1849,(R u128 Z2877 128),(R (R (R Z5555 u23 23) u56 56) u87 87)⟩,⟨(R Z748 u16 16),Z2049,(R (R Z3209 u94 94) u110 110),(R Z5853 u56 56)⟩,⟨(R u22 Z1101 22),(R u107 Z2275 107),Z3758,Z6718⟩⟩,⟨⟨⟨Z187,(R Z7261 u94 94),Z187,Z187⟩,(R Z1515 u94 94),Z2668,(R Z5052 u56 56)⟩,⟨⟨(R u107 Z545 107),(R Z7737 u94 94),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1887,(R u90 Z2988 90),(R (R Z5668 u32 32) u56 56)⟩,⟨(R u78 Z819 78),(R Z2098 u72 72),(R u128 (R u127 Z3300 127) 128),Z6086⟩,⟨(R Z1275 u26 26),(R u109 Z2327 109),Z3842,Z6812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6923 u16 16) u94 94),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u90 Z1358 90) u94 94),(R u49 Z2499 49),(R (R Z4300 u20 20) u56 56)⟩,⟨⟨(R u78 Z291 78),(R (R Z7362 u16 16) u94 94),(R u78 Z291 78),(R u78 Z291 78)⟩,(R u113 (R u65 Z1714 65) 113),Z2731,(R Z5308 u56 56)⟩,⟨Z610,Z1972,(R Z3075 u64 64),(R Z5743 u56 56)⟩,⟨(R Z983 u87 87),(R u43 Z2213 43),Z3498,Z6406⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7001 u94 94),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1434 u20 20) u26 26) u32 32),(R u113 Z2549 113),Z4931⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z7495,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,Z1784,(R (R Z2810 u23 23) u56 56),(R (R (R Z5528 u23 23) u56 56) u87 87)⟩,⟨(R u78 Z698 78),Z2020,(R u127 (R u109 Z3147 109) 127),(R Z5781 u32 32)⟩,⟨(R Z1041 u88 88),(R u43 Z2245 43),Z3641,(R Z6582 u94 94)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7073 u94 94),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1466,(R u113 Z2616 113),(R Z5016 u32 32)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z7603 u94 94),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,Z1859,(R Z2889 u88 88),(R (R (R Z5573 u23 23) u56 56) u87 87)⟩,⟨Z758,(R u8 Z2058 8),(R u128 (R u127 Z3244 127) 128),Z5978⟩,⟨(R u22 Z1105 22),Z2294,Z3763,(R Z6732 u16 16)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z7301 u16 16),(R Z192 u72 72),(R Z192 u72 72)⟩,(R u22 Z1528 22),Z2673,(R (R Z5230 u23 23) u87 87)⟩,⟨⟨(R u107 Z554 107),(R Z7778 u94 94),(R u107 Z554 107),(R u107 Z554 107)⟩,(R u45 Z1892 45),Z2993,(R Z5683 u56 56)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u45 (R u43 Z2103 43) 45),(R u128 Z3308 128),Z6154⟩,⟨(R u90 Z1284 90),(R u45 Z2332 45),Z3860,(R Z6850 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6937 u94 94),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1362,(R u113 Z2508 113),(R (R (R Z4408 u23 23) u56 56) u87 87)⟩,⟨⟨(R u8 Z309 8),(R (R Z7366 u16 16) u94 94),(R u8 Z309 8),(R u8 Z309 8)⟩,Z1742,Z2763,(R (R Z5369 u20 20) u56 56)⟩,⟨Z615,Z1979,(R u128 Z3089 128),(R Z5759 u32 32)⟩,⟨(R Z988 u87 87),(R u107 Z2226 107),Z3506,Z6422⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7005 u94 94),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u90 Z1441 90),(R u113 Z2553 113),(R (R (R Z4969 u23 23) u32 32) u87 87)⟩,⟨⟨(R u65 Z434 65),(R Z7535 u94 94),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u107 Z1818 107),(R u127 Z2821 127),(R (R (R Z5542 u23 23) u32 32) u87 87)⟩,⟨(R (R u78 Z719 78) u110 110),Z2029,Z3176,(R Z5792 u56 56)⟩,⟨(R (R Z1091 u86 86) u87 87),(R u43 Z2251 43),Z3677,Z6606⟩⟩,⟨⟨⟨(R u8 Z148 8),(R Z7139 u94 94),(R u8 Z148 8),(R u8 Z148 8)⟩,Z1477,(R (R Z2650 u20 20) u56 56),Z5026⟩,⟨⟨(R u78 Z503 78),Z7614,(R u78 Z503 78),(R u78 Z503 78)⟩,Z1870,Z2942,(R (R (R Z5582 u23 23) u56 56) u87 87)⟩,⟨(R Z773 u111 111),(R u8 Z2067 8),(R u128 (R u127 Z3292 127) 128),Z6042⟩,⟨(R u24 (R u22 Z1109 22) 24),(R u45 Z2309 45),Z3794,(R Z6775 u16 16)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7311 u16 16) u94 94),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1604,Z2681,Z5256⟩,⟨⟨Z565,(R Z7787 u94 94),Z565,Z565⟩,(R u109 Z1925 109),(R u127 (R u107 Z3031 107) 127),(R Z5703 u56 56)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u109 (R u107 Z2141 107) 109),Z3325,(R Z6242 u16 16)⟩,⟨Z1306,(R u45 (R u43 Z2383 43) 45),Z3868,Z6856⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6960,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1407,(R u113 Z2514 113),(R Z4500 u56 56)⟩,⟨⟨(R Z348 u72 72),(R Z7414 u94 94),(R Z348 u72 72),(R Z348 u72 72)⟩,Z1768,Z2777,(R (R Z5380 u20 20) u32 32)⟩,⟨(R u109 (R u78 Z651 78) 109),Z1988,Z3105,(R Z5765 u32 32)⟩,⟨Z1023,(R u107 Z2232 107),Z3581,Z6442⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7022,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1449,(R u113 Z2557 113),(R Z4998 u56 56)⟩,⟨⟨Z459,Z7591,Z459,Z459⟩,(R u107 Z1830 107),Z2869,(R (R (R Z5546 u23 23) u32 32) u87 87)⟩,⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R Z2043 u111 111),(R u128 Z3185 128),(R Z5819 u56 56)⟩,⟨(R u24 (R u22 Z1097 22) 24),(R u107 Z2271 107),Z3716,Z6674⟩⟩,⟨⟨⟨Z176,(R Z7218 u94 94),Z176,Z176⟩,Z1507,Z2662,(R Z5043 u56 56)⟩,⟨⟨(R u43 Z522 43),Z7623,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1882,(R Z2971 u26 26),(R Z5663 u32 32)⟩,⟨(R u78 Z806 78),Z2081,(R u128 (R u127 Z3296 127) 128),Z6062⟩,⟨(R u22 Z1113 22),(R u109 Z2323 109),Z3818,Z6789⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7324 u16 16),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u127 Z1614 127),(R u113 Z2712 113),(R Z5271 u32 32)⟩,⟨⟨(R Z587 u16 16),Z7797,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1939,(R u107 Z3041 107),(R Z5711 u32 32)⟩,⟨(R Z932 u86 86),Z2178,Z3413,Z6298⟩,⟨(R u90 Z1342 90),(R Z2456 u64 64),Z3881,(R Z6885 u16 16)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6913,(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R u90 Z1354 90) u94 94),(R u128 Z2481 128),(R Z4278 u20 20)⟩,⟨⟨Z247,(R (R Z7344 u16 16) u94 94),Z247,Z247⟩,(R u128 Z1670 128),(R u113 Z2720 113),(R Z5299 u56 56)⟩,⟨Z599,Z1967,Z3067,(R Z5734 u56 56)⟩,⟨Z970,(R Z2204 u110 110),Z3437,(R Z6366 u94 94)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6966,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1412,(R u49 Z2524 49),(R (R Z4576 u32 32) u56 56)⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z7456 u94 94),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,Z1780,(R Z2786 u86 86),(R (R Z5412 u20 20) u56 56)⟩,⟨(R u109 Z660 109),(R Z1995 u110 110),(R u109 Z3141 109),(R Z5776 u32 32)⟩,⟨(R Z1037 u88 88),(R u107 Z2240 107),Z3620,(R Z6574 u94 94)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z7059 u16 16) u94 94),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u90 Z1454 90),(R u49 Z2588 49),(R Z5012 u32 32)⟩,⟨⟨(R u90 Z488 90),(R Z7600 u94 94),(R u90 Z488 90),(R u90 Z488 90)⟩,Z1850,Z2878,(R (R Z5560 u23 23) u87 87)⟩,⟨(R Z749 u16 16),(R u8 Z2053 8),(R u128 (R u127 Z3238 127) 128),(R Z5857 u56 56)⟩,⟨(R u22 Z1102 22),(R u107 Z2276 107),Z3759,(R Z6722 u94 94)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z7294 u16 16),(R Z188 u72 72),(R Z188 u72 72)⟩,(R Z1516 u94 94),Z2670,(R (R Z5198 u20 20) u32 32)⟩,⟨⟨(R u107 Z547 107),(R Z7772 u94 94),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1888,(R u90 Z2990 90),(R Z5669 u32 32)⟩,⟨(R Z828 u72 72),(R Z2099 u72 72),(R u128 Z3303 128),Z6094⟩,⟨(R Z1278 u26 26),(R (R (R u109 Z2328 109) u110 110) u111 111),Z3847,Z6813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6926 u16 16),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R u90 Z1359 90) u94 94),(R u49 Z2505 49),(R (R (R Z4382 u23 23) u32 32) u87 87)⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z7363 u16 16) u94 94),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,(R u113 (R u65 Z1720 65) 113),(R u22 Z2754 22),(R (R (R (R Z5330 u20 20) u23 23) u32 32) u87 87)⟩,⟨Z612,Z1973,(R Z3077 u64 64),(R Z5747 u56 56)⟩,⟨(R Z984 u87 87),(R u43 Z2214 43),Z3500,Z6410⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7002 u94 94),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1437 u20 20) u26 26),(R u113 Z2550 113),(R Z4933 u56 56)⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z7532 u94 94),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,(R u43 Z1789 43),(R u127 Z2815 127),(R (R (R Z5532 u23 23) u32 32) u87 87)⟩,⟨(R u78 Z699 78),Z2021,(R u109 Z3150 109),(R (R Z5783 u32 32) u56 56)⟩,⟨Z1042,(R u43 Z2247 43),Z3649,(R Z6586 u94 94)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7098 u94 94),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1467,(R u113 Z2617 113),(R (R Z5017 u32 32) u56 56)⟩,⟨⟨(R u78 Z498 78),Z7608,(R u78 Z498 78),(R u78 Z498 78)⟩,Z1862,(R u49 Z2902 49),(R (R Z5575 u23 23) u87 87)⟩,⟨Z764,Z2060,(R u128 (R u127 Z3246 127) 128),(R Z5994 u94 94)⟩,⟨(R u24 (R u22 Z1106 22) 24),(R u45 Z2299 45),Z3764,(R Z6739 u94 94)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z7302 u16 16),(R Z193 u72 72),(R Z193 u72 72)⟩,Z1572,Z2674,(R (R (R Z5231 u23 23) u56 56) u87 87)⟩,⟨⟨(R u107 Z556 107),(R Z7779 u94 94),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u45 Z1898 45),Z2999,(R Z5689 u56 56)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u109 (R u107 Z2129 107) 109),(R u128 Z3316 128),Z6182⟩,⟨(R u90 Z1286 90),(R u45 Z2334 45),Z3861,(R Z6851 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6940,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1365,(R u113 Z2510 113),(R Z4474 u32 32)⟩,⟨⟨Z341,(R Z7379 u16 16),Z341,Z341⟩,Z1754,Z2768,(R (R Z5376 u20 20) u32 32)⟩,⟨Z617,Z1981,(R u128 Z3090 128),(R Z5761 u32 32)⟩,⟨Z1017,(R u107 Z2228 107),Z3553,Z6426⟩⟩,⟨⟨⟨Z88,(R Z7007 u94 94),Z88,Z88⟩,(R u90 Z1442 90),(R u113 Z2554 113),(R (R (R Z4975 u23 23) u56 56) u87 87)⟩,⟨⟨(R u65 Z437 65),(R Z7536 u94 94),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u107 Z1819 107),(R u127 Z2827 127),(R (R (R Z5543 u23 23) u32 32) u87 87)⟩,⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z2032,(R Z3179 u64 64),(R Z5798 u56 56)⟩,⟨(R Z1093 u86 86),(R u43 Z2252 43),Z3680,Z6630⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z7140 u94 94),(R u8 Z159 8),(R u8 Z159 8)⟩,Z1503,(R (R Z2651 u20 20) u56 56),Z5027⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z7618,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,Z1875,Z2946,(R (R Z5584 u23 23) u87 87)⟩,⟨(R Z774 u111 111),Z2076,(R u128 (R u127 Z3293 127) 128),Z6046⟩,⟨(R u24 (R u22 Z1110 22) 24),(R u45 Z2310 45),Z3797,Z6780⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7321 u16 16),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u127 Z1605 127),(R u49 Z2682 49),(R Z5264 u56 56)⟩,⟨⟨Z568,(R Z7788 u94 94),Z568,Z568⟩,(R u109 Z1930 109),(R u107 Z3033 107),Z5705⟩,⟨Z883,Z2175,Z3326,(R (R Z6258 u16 16) u94 94)⟩,⟨(R u90 Z1335 90),(R u45 (R u43 Z2393 43) 45),Z3874,Z6857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6962 u94 94),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1408,(R u113 Z2515 113),(R Z4562 u32 32)⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z7417,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,Z1769,(R Z2782 u86 86),(R (R Z5393 u20 20) u56 56)⟩,⟨(R u109 (R u78 Z653 78) 109),(R Z1990 u110 110),(R u45 Z3115 45),(R Z5766 u32 32)⟩,⟨Z1029,(R u107 Z2233 107),Z3582,(R Z6498 u94 94)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7023,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u90 Z1450 90),(R u113 Z2558 113),(R Z5002 u32 32)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z7593,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,Z1833,(R u128 Z2871 128),(R (R (R (R Z5547 u23 23) u32 32) u56 56) u87 87)⟩,⟨Z724,(R Z2044 u111 111),(R u128 Z3186 128),(R Z5824 u56 56)⟩,⟨(R u24 (R u22 Z1098 22) 24),(R u107 Z2272 107),Z3733,Z6690⟩⟩,⟨⟨⟨Z177,Z7221,Z177,Z177⟩,Z1510,Z2664,Z5044⟩,⟨⟨(R u43 Z525 43),Z7628,(R u43 Z525 43),(R u43 Z525 43)⟩,Z1884,(R Z2972 u26 26),(R Z5664 u32 32)⟩,⟨(R u78 Z807 78),Z2086,(R u128 (R u127 Z3297 127) 128),(R Z6066 u94 94)⟩,⟨(R u22 Z1114 22),(R u109 Z2324 109),Z3823,(R Z6797 u94 94)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7325 u16 16),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u127 Z1617 127),(R u113 Z2713 113),(R Z5274 u32 32)⟩,⟨⟨(R Z588 u16 16),Z7798,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1943,(R u127 (R u107 Z3042 107) 127),(R (R Z5713 u32 32) u56 56)⟩,⟨Z936,Z2196,Z3417,(R Z6314 u94 94)⟩,⟨(R u90 Z1343 90),(R Z2457 u16 16),(R Z4106 u56 56),(R Z6892 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6917 u16 16),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u90 Z1355 90) u94 94),(R (R Z2483 u110 110) u111 111),(R Z4294 u20 20)⟩,⟨⟨(R u22 (R u8 Z263 8) 22),(R Z7345 u16 16),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,(R (R Z1672 u88 88) u94 94),(R u113 Z2725 113),(R Z5303 u56 56)⟩,⟨Z602,Z1969,(R Z3073 u64 64),(R Z5739 u56 56)⟩,⟨Z971,(R Z2206 u110 110),Z3460,Z6386⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6967,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1413,(R u49 Z2525 49),Z4926⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R Z7457 u94 94),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,Z1781,Z2787,(R (R (R Z5522 u23 23) u32 32) u87 87)⟩,⟨(R u109 Z663 109),Z1996,(R u127 (R u109 Z3143 109) 127),(R Z5777 u32 32)⟩,⟨(R Z1038 u88 88),(R (R u107 Z2241 107) u111 111),Z3633,(R Z6577 u94 94)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7062 u16 16),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u90 Z1455 90),(R u113 Z2602 113),(R Z5013 u32 32)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z7601 u94 94),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,Z1853,(R u128 Z2880 128),(R (R (R Z5562 u23 23) u56 56) u87 87)⟩,⟨Z752,Z2054,(R u128 (R u127 Z3239 127) 128),(R Z5858 u56 56)⟩,⟨(R u22 Z1103 22),(R u107 Z2277 107),Z3760,Z6725⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z7298 u16 16) u94 94),(R Z189 u72 72),(R Z189 u72 72)⟩,(R Z1517 u94 94),Z2671,(R (R Z5204 u20 20) u56 56)⟩,⟨⟨(R u107 Z548 107),(R Z7776 u94 94),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1889,(R u90 Z2991 90),(R Z5670 u32 32)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z2100 u72 72),(R u128 Z3304 128),Z6118⟩,⟨(R u90 Z1281 90),(R u45 Z2330 45),Z3848,Z6814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6928 u16 16),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1360,(R u113 Z2506 113),(R (R (R Z4384 u23 23) u32 32) u87 87)⟩,⟨⟨Z300,(R (R Z7364 u16 16) u94 94),Z300,Z300⟩,(R u113 (R u65 Z1723 65) 113),(R Z2755 u56 56),(R (R (R (R Z5336 u20 20) u23 23) u56 56) u87 87)⟩,⟨Z613,Z1975,(R Z3078 u64 64),(R Z5748 u56 56)⟩,⟨(R Z985 u87 87),(R u43 Z2223 43),Z3501,(R Z6414 u94 94)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7003 u94 94),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1439 u20 20) u26 26) u32 32),(R u113 Z2551 113),Z4935⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z7533 u94 94),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,Z1807,(R u127 Z2818 127),(R (R Z5537 u23 23) u87 87)⟩,⟨(R u78 Z702 78),Z2025,(R u109 Z3151 109),(R (R Z5784 u32 32) u56 56)⟩,⟨(R (R Z1089 u86 86) u87 87),(R u43 Z2248 43),Z3654,(R Z6590 u94 94)⟩⟩,⟨⟨⟨Z139,Z7101,Z139,Z139⟩,Z1468,Z2626,(R Z5018 u32 32)⟩,⟨⟨(R u90 Z499 90),Z7612,(R u90 Z499 90),(R u90 Z499 90)⟩,Z1863,(R u113 Z2924 113),(R (R (R Z5577 u23 23) u56 56) u87 87)⟩,⟨Z767,(R u8 Z2062 8),(R u127 (R Z3263 u111 111) 127),Z6014⟩,⟨(R u24 (R u22 Z1107 22) 24),(R u45 Z2301 45),Z3773,(R Z6766 u16 16)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z7303 u16 16),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1584,Z2675,Z5247⟩,⟨⟨(R u107 Z557 107),(R Z7782 u94 94),(R u107 Z557 107),(R u107 Z557 107)⟩,(R u109 Z1918 109),(R u43 Z3009 43),(R Z5694 u56 56)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u109 (R u107 Z2139 107) 109),Z3319,(R Z6198 u94 94)⟩,⟨(R u90 Z1287 90),(R u45 Z2335 45),Z3863,(R Z6852 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6942,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1384,(R u113 Z2511 113),(R Z4476 u32 32)⟩,⟨⟨Z344,(R Z7384 u16 16),Z344,Z344⟩,Z1755,Z2772,(R (R (R Z5378 u20 20) u32 32) u56 56)⟩,⟨(R u45 Z634 45),Z1982,(R u128 Z3091 128),(R Z5763 u32 32)⟩,⟨Z1018,(R u107 Z2229 107),Z3555,Z6430⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7016,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1444,(R u113 Z2555 113),(R (R Z4976 u23 23) u87 87)⟩,⟨⟨(R u65 Z449 65),(R Z7579 u94 94),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u107 Z1827 107),(R u127 Z2830 127),(R (R (R Z5544 u23 23) u32 32) u87 87)⟩,⟨(R (R (R u78 Z721 78) u94 94) u110 110),Z2035,(R Z3181 u64 64),(R Z5807 u56 56)⟩,⟨(R Z1094 u87 87),(R u107 Z2269 107),Z3684,Z6638⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z7141 u94 94),(R Z165 u20 20),(R Z165 u20 20)⟩,Z1504,Z2660,(R Z5032 u56 56)⟩,⟨⟨Z512,Z7619,Z512,Z512⟩,Z1876,Z2949,(R Z5659 u56 56)⟩,⟨(R Z776 u111 111),Z2077,(R u128 (R u127 Z3294 127) 128),Z6050⟩,⟨(R u24 (R u22 Z1111 22) 24),(R u45 Z2312 45),Z3800,(R Z6784 u94 94)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7322 u16 16),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1610,(R u49 Z2694 49),(R Z5269 u32 32)⟩,⟨⟨Z579,(R Z7791 u94 94),Z579,Z579⟩,(R u109 Z1931 109),(R u107 Z3035 107),(R Z5708 u32 32)⟩,⟨(R u90 Z923 90),Z2176,Z3359,(R Z6270 u16 16)⟩,⟨(R u90 Z1336 90),(R u45 (R u43 Z2395 43) 45),Z3875,Z6858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z6963,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1409,(R u113 Z2517 113),(R Z4570 u32 32)⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z7418,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,Z1772,(R Z2783 u86 86),(R (R Z5399 u20 20) u56 56)⟩,⟨(R u109 (R u78 Z654 78) 109),(R Z1991 u110 110),(R u127 (R u109 Z3134 109) 127),(R Z5769 u32 32)⟩,⟨Z1030,(R u107 Z2234 107),Z3585,Z6518⟩⟩,⟨⟨⟨(R u65 Z116 65),Z7027,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u90 Z1451 90),(R u49 Z2576 49),Z5007⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z7597 u94 94),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,Z1837,Z2872,(R (R (R Z5548 u23 23) u32 32) u87 87)⟩,⟨(R Z746 u16 16),(R Z2046 u111 111),Z3189,(R Z5828 u56 56)⟩,⟨(R u24 (R u22 Z1099 22) 24),(R u107 Z2273 107),Z3735,Z6713⟩⟩,⟨⟨⟨Z181,Z7223,Z181,Z181⟩,(R Z1513 u94 94),Z2666,Z5045⟩,⟨⟨(R u43 Z531 43),(R Z7701 u94 94),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1885,(R u90 Z2979 90),(R Z5665 u32 32)⟩,⟨(R u78 Z815 78),Z2087,(R u128 (R u127 Z3298 127) 128),Z6074⟩,⟨(R u22 Z1115 22),(R u109 Z2325 109),Z3825,(R Z6809 u94 94)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7326 u16 16),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1619 u87 87),(R u113 Z2714 113),(R Z5275 u32 32)⟩,⟨⟨(R Z590 u16 16),Z7803,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1949,(R u127 (R u107 Z3044 107) 127),(R Z5714 u32 32)⟩,⟨(R (R Z958 u20 20) u23 23),Z2201,Z3418,Z6326⟩,⟨(R u90 Z1347 90),(R (R Z2458 u16 16) u64 64),(R Z4108 u56 56),Z6895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6919 u16 16),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R u90 Z1356 90) u94 94),(R u49 Z2496 49),(R (R Z4298 u20 20) u56 56)⟩,⟨⟨(R u78 Z282 78),(R (R Z7353 u16 16) u94 94),(R u78 Z282 78),(R u78 Z282 78)⟩,(R u49 (R u1 Z1688 1) 49),(R u113 Z2726 113),(R Z5307 u56 56)⟩,⟨Z608,Z1970,(R Z3074 u64 64),Z5740⟩,⟨Z972,(R u43 Z2212 43),Z3464,Z6390⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6969,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1423,(R u49 Z2530 49),Z4928⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z7492 u94 94),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,Z1782,(R (R (R Z2809 u23 23) u56 56) u63 63),(R (R Z5527 u23 23) u87 87)⟩,⟨(R u109 Z664 109),Z2018,(R u127 (R u109 Z3145 109) 127),(R (R Z5779 u32 32) u56 56)⟩,⟨(R Z1040 u88 88),(R u43 Z2243 43),Z3637,(R Z6578 u94 94)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7064 u16 16),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1464,(R u113 Z2614 113),(R Z5015 u32 32)⟩,⟨⟨(R u78 Z496 78),(R Z7602 u94 94),(R u78 Z496 78),(R u78 Z496 78)⟩,Z1856,(R u128 Z2883 128),(R (R (R Z5568 u23 23) u56 56) u87 87)⟩,⟨Z755,(R u8 Z2056 8),(R u128 (R u127 Z3241 127) 128),(R Z5864 u56 56)⟩,⟨(R u22 Z1104 22),(R u107 Z2278 107),Z3762,Z6727⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z7300 u16 16),(R Z190 u72 72),(R Z190 u72 72)⟩,Z1518,Z2672,(R (R (R Z5225 u23 23) u32 32) u87 87)⟩,⟨⟨(R u107 Z551 107),(R Z7777 u94 94),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1890,(R u90 Z2992 90),(R Z5676 u56 56)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z2101 u72 72),(R u128 Z3305 128),(R Z6134 u94 94)⟩,⟨(R u90 Z1283 90),(R u45 Z2331 45),Z3859,(R Z6849 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6933,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1361,(R u113 Z2507 113),(R (R (R Z4406 u23 23) u56 56) u87 87)⟩,⟨⟨(R u8 Z304 8),(R (R Z7365 u16 16) u94 94),(R u8 Z304 8),(R u8 Z304 8)⟩,Z1731,Z2762,(R (R Z5359 u20 20) u56 56)⟩,⟨Z614,Z1976,(R u128 Z3079 128),(R (R Z5757 u32 32) u56 56)⟩,⟨Z986,(R u43 Z2225 43),Z3505,Z6418⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7004 u94 94),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u90 Z1440 90),(R u113 Z2552 113),(R (R Z4948 u20 20) u56 56)⟩,⟨⟨(R u1 Z414 1),(R Z7534 u94 94),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u107 Z1815 107),Z2819,(R (R (R Z5538 u23 23) u56 56) u87 87)⟩,⟨(R u78 Z708 78),Z2026,Z3158,(R Z5786 u32 32)⟩,⟨(R (R Z1090 u86 86) u87 87),(R u43 Z2249 43),Z3672,(R Z6594 u94 94)⟩⟩,⟨⟨⟨Z141,(R Z7138 u94 94),Z141,Z141⟩,Z1471,Z2628,(R Z5019 u32 32)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z7613,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,Z1867,(R u113 Z2937 113),(R (R (R Z5581 u23 23) u56 56) u87 87)⟩,⟨(R Z772 u111 111),(R u8 Z2064 8),(R u128 (R u127 Z3291 127) 128),Z6030⟩,⟨(R u24 (R u22 Z1108 22) 24),(R u45 Z2306 45),Z3793,(R (R Z6770 u16 16) u94 94)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7307 u16 16),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u127 Z1602 127),Z2677,(R Z5254 u56 56)⟩,⟨⟨(R u107 Z558 107),(R Z7783 u94 94),(R u107 Z558 107),(R u107 Z558 107)⟩,(R u109 Z1924 109),(R u107 Z3028 107),(R Z5698 u56 56)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u109 (R u107 Z2140 107) 109),Z3322,Z6218⟩,⟨(R u90 Z1290 90),(R u45 Z2337 45),Z3866,(R Z6853 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6950 u94 94),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1395,(R u113 Z2512 113),(R Z4498 u56 56)⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z7388 u16 16),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,Z1756,Z2774,(R (R Z5379 u20 20) u32 32)⟩,⟨(R u109 (R u78 Z648 78) 109),Z1985,Z3102,(R (R Z5764 u32 32) u56 56)⟩,⟨Z1019,(R u107 Z2230 107),Z3572,Z6434⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7018,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1448,(R u113 Z2556 113),(R (R Z4977 u23 23) u87 87)⟩,⟨⟨Z455,(R Z7588 u94 94),Z455,Z455⟩,(R u107 Z1828 107),(R u128 Z2868 128),(R (R (R Z5545 u23 23) u32 32) u87 87)⟩,⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z2038,(R Z3182 u64 64),(R Z5812 u56 56)⟩,⟨(R u24 (R u22 Z1096 22) 24),(R u107 Z2270 107),Z3708,Z6654⟩⟩,⟨⟨⟨Z175,(R Z7175 u16 16),Z175,Z175⟩,Z1506,Z2661,Z5042⟩,⟨⟨(R u43 Z519 43),Z7621,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1881,Z2958,Z5660⟩,⟨(R u78 Z804 78),Z2078,(R u128 (R u127 Z3295 127) 128),Z6058⟩,⟨(R u22 Z1112 22),(R u109 Z2322 109),Z3813,Z6787⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z7323 u16 16) u94 94),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u127 Z1611 127),(R u113 Z2708 113),(R Z5270 u32 32)⟩,⟨⟨Z581,(R Z7792 u94 94),Z581,Z581⟩,(R u109 Z1936 109),(R u127 (R u107 Z3037 107) 127),(R Z5710 u32 32)⟩,⟨(R u90 Z924 90),Z2177,Z3399,(R Z6278 u16 16)⟩,⟨(R u90 Z1341 90),Z2435,Z3878,Z6870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6964,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1410,(R u113 Z2521 113),(R (R Z4573 u32 32) u56 56)⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z7419,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,Z1774,(R Z2784 u86 86),(R (R Z5404 u20 20) u56 56)⟩,⟨(R u109 Z657 109),(R Z1993 u110 110),(R u109 Z3137 109),(R (R Z5770 u32 32) u56 56)⟩,⟨Z1031,(R u107 Z2238 107),Z3586,(R Z6534 u94 94)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7032,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u90 Z1452 90),(R u49 Z2578 49),(R Z5008 u56 56)⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z7598 u94 94),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,Z1840,(R u128 Z2874 128),(R (R (R Z5549 u23 23) u32 32) u87 87)⟩,⟨(R Z747 u16 16),(R Z2048 u111 111),(R u128 Z3195 128),(R Z5843 u56 56)⟩,⟨(R u22 Z1100 22),(R u107 Z2274 107),Z3756,(R Z6715 u16 16)⟩⟩,⟨⟨⟨Z183,(R Z7259 u94 94),Z183,Z183⟩,(R Z1514 u94 94),Z2667,(R Z5047 u56 56)⟩,⟨⟨(R u107 Z542 107),(R Z7735 u94 94),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1886,(R u90 Z2982 90),(R Z5666 u32 32)⟩,⟨(R u78 Z816 78),(R Z2097 u72 72),(R u128 (R u127 Z3299 127) 128),Z6082⟩,⟨Z1254,(R u109 Z2326 109),Z3830,Z6811⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7327 u16 16),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u128 Z1658 128),(R u113 Z2718 113),(R Z5281 u56 56)⟩,⟨Z592,Z1965,Z3052,(R Z5715 u32 32)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z2202 u110 110),Z3420,Z6334⟩,⟨(R u90 Z1348 90),(R (R Z2459 u16 16) u64 64),(R Z4238 u56 56),Z6904⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15777 ok15777)
