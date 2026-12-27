import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s37595 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 16980599027) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 105014032031887) (lf 8855355968876922372112) (lf 105014032031887) (lf 105014032031887)) (node (lf 138001528610995) (lf 9298167918430513791028) (lf 138001528610995) (lf 138001528610995)) (node (lf 15101272217) (lf 129753378816036) (lf 15101272217) (lf 15101272217))) (node (node (lf 92919001391241) (lf 3326217) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121808009) (lf 9298239960631389061144) (lf 97318121808009) (lf 97318121808009)) (node (lf 1026937276964839556) (lf 123159127523406) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16443580645) (lf 134155988795496) (lf 16443580645) (lf 16443580645))) (node (node (lf 927828394254614662) (lf 3440961) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11216124835161333661736) (lf 6863008542915004121128) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 100344827939107644646129676) (lf 81373255860236) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 68727060930637)) (node (node (lf 1237015) (lf 3195253) (lf 1237015) (lf 1237015)) (node (lf 1098979476296319124) (lf 131953878499386) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 114912858317001) (lf 107763145932836) (lf 114912858317001) (lf 114912858317001)) (lf 16175194321))) (node (node (node (lf 4630814725) (lf 16980599029) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499013) (lf 6862900447727854010392) (lf 99517413499013) (lf 99517413499013)) (node (lf 69823350956087) (lf 138550679928886) (lf 69823350956087) (lf 69823350956087)) (node (lf 137453719077018) (lf 96768432144426) (lf 137453719077018) (lf 137453719077018))) (node (node (lf 10403029131) (lf 3408153) (lf 10403029131) (lf 10403029131)) (node (lf 1342130966025822218) (lf 105563719991326) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 44535120437257) (lf 9372081028500401651824) (lf 44535120437257) (lf 44535120437257)) (lf 16040927463)) (node (node (lf 10035389090457605734408) (lf 3391821) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1080969475564830864) (lf 131952670539816) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 130306960629901) (lf 96766418878476) (lf 130306960629901) (lf 130306960629901)) (lf 139104396091565)) (node (node (lf 12282159239) (lf 3408255) (lf 12282159239) (lf 12282159239)) (node (lf 135802102669479) (lf 1671244) (lf 135802102669479) (lf 135802102669479)) (node (lf 132506252353737) (lf 104465416306736) (lf 132506252353737) (lf 132506252353737)) (lf 16577896691))) (node (node (node (lf 10134560903) (lf 17114816703) (lf 10134560903) (lf 10134560903)) (node (lf 100066833784966) (lf 94568200896536) (lf 100066833784966) (lf 100066833784966)) (node (lf 864796144299327646) (lf 112163071557696) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16980353237) (lf 129754184122416) (lf 16980353237) (lf 16980353237))) (node (node (lf 81000834017446539126980612) (lf 3178789) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403964941) (lf 100066161770526) (lf 59926403964941) (lf 59926403964941)) (node (lf 119310502109321) (lf 129751499767816) (lf 119310502109321) (lf 119310502109321)) (lf 108807456308923179341512744)) (node (node (lf 936845489248239752) (lf 3539287) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 133602945163411) (lf 7527172396562072010796) (lf 133602945163411) (lf 133602945163411)) (node (lf 131405666967695) (lf 127552879132686) (lf 131405666967695) (lf 131405666967695)) (lf 69826438291535)) (node (node (lf 119309428007049) (lf 9297870661063897497616) (lf 119309428007049) (lf 119309428007049)) (node (lf 31339772813337) (lf 2064508) (lf 31339772813337) (lf 31339772813337)) (node (lf 134705007206549) (lf 1949806) (lf 134705007206549) (lf 134705007206549)) (lf 13724936101521842143284))) (node (node (node (lf 40134926082057) (lf 139654889996480) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061861) (lf 9371765728147973521432) (lf 31339370061861) (lf 31339370061861)) (node (lf 1613893) (lf 138551887888456) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 107764488110136) (lf 1925349) (lf 1925349))) (node (node (lf 17043571204103) (lf 3227955) (lf 17043571204103) (lf 17043571204103)) (node (lf 1062946280693907620) (lf 9372026940224896368670) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15772262603) (lf 8560081958509419560968) (lf 15772262603) (lf 15772262603)) (lf 7315742763)) (node (node (lf 46732801155093) (lf 3228003) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864341) (lf 138550545711156) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843434569) (lf 90169885884436) (lf 62127843434569) (lf 62127843434569)) (lf 62129856946257)) (node (node (lf 12550627475) (lf 131951059927056) (lf 12550627475) (lf 12550627475)) (node (lf 101717107875993) (lf 109963242962996) (lf 101717107875993) (lf 101717107875993)) (node (lf 1777815) (lf 7674593222366639472676) (lf 1777815) (lf 1777815)) (lf 8523800679)))) (node (node (node (node (lf 1138823) (lf 17114816747) (lf 1138823) (lf 1138823)) (node (lf 104464276209806) (lf 8855364976076177129488) (lf 104464276209806) (lf 104464276209806)) (node (lf 138001260109995) (lf 139650057355316) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007709) (lf 8560226089090658467876) (lf 1007709) (lf 1007709))) (node (node (lf 6198790635083801870468) (lf 3162383) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 92369580261406) (lf 128104447385737) (lf 128104447385737)) (node (lf 4899528711) (lf 138552290541646) (lf 4899528711) (lf 4899528711)) (node (lf 15906676933) (lf 8560226103384309628990) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361898509) (lf 3547567) (lf 44531361898509) (lf 44531361898509)) (node (lf 132503030833321) (lf 8855274917277769089064) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912724082829) (lf 1146892) (lf 114912724082829) (lf 114912724082829)) (lf 68726792233005)) (node (node (lf 3691192343) (lf 3449251) (lf 3691192343) (lf 3691192343)) (node (lf 1499191) (lf 123158187999296) (lf 1499191) (lf 1499191)) (node (lf 123709085573321) (lf 130852890460196) (lf 123709085573321) (lf 123709085573321)) (lf 132507057856689))) (node (node (node (lf 13221568645) (lf 16980549853) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682631073957) (lf 9297870665461944008728) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 69823216705567) (lf 112162668904506) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389402717) (lf 114360618450986) (lf 8389402717) (lf 8389402717))) (node (node (lf 11476787339) (lf 3375389) (lf 11476787339) (lf 11476787339)) (node (lf 129205167022219) (lf 131951999451166) (lf 129205167022219) (lf 129205167022219)) (node (lf 99135164195684672269221896) (lf 6493884492663606050824) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16577847527)) (node (node (lf 97316511015049) (lf 3408207) (lf 97316511015049) (lf 97316511015049)) (node (lf 63225610018867) (lf 139649252048936) (lf 63225610018867) (lf 63225610018867)) (node (lf 8707854109071898132620) (lf 101164465455116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 130307497500845)) (node (node (lf 10330428896601853558792) (lf 3539327) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 100617327796375) (lf 1687630) (lf 100617327796375) (lf 100617327796375)) (node (lf 8855446076609906966728) (lf 130853695766576) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16577880243))) (node (node (node (lf 11208351879) (lf 17114833137) (lf 11208351879) (lf 11208351879)) (node (lf 126456052375686) (lf 105563317338136) (lf 126456052375686) (lf 126456052375686)) (node (lf 1144019321196298398) (lf 138551351017536) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1585320401323098192) (lf 8560172052492199690288) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 95117487743109) (lf 3211559) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403915789) (lf 105563719991326) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 7010501413119470108680) (lf 128107668906121) (lf 128107668906121)) (lf 128108608430249)) (node (node (lf 10134659219) (lf 3473755) (lf 10134659219) (lf 10134659219)) (node (lf 1089971177462849682) (lf 131952938975276) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 131405532684431) (lf 93468018163726) (lf 131405532684431) (lf 131405532684431)) (lf 132507192058063)) (node (node (lf 7969822186296669536392) (lf 7600815242275805528080) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953542185) (lf 7527091336166825705524) (lf 35737953542185) (lf 35737953542185)) (node (lf 1098999269854716052) (lf 130854635290686) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 139104664461525))) (node (node (node (lf 84122371432583) (lf 3187075) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999397) (lf 109961363914776) (lf 57728185999397) (lf 57728185999397)) (node (lf 11953940565911115702276) (lf 113263388508236) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1990891) (lf 134152767569976) (lf 1990891) (lf 1990891))) (node (node (lf 87420906365067) (lf 3408183) (lf 87420906365067) (lf 87420906365067)) (node (lf 1062946280693858444) (lf 94569274638376) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1679437) (lf 8560117987306438590472) (lf 1679437) (lf 1679437)) (lf 16040960235)) (node (node (lf 99516071190675) (lf 3211625) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740197) (lf 112162400469046) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843434513) (lf 8707655917696434176020) (lf 62127843434513) (lf 62127843434513)) (lf 62129856716849)) (node (node (lf 1279072873453092876) (lf 8264952072126085890064) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 106115288604825) (lf 8855355988668131672116) (lf 106115288604825) (lf 106115288604825)) (node (lf 135254427353238) (lf 6789194542823244169252) (lf 135254427353238) (lf 135254427353238)) (lf 17114783975)))) (node (node (node (node (lf 1089541) (lf 9372081034555501134010) (lf 1089541) (lf 1089541)) (node (lf 10773132750418941878276) (lf 9298239956233342550032) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1126004372998013082) (lf 109963377180726) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007643) (lf 7674638259462424887334) (lf 1007643) (lf 1007643))) (node (node (lf 7379454317793767399558) (lf 3375377) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 6789194545579406164104) (lf 92369580261406) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490512007) (lf 131955623329876) (lf 13490512007) (lf 13490512007)) (lf 15369543845)) (node (node (lf 26939175837705) (lf 3293509) (lf 26939175837705) (lf 26939175837705)) (node (lf 106114751733905) (lf 112161460944936) (lf 106114751733905) (lf 106114751733905)) (node (lf 121510062301381) (lf 127552744914956) (lf 121510062301381) (lf 121510062301381)) (lf 132507057873101)) (node (node (lf 10268893331) (lf 3391869) (lf 10268893331) (lf 10268893331)) (node (lf 65425170178103) (lf 113263120072776) (lf 65425170178103) (lf 65425170178103)) (node (lf 123709085573265) (lf 1359910) (lf 123709085573265) (lf 123709085573265)) (lf 16175145169))) (node (node (node (lf 11074183301) (lf 2089087) (lf 11074183301) (lf 11074183301)) (node (lf 1324087979945549830) (lf 6862945483724127797272) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 140200686117051) (lf 116560715481146) (lf 140200686117051) (lf 140200686117051)) (node (lf 761941) (lf 8781505956480817807402) (lf 761941) (lf 761941))) (node (node (lf 7453250302387237781643) (lf 3490077) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1053944578930204810) (lf 7379508364282998194206) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 128106595147973) (lf 90169080578056) (lf 128106595147973) (lf 128106595147973)) (lf 15503777959)) (node (node (lf 114908697043081) (lf 3375445) (lf 114908697043081) (lf 114908697043081)) (node (lf 102816619602099) (lf 138550008840236) (lf 102816619602099) (lf 102816619602099)) (node (lf 61028331806735) (lf 127552744914956) (lf 61028331806735) (lf 61028331806735)) (lf 8855504637150434525356)) (node (node (lf 10330573028832560988168) (lf 7526956208386795044880) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076653869361651925158) (lf 139652204838996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8855446076609772716176) (lf 114361557975096) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 68727329415253))) (node (node (node (lf 7305658333200028598407) (lf 17114734785) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 131951596797976) (lf 22542605918217) (lf 22542605918217)) (node (lf 175926223028280) (lf 112163608428616) (lf 175926223028280) (lf 175926223028280)) (node (lf 193520556769360) (lf 8707908134668730171440) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 774698310208405636) (lf 3162411) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 95119232770189) (lf 9298077834343338311710) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262138234951729288) (lf 6789149491433807593480) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132506789159081)) (node (node (lf 12013756563) (lf 3375457) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579237) (lf 105565196386356) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071971074416623758) (lf 90169885884436) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 9372026984762366017742)) (node (node (lf 253979) (lf 7527046280379342618640) (lf 253979) (lf 253979)) (node (lf 94298575369917379513745432) (lf 7600896326860307644468) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 974937) (lf 130855843250256) (lf 974937) (lf 974937)) (lf 1135041812513980628))) (node (node (node (lf 110511187370119) (lf 3293443) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727649128457) (lf 9298077831044803428376) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111478853765) (lf 123158993305676) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 130854635290686) (lf 7047258149) (lf 7047258149))) (node (node (lf 113810124972175) (lf 3211577) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695672361) (lf 113260972589096) (lf 62125695672361) (lf 62125695672361)) (node (lf 59928551710733) (lf 127552476479496) (lf 59928551710733) (lf 59928551710733)) (lf 16846282987)) (node (node (lf 117108257235077) (lf 3195245) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322573477) (lf 131953610063926) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192781) (lf 129752305074196) (lf 62128917192781) (lf 62128917192781)) (lf 13577312605488510992464)) (node (node (lf 156136825323532) (lf 100065222246416) (lf 156136825323532) (lf 156136825323532)) (node (lf 864792845495894168) (lf 8265069185507607035956) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5973385241) (lf 8781442902787499622436) (lf 5973385241) (lf 5973385241)) (lf 2056315)))) (node (node (node (node (lf 4630585349) (lf 1711436586065756268) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552453) (lf 6198817661073102192664) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356244535) (lf 9298086854736732602422) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810587) (lf 104464745218086) (lf 1810587) (lf 1810587))) (node (node (lf 5033271307) (lf 3522833) (lf 5033271307) (lf 5033271307)) (node (lf 8560118009301034123400) (lf 94568603549726) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1035941177416278150) (lf 139653010145376) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7047274535)) (node (node (lf 10035244958226898321416) (lf 3424585) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 864788446778294416) (lf 116559507521576) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 121510062301325) (lf 90169349013516) (lf 121510062301325) (lf 121510062301325)) (lf 139104396091621)) (node (node (lf 10671546515) (lf 3506557) (lf 10671546515) (lf 10671546515)) (node (lf 101717107957927) (lf 113263388508236) (lf 101717107957927) (lf 101717107957927)) (node (lf 114912724066449) (lf 129753513033766) (lf 114912724066449) (lf 114912724066449)) (lf 1990771))) (node (node (node (lf 1006706695) (lf 1720444884563640382) (lf 1006706695) (lf 1006706695)) (node (lf 100616656707719) (lf 9371702677753190219800) (lf 100616656707719) (lf 100616656707719)) (node (lf 105015911309471) (lf 9298239979323086733370) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305045) (lf 104465416306736) (lf 15101305045) (lf 15101305045))) (node (node (lf 3020038157) (lf 3440927) (lf 3020038157) (lf 3020038157)) (node (lf 26941055131661) (lf 98966650126366) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311039013061) (lf 1114120) (lf 119311039013061) (lf 119311039013061)) (lf 62129454227529)) (node (node (lf 936828446616682632) (lf 3490133) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 133603213615283) (lf 9297969755648862617644) (lf 133603213615283) (lf 133603213615283)) (node (lf 12322920481182758518798) (lf 9003074034455920082956) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 1957999)) (node (node (lf 101715094462601) (lf 9297843639466133225488) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653868811560468630) (lf 139653010145376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544200349672429617172) (lf 1605700) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 68727329169461))) (node (node (node (lf 13745036271621) (lf 16980385985) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727649128487) (lf 8264952076524132401176) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953575609) (lf 8855446071655795523656) (lf 12953575609) (lf 12953575609)) (node (lf 843877) (lf 104465550524466) (lf 843877) (lf 843877))) (node (node (lf 918828891447050372) (lf 3211569) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304007577765) (lf 123155906297886) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302231115) (lf 8707610875103090622472) (lf 5302231115) (lf 5302231115)) (lf 1080992019110232232)) (node (node (lf 5704425491) (lf 3490145) (lf 5704425491) (lf 5704425491)) (node (lf 64324987412517) (lf 116560312827956) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750412365) (lf 1212436) (lf 53331750412365) (lf 53331750412365)) (lf 1144046262788341966)) (node (node (lf 3959676955) (lf 102264245534736) (lf 3959676955) (lf 3959676955)) (node (lf 101717107974313) (lf 9297996781644673400884) (lf 101717107974313) (lf 101717107974313)) (node (lf 974871) (lf 130857722298476) (lf 974871) (lf 974871)) (lf 9298262528114529304756))) (node (node (node (lf 110510650499205) (lf 3547567) (lf 110510650499205) (lf 110510650499205)) (node (lf 92919941079177) (lf 8855446045267516456984) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026937276964864197) (lf 139651667968076) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7852564549) (lf 129756331606096) (lf 7852564549) (lf 7852564549))) (node (node (lf 7600770206283894702214) (lf 3522875) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737416572945) (lf 138549740404776) (lf 35737416572945) (lf 35737416572945)) (node (lf 59928551661581) (lf 8560145008904202862600) (lf 59928551661581) (lf 59928551661581)) (lf 15772246187)) (node (node (lf 954846693886673028) (lf 3457393) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702591025301) (lf 112162668904506) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750363153) (lf 96768029491236) (lf 53331750363153) (lf 53331750363153)) (lf 16175194349)) (node (node (lf 1288063580369010702) (lf 109960827043856) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 11585104751532957843482) (lf 9371873829932193398836) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101272277) (lf 8707691955289546227748) (lf 15101272277) (lf 15101272277)) (lf 8523833459))))) (node (node (node (node (node (lf 1106053) (lf 16980599019) (lf 1106053) (lf 1106053)) (node (lf 105014031999119) (lf 112159850332176) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015911211163) (lf 131953475846196) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564270233) (lf 134151425392676) (lf 14564270233) (lf 14564270233))) (node (node (lf 110511187435657) (lf 3178765) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104984289445) (lf 9372026936926361485336) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630279) (lf 131955220676686) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 130857722298476) (lf 15638241477) (lf 15638241477))) (node (node (lf 1187857) (lf 3473729) (lf 1187857) (lf 1187857)) (node (lf 11216124826914660876304) (lf 8264961092519480180776) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 100344827939109294114897932) (lf 91268860657676) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 68727060930605)) (node (node (lf 1677910035) (lf 3228021) (lf 1677910035) (lf 1677910035)) (node (lf 9002839869819446395028) (lf 1523770) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085573325) (lf 114360215797796) (lf 123709085573325) (lf 123709085573325)) (lf 16175194289))) (node (node (node (lf 9463472261) (lf 16980599021) (lf 9463472261) (lf 9463472261)) (node (lf 125906229502117) (lf 7379409281792660979736) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823350956063) (lf 139650191573046) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810525) (lf 101166478721066) (lf 1810525) (lf 1810525))) (node (node (lf 11476770955) (lf 3424537) (lf 11476770955) (lf 11476770955)) (node (lf 1342130966965346314) (lf 112160789856286) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 57729259970569) (lf 139654889193596) (lf 57729259970569) (lf 57729259970569)) (lf 16577798375)) (node (node (lf 79724190736521) (lf 3457357) (lf 79724190736521) (lf 79724190736521)) (node (lf 8855301943827363070096) (lf 9298239969427482083368) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8707854109071898132676) (lf 7674638245168773726220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507057627309)) (node (node (lf 6715326495144419672198) (lf 3441023) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642841255) (lf 138552156323916) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085524113) (lf 114361021104176) (lf 123709085524113) (lf 123709085524113)) (lf 16846332147))) (node (node (node (lf 11208302727) (lf 17114783983) (lf 11208302727) (lf 11208302727)) (node (lf 126456052383911) (lf 98966247473176) (lf 126456052383911) (lf 126456052383911)) (node (lf 1144019871287689398) (lf 116561118134336) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 16980353229) (lf 130853695766576) (lf 16980353229) (lf 16980353229))) (node (node (lf 95117487743115) (lf 3309861) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055082509) (lf 9371765731446508404766) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 6125057697579801018376) (lf 128106595131529) (lf 128106595131529)) (lf 13282160193960348811304)) (node (node (lf 3422724115) (lf 3359067) (lf 3422724115) (lf 3422724115)) (node (lf 133603213598867) (lf 109962706092076) (lf 133603213598867) (lf 133603213598867)) (node (lf 131405532717255) (lf 129751902421006) (lf 131405532717255) (lf 131405532717255)) (lf 13503521126143666995278)) (node (node (lf 828746454143238280) (lf 9371657637358869921808) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953558569) (lf 2080894) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704470204565) (lf 1998964) (lf 134704470204565) (lf 134704470204565)) (lf 139104664576213))) (node (node (node (lf 79791760533807327459983364) (lf 139654084690112) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 102264782405656) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734412161093) (lf 139651399532616) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 114361557975096) (lf 1990885) (lf 1990885))) (node (node (lf 43432789811215) (lf 3309875) (lf 43432789811215) (lf 43432789811215)) (node (lf 8707655931444491223180) (lf 138549069316126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 6789203534629336137736) (lf 13758980235) (lf 13758980235)) (lf 7449960523)) (node (node (lf 5704425477) (lf 3309923) (lf 5704425477) (lf 5704425477)) (node (lf 64324987297813) (lf 139650057355316) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523123217) (lf 93468420816916) (lf 44535523123217) (lf 44535523123217)) (lf 62129856946225)) (node (node (lf 12550627467) (lf 1179664) (lf 12550627467) (lf 12550627467)) (node (lf 106115288703145) (lf 9371846808334429126708) (lf 106115288703145) (lf 106115288703145)) (node (lf 2023623) (lf 8560036937906308562980) (lf 2023623) (lf 2023623)) (lf 8523800631)))) (node (node (node (node (lf 1204359) (lf 17114816699) (lf 1204359) (lf 1204359)) (node (lf 104464276177038) (lf 8855446040869469945872) (lf 104464276177038) (lf 104464276177038)) (node (lf 855786745484361882) (lf 8264979114614571089974) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 761883) (lf 93469628776486) (lf 761883) (lf 761883))) (node (node (lf 7379382255801213173892) (lf 3244303) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521225897) (lf 6715371534432717832222) (lf 128105521225897) (lf 128105521225897)) (node (lf 6912794631) (lf 139651802185806) (lf 6912794631) (lf 6912794631)) (node (lf 15906676901) (lf 8707800055974254477374) (lf 15906676901) (lf 15906676901))) (node (node (lf 26939175854089) (lf 3178821) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751766673) (lf 102265856147496) (lf 106114751766673) (lf 106114751766673)) (node (lf 130305886871749) (lf 104463000387596) (lf 130305886871749) (lf 130305886871749)) (lf 110016824881924623630630956)) (node (node (lf 2080563219) (lf 3187075) (lf 2080563219) (lf 2080563219)) (node (lf 34638441930803) (lf 131954281152576) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178595529) (lf 134151425392676) (lf 132505178595529) (lf 132505178595529)) (lf 16175177937))) (node (node (node (lf 10000375941) (lf 16980484317) (lf 10000375941) (lf 10000375941)) (node (lf 1026915284316102788) (lf 9371657641756916432920) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 69823216672799) (lf 9298077849736501100602) (lf 69823216672799) (lf 69823216672799)) (node (lf 794717) (lf 127554758180906) (lf 794717) (lf 794717))) (node (node (lf 13624270987) (lf 3391773) (lf 13624270987) (lf 13624270987)) (node (lf 102266125508746) (lf 1294366) (lf 102266125508746) (lf 102266125508746)) (node (lf 99135754527527676485877768) (lf 76974940848136) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040911047)) (node (node (lf 114908697059465) (lf 3457359) (lf 114908697059465) (lf 114908697059465)) (node (lf 11289920815357227335731) (lf 98967589650476) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 8707854107422429315212) (lf 104463000387596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104127393965)) (node (node (lf 10330573011789929414664) (lf 5829855753602429288464) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015642742935) (lf 138552290541646) (lf 105015642742935) (lf 105015642742935)) (node (lf 8855378520966094717072) (lf 1458226) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16846315699))) (node (node (node (lf 13355835527) (lf 17114833121) (lf 13355835527) (lf 13355835527)) (node (lf 1384489) (lf 109961363914776) (lf 1384489) (lf 1384489)) (node (lf 1581121) (lf 7600977402648716738632) (lf 1581121) (lf 1581121)) (node (lf 1585320401323098192) (lf 8560226095687728234544) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 112709673787525) (lf 3260711) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390292645) (lf 109961766567966) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443769540) (lf 8560027915313891016712) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132506789388489)) (node (node (lf 10403094675) (lf 3490139) (lf 10403094675) (lf 10403094675)) (node (lf 1089973376486105234) (lf 139649520484396) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1071971074416656582) (lf 96766553096206) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 140203907735759)) (node (node (lf 972878684850667656) (lf 8855193839290336739344) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35737953542169) (lf 7600878312461798129716) (lf 35737953542169) (lf 35737953542169)) (node (lf 1098997070629994644) (lf 114362363281476) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 139104664461493))) (node (node (node (lf 92918464454791) (lf 3227907) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112224777) (lf 7600977376260437671960) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747322053) (lf 9298086866831360507980) (lf 117111747322053) (lf 117111747322053)) (node (lf 133056612319460) (lf 8560172056890246201400) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 113809185431691) (lf 3424567) (lf 113809185431691) (lf 113809185431691)) (node (lf 1450033) (lf 98967321215016) (lf 1450033) (lf 1450033)) (node (lf 59928820162635) (lf 8707691939896383438856) (lf 59928820162635) (lf 59928820162635)) (lf 16846266603)) (node (node (lf 117108257235091) (lf 3309929) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740181) (lf 113261912113206) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395977) (lf 101165002326036) (lf 53331750395977) (lf 53331750395977)) (lf 62129722695761)) (node (node (lf 156136825372692) (lf 98965710602256) (lf 156136825372692) (lf 156136825372692)) (node (lf 864792845495992488) (lf 112162266251316) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1777753) (lf 96768029491236) (lf 1777753) (lf 1777753)) (lf 17114783927)))) (node (node (node (node (lf 872488965) (lf 2072701) (lf 872488965) (lf 872488965)) (node (lf 10773348923201055662084) (lf 9372026932528314974224) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1126002723126591642) (lf 112162400469046) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1558312547454107674) (lf 8560081975002093977638) (lf 1558312547454107674) (lf 1558312547454107674))) (node (node (lf 7379454317793767399556) (lf 3408145) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8560118009301034123428) (lf 9297915704756752678942) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15503843527) (lf 138552693194836) (lf 15503843527) (lf 15503843527)) (lf 9003074085041038983332)) (node (node (lf 44531361882121) (lf 3342661) (lf 44531361882121) (lf 44531361882121)) (node (lf 132504104607913) (lf 9298077839840896450600) (lf 132504104607913) (lf 132504104607913)) (node (lf 130306155323589) (lf 129751768203276) (lf 130306155323589) (lf 130306155323589)) (lf 139104127639757)) (node (node (lf 10671562903) (lf 3416479) (lf 10671562903) (lf 10671562903)) (node (lf 34638307680295) (lf 116561655005256) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178595473) (lf 104464745218086) (lf 132505178595473) (lf 132505178595473)) (lf 16175145137))) (node (node (node (lf 13221666949) (lf 1720444884832141422) (lf 13221666949) (lf 13221666949)) (node (lf 1324114369164148775) (lf 8264898033328603856920) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 106115691372703) (lf 123157785346106) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389369933) (lf 97868346441776) (lf 8389369933) (lf 8389369933))) (node (node (lf 1155085) (lf 3522845) (lf 1155085) (lf 1155085)) (node (lf 128655344099466) (lf 7600869293167915466782) (lf 128655344099466) (lf 128655344099466)) (node (lf 110514274869385) (lf 91268592222216) (lf 110514274869385) (lf 110514274869385)) (lf 9076870068535266164902)) (node (node (lf 114910844559501) (lf 3391829) (lf 114910844559501) (lf 114910844559501)) (node (lf 100617462112403) (lf 7527082324569524437036) (lf 100617462112403) (lf 100617462112403)) (node (lf 12322920481182758551622) (lf 129751768203276) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 9298240007368015970476)) (node (node (lf 10330573028832560971784) (lf 8264825971336519286800) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653869361651925142) (lf 131956428636256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1744981) (lf 127555697705016) (lf 1744981) (lf 1744981)) (lf 68727329415221))) (node (node (node (lf 1122313) (lf 17114603713) (lf 1122313) (lf 1122313)) (node (lf 57727112241189) (lf 1245208) (lf 57727112241189) (lf 57727112241189)) (node (lf 175926223028272) (lf 8265069196502723313736) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305041) (lf 8781695110963702595632) (lf 15101305041) (lf 15101305041))) (node (node (lf 918813498284261508) (lf 3195179) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130303739125925) (lf 113260301500446) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769480) (lf 91268592222216) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1080992019110461640)) (node (node (lf 801725406134829203) (lf 3408225) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 31339638579221) (lf 109963242962996) (lf 31339638579221) (lf 31339638579221)) (node (lf 1071970524325265550) (lf 91269397528596) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1144046262788374758)) (node (node (lf 221203) (lf 94567664025616) (lf 221203) (lf 221203)) (node (lf 11511056563710617616424) (lf 8264979113515059462196) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 729111) (lf 129757942218856) (lf 729111) (lf 729111)) (lf 1135041812513980596))) (node (node (node (lf 110512261111943) (lf 3318163) (lf 110512261111943) (lf 110512261111943)) (node (lf 57728185999369) (lf 8855364980474223640600) (lf 57728185999369) (lf 57728185999369)) (node (lf 125908377247941) (lf 131955086458956) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 114362363281476) (lf 7852630117) (lf 7852630117))) (node (node (lf 113810124955787) (lf 3277113) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737416605713) (lf 123156577386536) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928820162629) (lf 129751499767816) (lf 59928820162629) (lf 59928820162629)) (lf 16040943819)) (node (node (lf 117110136316053) (lf 3285391) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573461) (lf 1490998) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750395921) (lf 134150351650836) (lf 53331750395921) (lf 53331750395921)) (lf 13577312605488510795824)) (node (node (lf 1302559) (lf 102264245534736) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 8855364995867386429492) (lf 1531963) (lf 1531963)) (node (lf 6510288969) (lf 97867541135396) (lf 6510288969) (lf 6510288969)) (lf 8523849851)))) (node (node (node (node (lf 1409392645) (lf 1711436586065756252) (lf 1409392645) (lf 1409392645)) (node (lf 125905692598437) (lf 6346391613663047041048) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356244511) (lf 116560447045686) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056395) (lf 127554489745446) (lf 2056395) (lf 2056395))) (node (node (lf 2885804043) (lf 3358995) (lf 2885804043) (lf 2885804043)) (node (lf 8560118009301034107016) (lf 98966650126366) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1646665) (lf 9372081019704308629600) (lf 1646665) (lf 1646665)) (lf 7449927751)) (node (node (lf 10035389073414974177288) (lf 3293515) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1080969475564863656) (lf 123156577386536) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 130306155323533) (lf 6494001588452941152268) (lf 130306155323533) (lf 130306155323533)) (lf 132507057823949)) (node (node (lf 12282159251) (lf 3539325) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957911) (lf 116561923440716) (lf 101717107957911) (lf 101717107957911)) (node (lf 132506252353741) (lf 1392682) (lf 132506252353741) (lf 132506252353741)) (lf 8255348851))) (node (node (node (lf 2617319431) (lf 14093884496544902529086) (lf 2617319431) (lf 2617319431)) (node (lf 127005875314855) (lf 94568200896536) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551866551) (lf 138550948364346) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305037) (lf 107763951239216) (lf 15101305037) (lf 15101305037))) (node (node (lf 5167521805) (lf 3473695) (lf 5167521805) (lf 5167521805)) (node (lf 59926672416811) (lf 9297969747952281223198) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035269) (lf 104462731952136) (lf 128107132035269) (lf 128107132035269)) (lf 62129453998121)) (node (node (lf 7674638247921714299016) (lf 3539285) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 133602810945683) (lf 9371756731943835041836) (lf 133602810945683) (lf 133602810945683)) (node (lf 12322920480632667160590) (lf 96766553096206) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 69826572574827)) (node (node (lf 101715094446217) (lf 6641539514444890226704) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515577) (lf 1966192) (lf 1515577) (lf 1515577)) (node (lf 12544308438262711230484) (lf 1704016) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 64328208916533))) (node (node (node (lf 22541666230281) (lf 16175079617) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833174537) (lf 98966247473176) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575601) (lf 123158724870216) (lf 12953575601) (lf 12953575601)) (node (lf 942183) (lf 134152364916786) (lf 942183) (lf 942183))) (node (node (lf 918828891648401540) (lf 3326257) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304007577741) (lf 9371954882630858309662) (lf 130304007577741) (lf 130304007577741)) (node (lf 7181295691) (lf 9002758780282980319240) (lf 7181295691) (lf 7181295691)) (lf 1080992018976014504)) (node (node (lf 1677893637) (lf 3514795) (lf 1677893637) (lf 1677893637)) (node (lf 64324987412501) (lf 123157382692916) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843434573) (lf 114359142055956) (lf 62127843434573) (lf 62127843434573)) (lf 1144045712696983758)) (node (node (lf 10671579283) (lf 109960827043856) (lf 10671579283) (lf 10671579283)) (node (lf 101717107974297) (lf 9371783757939645825076) (lf 101717107974297) (lf 101717107974297)) (node (lf 1540295949652901910) (lf 6494001601647080685604) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 1135041811574325428))) (node (node (node (lf 92919001325701) (lf 3178761) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447402149) (lf 123155503644696) (lf 128104447402149) (lf 128104447402149)) (node (lf 954875284611965060) (lf 9372081008709192351820) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7852564517) (lf 130855843250256) (lf 7852564517) (lf 7852564517))) (node (node (lf 927820697673220230) (lf 3350935) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 62126769446953) (lf 139649252048936) (lf 62126769446953) (lf 62126769446953)) (node (lf 100344827939109294114947140) (lf 78074720927756) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1941613)) (node (node (lf 954862087250813074) (lf 3482023) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702322458773) (lf 113262180548666) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843385361) (lf 101166076067876) (lf 62127843385361) (lf 62127843385361)) (lf 132507192107217)) (node (node (lf 1288063580368977934) (lf 9298059812248247402512) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 11585104749883086422042) (lf 116560312827956) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564368585) (lf 104464611000356) (lf 14564368585) (lf 14564368585)) (lf 8523833451))))) (node (node (node (node (node (lf 1138821) (lf 16980598971) (lf 1138821) (lf 1138821)) (node (lf 87421510402190) (lf 9298077826646756917264) (lf 87421510402190) (lf 87421510402190)) (node (lf 138001528610987) (lf 9298239976024551850036) (lf 138001528610987) (lf 138001528610987)) (node (lf 1008925627771322520) (lf 8560145024297365651492) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 110512261177481) (lf 3244301) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168319113) (lf 138548666662936) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302198343) (lf 9298239990318203011150) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 134156257230956) (lf 15638241445) (lf 15638241445))) (node (node (lf 9346855575561) (lf 3506497) (lf 9346855575561) (lf 9346855575561)) (node (lf 106114751766697) (lf 100066832859176) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912724082885) (lf 96766418878476) (lf 114912724082885) (lf 114912724082885)) (lf 62129722466349)) (node (node (lf 2080579607) (lf 3277173) (lf 2080579607) (lf 2080579607)) (node (lf 1098977826827436180) (lf 138550948364346) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 132505178595533) (lf 127554355527716) (lf 132505178595533) (lf 132505178595533)) (lf 16175177961))) (node (node (node (lf 10000343173) (lf 139105067245805) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 8855148807692109463576) (lf 125906229436549) (lf 125906229436549)) (node (lf 34638576148511) (lf 105565599039546) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321749) (lf 104465013653546) (lf 6510321749) (lf 6510321749))) (node (node (lf 13624254603) (lf 3490073) (lf 13624254603) (lf 13624254603)) (node (lf 102815948431499) (lf 113260301500446) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729796874249) (lf 76974940848136) (lf 57729796874249) (lf 57729796874249)) (lf 15638257863)) (node (node (lf 97316511015053) (lf 3490125) (lf 97316511015053) (lf 97316511015053)) (node (lf 1466419) (lf 9372026945722454507560) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 8560081960708442816524) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104127590605)) (node (node (lf 1253401) (lf 3473791) (lf 1253401) (lf 1253401)) (node (lf 105015642841239) (lf 139651667968076) (lf 105015642841239) (lf 105015642841239)) (node (lf 132505178546321) (lf 127555160834096) (lf 132505178546321) (lf 132505178546321)) (lf 16443662515))) (node (node (node (lf 13355786375) (lf 17114718399) (lf 13355786375) (lf 13355786375)) (node (lf 126455112851590) (lf 100065759117336) (lf 126455112851590) (lf 126455112851590)) (node (lf 1144019871287689374) (lf 123158187999296) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1135030266232471756) (lf 134152230699056) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 112709673787531) (lf 3326245) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926672416805) (lf 8264979101420431556638) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668971721) (lf 6493992579054663139336) (lf 128107668971721) (lf 128107668971721)) (lf 13282160193960214593576)) (node (node (lf 3422773267) (lf 3391835) (lf 3422773267) (lf 3422773267)) (node (lf 837769598330101906) (lf 112161729380396) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 113813078204559) (lf 6493992582353198022670) (lf 113813078204559) (lf 113813078204559)) (lf 140203907735787)) (node (node (lf 972861642219094152) (lf 92368640737296) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953558553) (lf 139654889193596) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098999269854716100) (lf 114361960628286) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 139104664576181))) (node (node (node (lf 79791760605864921497911300) (lf 138554573062336) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128485) (lf 7822284261949826400280) (lf 57727649128485) (lf 57727649128485)) (node (lf 11953940561512800755716) (lf 8265069198701746569292) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1925351) (lf 127555697705016) (lf 1925351) (lf 1925351))) (node (node (lf 43432789794823) (lf 3424565) (lf 43432789794823) (lf 43432789794823)) (node (lf 1062946280693907596) (lf 139648580960286) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893197963) (lf 101164197019656) (lf 13893197963) (lf 13893197963)) (lf 7449960491)) (node (node (lf 5704687637) (lf 3342691) (lf 5704687637) (lf 5704687637)) (node (lf 11363446580124630417428) (lf 102266795671606) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 62128917192783) (lf 96766955749396) (lf 62128917192783) (lf 62128917192783)) (lf 62129856913489)) (node (node (lf 837756402512576650) (lf 138548129792016) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115288703129) (lf 7600977391653600460852) (lf 106115288703129) (lf 106115288703129)) (node (lf 1630359) (lf 6494019616045590200356) (lf 1630359) (lf 1630359)) (lf 17114783987)))) (node (node (node (node (lf 1204363) (lf 16846315707) (lf 1204363) (lf 1204363)) (node (lf 855771350710796430) (lf 123154966773776) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1126004372998078634) (lf 102266795671606) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007691) (lf 6789194543922755797030) (lf 1007691) (lf 1007691))) (node (node (lf 7379454313395251101828) (lf 3293455) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289417) (lf 7379454321087469649950) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893181639) (lf 9372081009808703979598) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 8781587032269226901566) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361898505) (lf 3195205) (lf 44531361898505) (lf 44531361898505)) (node (lf 132504104607917) (lf 105564391079976) (lf 132504104607917) (lf 132504104607917)) (node (lf 112713566560397) (lf 107761535320076) (lf 112713566560397) (lf 112713566560397)) (lf 110016382146554406048989228)) (node (node (lf 2080563207) (lf 3219847) (lf 2080563207) (lf 2080563207)) (node (lf 31339772796967) (lf 1572928) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912858284177) (lf 96768163708966) (lf 114912858284177) (lf 114912858284177)) (lf 16175177905))) (node (node (node (lf 11074117765) (lf 139104664527069) (lf 11074117765) (lf 11074117765)) (node (lf 1026919682362613892) (lf 92369177608216) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 106115691405495) (lf 113262180548666) (lf 106115691405495) (lf 106115691405495)) (node (lf 6241820749) (lf 129753781469226) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476885643) (lf 3440925) (lf 11476885643) (lf 11476885643)) (node (lf 128655344107691) (lf 138549069316126) (lf 128655344107691) (lf 128655344107691)) (node (lf 99135754527527676485861384) (lf 8559919828922833928200) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040911015)) (node (node (lf 114910844559503) (lf 3539279) (lf 114910844559503) (lf 114910844559503)) (node (lf 11289920813158069854226) (lf 105564659515436) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 8707854109071898083468) (lf 107761535320076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9298240007368016167116)) (node (node (lf 10330573028832560988180) (lf 83572547584016) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135802505322663) (lf 123159530176596) (lf 135802505322663) (lf 135802505322663)) (node (lf 8855446076609906966672) (lf 114361155321906) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1126035163149394098))) (node (node (node (lf 11208417415) (lf 17114833089) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663461) (lf 112160387203096) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356228145) (lf 8265060189303468556360) (lf 35738356228145) (lf 35738356228145)) (node (lf 193520556802136) (lf 8707800048277673082928) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 112711552868493) (lf 3309863) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 8855355976573503766558) (lf 97318390292621) (lf 97318390292621)) (node (lf 7969930299079227113608) (lf 6494001586253917896712) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132506789388457)) (node (node (lf 12013707411) (lf 3539291) (lf 12013707411) (lf 12013707411)) (node (lf 1089973376620322962) (lf 100067638165556) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 936862535504150670) (lf 114358739402766) (lf 936862535504150670) (lf 936862535504150670)) (lf 140203773485263)) (node (node (lf 972878684850651272) (lf 92368640737296) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 31339638497305) (lf 100067638165556) (lf 31339638497305) (lf 31339638497305)) (node (lf 1098999269653250196) (lf 127557308317776) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 139104664330421))) (node (node (node (lf 110510650499207) (lf 3252619) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339370061833) (lf 8855355973274968883224) (lf 31339370061833) (lf 31339370061833)) (node (lf 112713432342661) (lf 116561923440716) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 8707908139066776682552) (lf 7315726437) (lf 7315726437))) (node (node (lf 87420906365063) (lf 3506487) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416605737) (lf 100066832859176) (lf 35737416605737) (lf 35737416605737)) (node (lf 59928551710789) (lf 107761266884616) (lf 59928551710789) (lf 59928551710789)) (lf 15906726091)) (node (node (lf 117110136283283) (lf 3342697) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025331) (lf 116560447045686) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843418185) (lf 9002839851673342902292) (lf 62127843418185) (lf 62127843418185)) (lf 62129722695729)) (node (node (lf 156136825372684) (lf 9297969740255699828752) (lf 156136825372684) (lf 156136825372684)) (node (lf 864792845495992472) (lf 9298077846437966217268) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510288981) (lf 7674638258362913259556) (lf 6510288981) (lf 6510288981)) (lf 16577781943)))) (node (node (node (node (lf 1409359877) (lf 68727732084845) (lf 1409359877) (lf 1409359877)) (node (lf 10773348927599102173188) (lf 138548129792016) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 9224227823600260169882) (lf 9298077847537477845046) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810635) (lf 101166210285606) (lf 1810635) (lf 1810635))) (node (node (lf 1006739467) (lf 3440913) (lf 1006739467) (lf 1006739467)) (node (lf 8560081976655523119240) (lf 9371702681051725103134) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893165191) (lf 131956428636256) (lf 13893165191) (lf 13893165191)) (lf 1892455)) (node (node (lf 44533509398541) (lf 3375433) (lf 44533509398541) (lf 44533509398541)) (node (lf 132503030800529) (lf 8855364989270316662824) (lf 132503030800529) (lf 132503030800529)) (node (lf 114912724033677) (lf 130851279847436) (lf 114912724033677) (lf 114912724033677)) (lf 139104127639725)) (node (node (lf 10268893319) (lf 3441021) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123407855638) (lf 131954818023496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556937) (lf 114360350015526) (lf 123709085556937) (lf 123709085556937)) (lf 16174948529))) (node (node (node (lf 13221798021) (lf 1720444884832141374) (lf 13221798021) (lf 13221798021)) (node (lf 1324114368224616454) (lf 92369177608216) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 140200686117047) (lf 9371954898024021098554) (lf 140200686117047) (lf 140200686117047)) (node (lf 761933) (lf 101166881374256) (lf 761933) (lf 761933))) (node (node (lf 1140957195) (lf 3359007) (lf 1140957195) (lf 1140957195)) (node (lf 1417261) (lf 8264952079822667284510) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 96766150443016) (lf 128107132035271) (lf 128107132035271)) (lf 1908841)) (node (node (lf 114910844559497) (lf 3424597) (lf 114910844559497) (lf 114910844559497)) (node (lf 133602945179827) (lf 8855247897879028072492) (lf 133602945179827) (lf 133602945179827)) (node (lf 12322785372643846045710) (lf 134149814779916) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 9298226494919463764140)) (node (node (lf 84122774184073) (lf 8855121781696298680336) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076626847213796245654) (lf 1835104) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135043605) (lf 129754720993336) (lf 64327135043605) (lf 64327135043605)) (lf 68727329300565))) (node (node (node (lf 13745036271623) (lf 16980517089) (lf 13745036271623) (lf 13745036271623)) (node (lf 31339370061863) (lf 138548666662936) (lf 31339370061863) (lf 31339370061863)) (node (lf 1441187619047669808) (lf 8855365006862502707272) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101272273) (lf 8781713125362212110384) (lf 15101272273) (lf 15101272273))) (node (node (lf 7527046280383705464964) (lf 3244331) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739125901) (lf 116558836432926) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443753096) (lf 7010510420318724866056) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1080992019110461608)) (node (node (lf 1220629) (lf 3440993) (lf 1220629) (lf 1220629)) (node (lf 64325255864371) (lf 112162266251316) (lf 64325255864371) (lf 64325255864371)) (node (lf 1712209) (lf 96766955749396) (lf 1712209) (lf 1712209)) (lf 1080995317913796814)) (node (node (lf 221195) (lf 98965710602256) (lf 221195) (lf 221195)) (node (lf 11511025036863824265240) (lf 8855274923874838855732) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 974919) (lf 130857453863016) (lf 974919) (lf 974919)) (lf 1135041812513849524))) (node (node (node (lf 84122371432581) (lf 3326211) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318121824421) (lf 113259898847256) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111747289221) (lf 9372026965513663807564) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 127556503011396) (lf 7315693637) (lf 7315693637))) (node (node (lf 113810124955783) (lf 3359035) (lf 113810124955783) (lf 113810124955783)) (node (lf 62126769446957) (lf 131952670539816) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388872717) (lf 134149546344456) (lf 44535388872717) (lf 44535388872717)) (lf 16040943787)) (node (node (lf 117110136283269) (lf 3342703) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973625493) (lf 138550679928886) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843418129) (lf 9003074038853966594068) (lf 62127843418129) (lf 62127843418129)) (lf 13577312605488242360368)) (node (node (lf 1288046537603203086) (lf 7527172381168909221904) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 34638576115755) (lf 113261777895476) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288921) (lf 101166076067876) (lf 6510288921) (lf 6510288921)) (lf 8389615723)))) (node (node (node (node (lf 4630618117) (lf 1711436586065690716) (lf 4630618117) (lf 4630618117)) (node (lf 99517145063557) (lf 86871619387416) (lf 99517145063557) (lf 99517145063557)) (node (lf 69823350956091) (lf 123157516910646) (lf 69823350956091) (lf 69823350956091)) (node (lf 1663131) (lf 134151559610406) (lf 1663131) (lf 1663131))) (node (node (lf 5033517067) (lf 3293461) (lf 5033517067) (lf 5033517067)) (node (lf 1400875) (lf 100066161770526) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 138554572243056) (lf 40136939708425) (lf 40136939708425)) (lf 7449927719)) (node (node (lf 10035389090457605750796) (lf 3342667) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1080961228892078224) (lf 9298167911833444024360) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 130306960629957) (lf 8560036924712169029644) (lf 130306960629957) (lf 130306960629957)) (lf 132507057823917)) (node (node (lf 10671546503) (lf 3359103) (lf 10671546503) (lf 10671546503)) (node (lf 135802102669491) (lf 123158993305676) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085556881) (lf 101166881374256) (lf 123709085556881) (lf 123709085556881)) (lf 7852679219))) (node (node (node (lf 2617368583) (lf 17114816759) (lf 2617368583) (lf 2617368583)) (node (lf 127004935774343) (lf 7379472332187444281368) (lf 127004935774343) (lf 127004935774343)) (node (lf 140200551866527) (lf 139650460008506) (lf 140200551866527) (lf 140200551866527)) (node (lf 16980386013) (lf 114361021104176) (lf 16980386013) (lf 16980386013))) (node (node (lf 42334217707533) (lf 3490079) (lf 42334217707533) (lf 42334217707533)) (node (lf 24741897609229) (lf 6863008537417445982238) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 114358336749576) (lf 114912455598217) (lf 114912455598217)) (lf 13282160193960349040712)) (node (node (lf 936845489248256140) (lf 3359063) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 102816619585683) (lf 100067101294636) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858300559) (lf 1163278) (lf 114912858300559) (lf 114912858300559)) (lf 69826572574823)) (node (node (lf 119307280490633) (lf 8855148803294062952464) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953558581) (lf 138554572243056) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704738771141) (lf 1900648) (lf 134704738771141) (lf 134704738771141)) (lf 13724936101522781798452))) (node (node (node (lf 40133852274697) (lf 139654890127584) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999399) (lf 9297969744653746339864) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953526449) (lf 131954818023496) (lf 12953526449) (lf 12953526449)) (node (lf 1594336947366314084) (lf 8781505960878864318514) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 1171471) (lf 3162419) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 131951999451166) (lf 130303739076749) (lf 130303739076749)) (node (lf 12175328513094859710474) (lf 6789194527430081380360) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 7449976939)) (node (node (lf 3556974613) (lf 3539297) (lf 3556974613) (lf 3556974613)) (node (lf 31339638464533) (lf 131953475846196) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523155985) (lf 129752305074196) (lf 44535523155985) (lf 44535523155985)) (lf 1974385)) (node (node (lf 10671579275) (lf 112159850332176) (lf 10671579275) (lf 10671579275)) (node (lf 106115288719529) (lf 105565196386356) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777863) (lf 6789149506826970382372) (lf 1777863) (lf 1777863)) (lf 2023543))) (node (node (node (lf 110511187370117) (lf 3211529) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318121824393) (lf 9371954879332323426328) (lf 97318121824393) (lf 97318121824393)) (node (lf 1026932878649892996) (lf 116562057658446) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6778560549) (lf 129757942218856) (lf 6778560549) (lf 6778560549))) (node (node (lf 927828394321764490) (lf 3375425) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 62125695639569) (lf 8855247895680004816936) (lf 62125695639569) (lf 62125695639569)) (node (lf 100344237589254090412032012) (lf 78074720927756) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 68727060930667)) (node (node (lf 954862087049461892) (lf 3506547) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 828761849185206420) (lf 116560715481146) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 62128917192721) (lf 1343524) (lf 62128917192721) (lf 62128917192721)) (lf 132507192107185)) (node (node (lf 10551816850382935736334) (lf 7600977371862391160848) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 105015911276715) (lf 8855446060660679245876) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368537) (lf 114360215797796) (lf 14564368537) (lf 14564368537)) (lf 8523833403))))) (node (node (node (node (node (lf 1204357) (lf 17114816755) (lf 1204357) (lf 1204357)) (node (lf 104464276209814) (lf 8265069165716397735952) (lf 104464276209814) (lf 104464276209814)) (node (lf 102816351084699) (lf 138550545711156) (lf 102816351084699) (lf 102816351084699)) (node (lf 761931) (lf 8781505953182282924068) (lf 761931) (lf 761931))) (node (node (lf 110512261243017) (lf 3293453) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160357) (lf 139648178307096) (lf 128105521160357) (lf 128105521160357)) (node (lf 6912811079) (lf 9372026966613175435342) (lf 6912811079) (lf 6912811079)) (node (lf 16443613413) (lf 7674728344649111994430) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175854093) (lf 3522881) (lf 26939175854093) (lf 26939175854093)) (node (lf 97318390276241) (lf 9371765736944066543656) (lf 97318390276241) (lf 97318390276241)) (node (lf 130306155323595) (lf 101164465455116) (lf 130306155323595) (lf 130306155323595)) (lf 68726792429645)) (node (node (lf 1677910023) (lf 3252619) (lf 1677910023) (lf 1677910023)) (node (lf 1098979476296204436) (lf 139650460008506) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 114912858316945) (lf 129753378816036) (lf 114912858316945) (lf 114912858316945)) (lf 132507057856721))) (node (node (node (lf 11074084997) (lf 16980549869) (lf 11074084997) (lf 11074084997)) (node (lf 810742502202318980) (lf 86871619387416) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 69823216705591) (lf 109963645616186) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321741) (lf 107763548586026) (lf 6510321741) (lf 6510321741))) (node (node (lf 10403045515) (lf 3522841) (lf 10403045515) (lf 10403045515)) (node (lf 129205167038635) (lf 123155906297886) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485877828) (lf 6124949611188743929864) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15638257831)) (node (node (lf 114908697059469) (lf 3359055) (lf 114908697059469) (lf 114908697059469)) (node (lf 32439284441139) (lf 138549740404776) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707800064226900869260) (lf 8707655913298387664908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104127590573)) (node (node (lf 31337759285257) (lf 3506559) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802505322675) (lf 131955220676686) (lf 135802505322675) (lf 135802505322675)) (node (lf 132506252353681) (lf 129754184122416) (lf 132506252353681) (lf 132506252353681)) (lf 16846348531))) (node (node (node (lf 10134610055) (lf 1148555360443678910) (lf 10134610055) (lf 10134610055)) (node (lf 1035927981128999046) (lf 102264782405656) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1144019871287656606) (lf 131954281152576) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1843297) (lf 8781505959779352690736) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835723) (lf 3162407) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926672416781) (lf 102265185058846) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035209) (lf 90169080578056) (lf 128107132035209) (lf 128107132035209)) (lf 132506789404841)) (node (node (lf 10109040946669330530323) (lf 3440987) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 1089973376620331187) (lf 123156845821996) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 131405532717199) (lf 90169483231246) (lf 131405532717199) (lf 131405532717199)) (lf 140203907735783)) (node (node (lf 972878684850667668) (lf 7379454313390888255504) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 31339772715033) (lf 6863008549512073887796) (lf 31339772715033) (lf 31339772715033)) (node (lf 990910679573102740) (lf 129755123646526) (lf 990910679573102740) (lf 990910679573102740)) (lf 134706483601589))) (node (node (node (lf 79791760605869319544422404) (lf 3162371) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31338833158153) (lf 105563317338136) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953940565910847266820) (lf 8855365009061525962828) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1990887) (lf 129754720993336) (lf 1990887) (lf 1990887))) (node (node (lf 9961593089371192508422) (lf 3359031) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1062944631225090188) (lf 94569274638376) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1053955576194228362) (lf 7010591485112017682440) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 7181262891)) (node (node (lf 83418980840614172431630340) (lf 3178857) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11363716797751741530132) (lf 105565330604086) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 53331750412305) (lf 8560081965106489327636) (lf 53331750412305) (lf 53331750412305)) (lf 62129856913457)) (node (node (lf 156132396138508) (lf 139647641436176) (lf 156132396138508) (lf 156132396138508)) (node (lf 101716973658265) (lf 8265060178308352278580) (lf 101716973658265) (lf 101716973658265)) (node (lf 2023575) (lf 93469494558756) (lf 2023575) (lf 2023575)) (lf 16577880247)))) (node (node (node (node (lf 80273610948740) (lf 16846250171) (lf 80273610948740) (lf 80273610948740)) (node (lf 29140078370853) (lf 131951059927056) (lf 29140078370853) (lf 29140078370853)) (node (lf 1126004372998078618) (lf 105565330604086) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 614427) (lf 96768163708966) (lf 614427) (lf 614427))) (node (node (lf 7379454317793297612932) (lf 3326223) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128105521160329) (lf 8264898036627138740254) (lf 128105521160329) (lf 128105521160329)) (node (lf 15503794375) (lf 123159530176596) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 8781713142954398154832) (lf 16443547813) (lf 16443547813))) (node (node (lf 44533509398543) (lf 3260741) (lf 44533509398543) (lf 44533509398543)) (node (lf 132503030833297) (lf 109962437656616) (lf 132503030833297) (lf 132503030833297)) (node (lf 130305886871693) (lf 114358605185036) (lf 130305886871693) (lf 130305886871693)) (lf 139104396091627)) (node (node (lf 3691241495) (lf 3375485) (lf 3691241495) (lf 3691241495)) (node (lf 34638441930791) (lf 112163608428616) (lf 34638441930791) (lf 34638441930791)) (node (lf 132506252353743) (lf 101166210285606) (lf 132506252353743) (lf 132506252353743)) (lf 132507057660081))) (node (node (node (lf 13221601413) (lf 1139548161054703836) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682631049348) (lf 6715371531134182948888) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 106115691405471) (lf 9298086856935755857978) (lf 106115691405471) (lf 106115691405471)) (node (lf 8389369941) (lf 134151828045866) (lf 8389369941) (lf 8389369941))) (node (node (lf 13624500363) (lf 3473693) (lf 13624500363) (lf 13624500363)) (node (lf 128654404575370) (lf 6862999530218191224862) (lf 128654404575370) (lf 128654404575370)) (node (lf 114912455614661) (lf 78074452492296) (lf 114912455614661) (lf 114912455614661)) (lf 16577781927)) (node (node (lf 97316510998665) (lf 3211601) (lf 97316510998665) (lf 97316510998665)) (node (lf 11289920815357093109778) (lf 1409068) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1695823) (lf 114358605185036) (lf 1695823) (lf 1695823)) (lf 9298240007368016167084)) (node (node (lf 84628054252196339615170568) (lf 6715299469142098378768) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7010591510958326464662) (lf 1736788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8855446076609906933904) (lf 1507384) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2007157))) (node (node (node (lf 13356032135) (lf 17114734817) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174565) (lf 123155503644696) (lf 31338833174565) (lf 31338833174565)) (node (lf 1441187619047669808) (lf 8855355999663247949896) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 193520556802128) (lf 8781587024572645507120) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 112711552835717) (lf 3326247) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577771) (lf 112160789856286) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560226109437932765320) (lf 6567788562548890320904) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 128108474212521)) (node (node (lf 12013723795) (lf 3318163) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 102266661453876) (lf 1482805) (lf 1482805)) (node (lf 1071971074416656526) (lf 129751902421006) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 140203773452495)) (node (node (lf 1269787) (lf 7379472327789397770256) (lf 1269787) (lf 1269787)) (node (lf 35737953443865) (lf 7527109350565335220276) (lf 35737953443865) (lf 35737953443865)) (node (lf 729159) (lf 129756331606096) (lf 729159) (lf 729159)) (lf 134705544077493))) (node (node (node (lf 92919001325703) (lf 3285391) (lf 92919001325703) (lf 92919001325703)) (node (lf 57728186064937) (lf 112160387203096) (lf 57728186064937) (lf 57728186064937)) (node (lf 125908377215173) (lf 8855446073854818779212) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 129755123646526) (lf 7047258181) (lf 7047258181))) (node (node (lf 113809185431687) (lf 3178809) (lf 113809185431687) (lf 113809185431687)) (node (lf 26941055115281) (lf 102265856147496) (lf 26941055115281) (lf 26941055115281)) (node (lf 42336231399437) (lf 114358336749576) (lf 42336231399437) (lf 42336231399437)) (lf 15906726059)) (node (node (lf 99516071190661) (lf 3178861) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517816152213) (lf 123157516910646) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535388905489) (lf 104463537258516) (lf 44535388905489) (lf 44535388905489)) (lf 62129454063665)) (node (node (lf 1279072873453092876) (lf 7527091316375616405520) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 833265998702641304) (lf 9371864822732938641460) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 5973385289) (lf 8560081973902582349860) (lf 5973385289) (lf 5973385289)) (lf 1144050111280365750)))) (node (node (node (node (lf 2483101701) (lf 14020088513050675347548) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 139647641436176) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564735) (lf 113261912113206) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 8560118003799113007142) (lf 2056413) (lf 2056413))) (node (node (lf 2885787659) (lf 3457297) (lf 2885787659) (lf 2885787659)) (node (lf 8560118005452542083208) (lf 8855211861385427648542) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15503777927) (lf 138553498501216) (lf 15503777927) (lf 15503777927)) (lf 7449944167)) (node (node (lf 44533509398537) (lf 3408201) (lf 44533509398537) (lf 44533509398537)) (node (lf 132504104607889) (lf 113260972589096) (lf 132504104607889) (lf 132504104607889)) (node (lf 130306960662733) (lf 134149814779916) (lf 130306960662733) (lf 130306960662733)) (lf 130307900154029)) (node (node (lf 12282175639) (lf 3473789) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730989123407757334) (lf 1638472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178579145) (lf 127554489745446) (lf 132505178579145) (lf 132505178579145)) (lf 8892402629997261095088))) (node (node (node (lf 7231862348606289805445) (lf 1720444884832075838) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144912192706764806) (lf 9297915701458217795608) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 140200686117023) (lf 131953878499386) (lf 140200686117023) (lf 140200686117023)) (node (lf 1024093) (lf 8560118009296671146032) (lf 1024093) (lf 1024093))) (node (node (lf 1140957189) (lf 3408159) (lf 1140957189) (lf 1140957189)) (node (lf 26941055131685) (lf 8855247890182446678046) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 101164197019656) (lf 128106595147913) (lf 128106595147913)) (lf 62129454243913)) (node (node (lf 792713258540826760) (lf 3473749) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 102816485367955) (lf 98967589650476) (lf 102816485367955) (lf 102816485367955)) (node (lf 12322920481182758551566) (lf 8781713105571002810380) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 9298240007367613317292)) (node (node (lf 101715094462613) (lf 83572547584016) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 138553498501216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308438262711230532) (lf 1556542) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 68727329300533))) (node (node (node (lf 22541666164743) (lf 16980517057) (lf 22541666164743) (lf 22541666164743)) (node (lf 26940786663433) (lf 139648178307096) (lf 26940786663433) (lf 26940786663433)) (node (lf 175926222979120) (lf 113263120072776) (lf 175926222979120) (lf 175926222979120)) (node (lf 123709823844560) (lf 101167015591986) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 918828891648401546) (lf 3309867) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97318390243469) (lf 8855446048566051340318) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 8560036922513145774088) (lf 1663051) (lf 1663051)) (lf 1049465172316979368)) (node (node (lf 1677893651) (lf 3473761) (lf 1677893651) (lf 1677893651)) (node (lf 29140480991253) (lf 113261777895476) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523156041) (lf 101165002326036) (lf 44535523156041) (lf 44535523156041)) (lf 1144046262788374734)) (node (node (lf 483355) (lf 100065222246416) (lf 483355) (lf 483355)) (node (lf 106115288719541) (lf 102266661453876) (lf 106115288719541) (lf 106115288719541)) (node (lf 581655) (lf 134155988795496) (lf 581655) (lf 581655)) (lf 1103514964915290292))) (node (node (node (lf 92918464454789) (lf 3350935) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168335525) (lf 116558433779736) (lf 101716168335525) (lf 101716168335525)) (node (lf 125908377182341) (lf 138552156323916) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693605) (lf 127557308317776) (lf 7315693605) (lf 7315693605))) (node (node (lf 711647915559436422) (lf 3391803) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 62125695672337) (lf 1376296) (lf 62125695672337) (lf 62125695672337)) (node (lf 59928820162573) (lf 7674701293364533772296) (lf 59928820162573) (lf 59928820162573)) (lf 16846250155)) (node (node (lf 810731505810817156) (lf 3408241) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025317) (lf 105565599039546) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192777) (lf 91270471270436) (lf 62128917192777) (lf 62128917192777)) (lf 132507192107241)) (node (node (lf 1288063580369010710) (lf 8265042144118633463824) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 11585104751532957909018) (lf 9298086853637220974644) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 5973286937) (lf 8560118002699601379364) (lf 5973286937) (lf 5973286937)) (lf 8389615675)))) (node (node (node (node (lf 4630683653) (lf 1711436585663037532) (lf 4630683653) (lf 4630683653)) (node (lf 125906229469349) (lf 6715326495137909162008) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356211743) (lf 9371954895824997842998) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056347) (lf 8560226090190170095654) (lf 2056347) (lf 2056347))) (node (node (lf 9597722763) (lf 3375385) (lf 9597722763) (lf 9597722763)) (node (lf 1342104577746755594) (lf 102265185058846) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 57729796874309) (lf 139654083887216) (lf 57729796874309) (lf 57729796874309)) (lf 6912794663)) (node (node (lf 10035389090457605750792) (lf 3375437) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1080969475564863632) (lf 9371954888128416448552) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 130305886822541) (lf 93467883945996) (lf 130305886822541) (lf 130305886822541)) (lf 139104396091597)) (node (node (lf 12282224791) (lf 3383707) (lf 12282224791) (lf 12282224791)) (node (lf 101717107859607) (lf 131955086458956) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178579089) (lf 1441840) (lf 132505178579089) (lf 132505178579089)) (lf 13651140118578579005490))) (node (node (node (lf 9597689991) (lf 17114816751) (lf 9597689991) (lf 9597689991)) (node (lf 127005875298439) (lf 8855211858086892765208) (lf 127005875298439) (lf 127005875298439)) (node (lf 140200551833759) (lf 109964048269376) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832804045) (lf 127555160834096) (lf 14832804045) (lf 14832804045))) (node (node (lf 5167751181) (lf 3522847) (lf 5167751181) (lf 5167751181)) (node (lf 59926403964965) (lf 8264961087021922041886) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906181) (lf 127552476479496) (lf 128107668906181) (lf 128107668906181)) (lf 13282160193960349040680)) (node (node (lf 936845489248256136) (lf 3424599) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 133603213631667) (lf 102266124582956) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405666967751) (lf 114358739402766) (lf 131405666967751) (lf 131405666967751)) (lf 69826572574799)) (node (node (lf 119309428007061) (lf 86871082516496) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772813353) (lf 139654083887216) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704738771093) (lf 1933420) (lf 134704738771093) (lf 134704738771093)) (lf 13724904574675183108148))) (node (node (node (lf 40134926016521) (lf 139654890127552) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241161) (lf 100065759117336) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115624272048) (lf 9372026963314640552008) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892581) (lf 104465953177656) (lf 1892581) (lf 1892581))) (node (node (lf 17043571204107) (lf 3195187) (lf 17043571204107) (lf 17043571204107)) (node (lf 792728653582860428) (lf 9298239963929923944478) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893214411) (lf 96766150443016) (lf 13893214411) (lf 13893214411)) (lf 7315742795)) (node (node (lf 5704458261) (lf 3162467) (lf 5704458261) (lf 5704458261)) (node (lf 64325255864357) (lf 1474612) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412361) (lf 134150351650836) (lf 53331750412361) (lf 53331750412361)) (lf 62129856946281)) (node (node (lf 12550660251) (lf 123154966773776) (lf 12550660251) (lf 12550660251)) (node (lf 106115288719513) (lf 7527172400960118521908) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023641) (lf 91270471270436) (lf 2023641) (lf 2023641)) (lf 8523800691))) (node (node (node (lf 110512261111941) (lf 3293449) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716705222821) (lf 131951596797976) (lf 101716705222821) (lf 101716705222821)) (node (lf 1026937276696404100) (lf 8855446074954330406990) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15906709733) (lf 130857453863016) (lf 15906709733) (lf 15906709733))) (node (node (lf 927828394321764486) (lf 3408193) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 62126769446929) (lf 98967321215016) (lf 62126769446929) (lf 62126769446929)) (node (lf 100344827939109294114947084) (lf 81373255860236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68726792478797)) (node (node (lf 954862087250813060) (lf 3178869) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1098979476296319140) (lf 123157785346106) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 101553901283135817486237712) (lf 104464611000356) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16175194345)) (node (node (lf 87421577519247) (lf 8265060158517142978576) (lf 87421577519247) (lf 87421577519247)) (node (lf 105015911276699) (lf 123157382692916) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272265) (lf 127554355527716) (lf 15101272265) (lf 15101272265)) (lf 17114833147))))))
set_option maxRecDepth 524288 in
private def p37595 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4002049c4910bd1024604880030125411e2e9864ca08b0174254504382be3f9a81ec389084a40f2820c331081540fe3fb881aa07b0d3c1a3903b864e396281cc331081d40de3a287470cd540d64cf8950a06710cc818c19f040d40be3268951133e40b645a899d1fd13fae31b8feaa057077407482049fdf17c47f750299d4e409e2288959204b256c482502392a240864cf899ca03f0cc41d9501d820a07a280dc7e3084220d280cc1df1d62103c0cc819f0691405e3f1842b1069405621c819f1d613fae2118feaa02717d43265011906a403e4ce899f11fa1142806c6291fa63fcc4c885d11326254c326500b83b21fdc0c78327084a0fdc47b8993116e07da804c7e308423fca803c48d09a5401676b881aa007264c4c85001883607640fb4fff932a24d42dd4ffd92a63a9a7fdc93912b6266440d4933895a24cc4c989169ff33b5c7534935931224d27fbc6310bda3fd62dd86c51d4d3fce3f98fd3106a3fc64c8899313413fbe2dd81ad1fdb24cc4c988a09fd71fcc7e98991132622dc4d08fe99da207da7f3c5bb126a262445681ea9daf3b5c4c84fe5832e071a7f1c7af10353f864ad88bc9fbf3b640f548ab932622aa7eec41f1d5a3f6e2288fd9916a3f5e4cf88fc9fab065c3f583b29fa71fcc40d4fd183a23ab47e7c1eb1f9b22d47e5c99f11513f260c98eb09f8f07741034fc58042084a7e1c63f08d6171a7e0c4e51d993efe0518f149f7b1ac435785e89f771bd43a94f7d8d623df27dcc3eb07423e762f486b11f393ede334815106953ed63328fb3808609127d8c02b01b122964ad88a49f5f028c0684fad8d021b527d5c6ef01460b541584f778d4e3dda06dc0ad0c41035e06b800501b53ea637782ac9f4f00241224fa58d1a1f4a7d1c14d06e63c727d0c78308b60c827cfc6390b913e7602782449f3702a41574f9986da3e5e3d283489223253c4884f95918e23027c9c0d91f23143c29086209f1f05347c6c02b02ed3e2e05182aa9f131a8c335470b8ebe1c2a7b2c75f1ec93e1e248800e9f0b16d42334f83829a05f2385c6dd0e153e062fd85e89eff19fc36a4f7d809e091a774c0331dd13dee374872e9ef3078c0f0800e9eef01241244f75829a05da7b9c6e105413dc6334875290cf219c00042338d3a08ca7b7c1e1081d3db6345872e930326044c689689ed7147c2404f698bf617227b3c51d0a16188246ec98b11b9229e0d8887990f2229a470c8e1130e23527b2c6dd0d2e1c2c32e896f1316257a7b1c04f0bd13d86487898592e626127afc6ad048921be487886f130a1efa7aec04904893d6e05487589e3f1c344b7886990d23c7a463c98b118d3d6601a869104593d5e35086d492cb25bc38648778cba21dc4b24f55805a08ba7a9c2b51e293d460188f4f8d1e08ba7a6c04b0a921aac24c4f4b8e5a3d2637586ed0c413d1e37487529e8b19ac007823f0cd6003c3f68f4383420eda7a0c497001d3cfe00682a506953cf61a5800d05613cee0168f398d1608ba79bc68f0f4a08bc00383489e6b1e943e94f339192234e4c688d29e6309d4797822b1e47197c3308f229e5f000c00282451e5b19941574f2b855a0aac330800504552cb637782ae91a32cb41898ae6910723444414f29806a1a4423e4f27806a1a4423f489d8dde0ac2439c869118e08ca0b3c16710e62272468c98b11a1237e4c688de9e4b028c1574f23848a0024157452d8bc20eda293c52d0c2a149a790c4e30a51221e4a788869e3f23441504f1d8f4a0d2a78dc0350d2208aa78cc6f9015e0ac24b0c14d069521b643689610cb93c5e0548f158dea0aba39bc6390bf2195a399c7330cc21cda789c8911e23267c45a4f0f8d423ada07fc6830da503f607e800901fd3c3656e8a0f01c6320a785c7a506e21f5a784c03b0d3208d2574cae90d762d0a783c29905221a143694f05815e1882781c7a50d021f42780c0a91dff1bbc1594efd8d5a1ba43ad4ef79dee2b2a77dc5ff0b46195a77cc68d08fd3bde54886bb15b91b6e3c886d98db6197c36c4ef58bf217a2665c259049a332a25fc0a3059a0342258c4bf096217a2779c6f50ea93bc637b82ae9ddf104c776c80f101a19aa775ceb9041a13560ee800e899f13542ee84ce9dd3170c34684809dcf1bcc37886209dcb180c0e44ee38c06072a362c9530d87264c49946598d8a19643614ee183ba02c276fc935131222b276ec62b03d23b6e3258ed991563b5e4c989529dab17a441e86209da70f9c0b981c89da3176441a4ecf891a137c2c0854c8aa3162424685509d9b12342c4854c9d9720144174ec989be148a763c3e915213b166668cdd04ba33823acc6f505651d5e3ac86650ead3b0e0d88ec1916a267c44f4ebf906a3af645e895b134d24be0eb83f6839b1be431041c3839a17840e1440d921a2634497440b881a187c2054ebb800a0aba75cc19903b6083275bc6810da53ad638987250cd53ace17f857501760472756c1d11d591c5638a87270cd53ac60ef82069d5f0ef420c832707290d9e19383669d5b107c7514eab8eca1d8473e4ea9838a071c04083ea9d4f17b4312864c9d4b3a9c7528c0f07822f72753ca6714be0ef452d4ea587960f145e64ea3831e07da750c6270ae613f274fc57d1d3b17d43284e9b8bea192274cc0a1014a188274bc6611d2b00c41174e93829a0d22748c02b01a5) (ReplayFast.packedGroup 6 0x2212784c15520bd3b4e1e391709997009401485c6933f06844c9c0450bd126360aa85ca931700c42e549898336003a4c3c4fb0a66249c48f497d8bfa45724bdc3cb223525d61f9903c92e718c47f34971833e42224b6c6371f95258e318904292bf18dc847495b8cfa3f124a7c6371fa51c2e336870a929b095c665494b84be3c22484c5fd1da523e648488f8927f256c49f48b192b622c2435c98710d524364c6890c924726344b8492192f6248a44bc97b112d226e4c4889a91cb2624472491b9326246a48ec993124123ee4cf891c828f267c0a348f5933e23d243ac8fb10e9252647d8974928f23ec4b6491391f6244a26ec94f09b922364a7888c90ff253c43f48f392e623ca32ec98b0cb9219e4c588669113262c444479f92fa1e7a32ec95f0cb925164b1865c8c27253430949439292184a4a0c9470c2524fe4a58612923b250c309491b928a184a2edc9410bb5226e49f85da89bb246c26e4875923a13720a3c89b028d000643a800090d721ac00050d38ffa0764869518187fa0ab433482ab001a0d2a82ec5fb0c7e41728bfc193040d438e32090e2a267180c8994f0b8d1e3c2a79bc3711e6d45f63568ef2a2f7028474851578bfe455a867c439219d40963f290249e630b2c7985179832207128bbc48f0bd145d60fa91738c1e14d28b8c18922df17d40d890751d3545b626f8528914f229c4ae516b804602228b4c43f2061459e2cc84cca2cb199c36a50e38f92438a8b1c48d0bd1458612b8e1486c70d841b18df4a2bf23dc45b515d838e072c0b590aea2b710e40cf83b2a2b31bec2934fff8f723ffa8abc63b0b2a195a8aac637209d452e3dc914aa2a707448435151933224964ad89249fff18dc7ff514f927226627ffc81b02ca3ffa8a6c0e901da003a8a5c6371fcd45260c99094a28f1794269504da09a06a28a2c3db02e642ea8a1c18503ed4506318815f209d44fe0aa81a89faf05542e4444f9fae113a89ec803100219aa89dc6190c3e20ba48cc989123144e60af904f1dbe16e289bd075035144d64ae904f1167242445951338326020c0e2499d933e267441a48e191c20cb2898c7fd084e1f8c41a512f8c5644b63fe912b83ae10a4817d02f0ba6174475f51298ffa109c84b51278176343a892c1db09a94186246858d20c143862fe90e0a247249c48a51218196003a88fc0bb03d944762e2905d08de1cc288dc15d21d2115a7f7c15f1fdd446645588fea22f23f422948959232262444a5115890a12aa889c8270a4d3f9e0b28fe6a22300c40bc510f82ca07aa886c35b03d521c6000894f10e1439621d90e4a21718ac0e8907ca1c31f34870510987921142883c1e31e2944160c281aca1531904854510389c61882880c0830b4a04fa87fc15503d543f62158ea2a1f705542dd50f9838607140cb83eaa1ef055487ac0b303d143ce3018083028204fc04f80d9005e00ac26690f18bca0712877c8ab112524e64ad89389133242444c50ed91462252493c99f124d40e64029038947b016c02f8a3c8367008c06841a98366174c0d450eb8c2218240f550e9835a439e451890092f325ec4bc50e586624362871c46f0b893da632087cd1ed1426e3f5909b20c5428e2f890a2a1c3190484950dd832608140e581c701d24372762ce1304e63b1286fc049048143760b490ae92b325644ad890508ad436e0af81eaa1b30f6c7ea4fd9883606142288fd92001435e80188fea1ab18dc0ae908f209606b284dc80b0876077c84d90cea1a710a475f50d182ea05b400750cf833e43360ef820ca197075c84750c98bca178c1d950c78c8220ba862c4df0c41430e0b5800ea1830e1c1cc8384a13f18a43f9909e87630c7422f43af875e179c1d850bf9162256c4cc50bd8c62057c0c28fee9d7f3afc0fb50bb832e42e62fe81c6a16f185c30c840ea16b3f5c22950318c3240c2859c43b203d42c60418ee2a15f01d4034800e91d323a447bc99311ed239e4cf88e6927b267c49e85daa15b1f943f4866aa157184480b50a98bfa1722483c909120d429e4d2892b92f624aa852c05d0361428e0af81aca10f10ac84350a187ca070a84fc835213b408c326509b9e2e104284cc41908a1425e193892ea12b10f4758509382e61722324c5f30aee1922848ce99001d423e0ae81eaa11b01740d5502d8d0a08a27e5c1d10fe610a40f58fcb2059422e7e5899ca11310cc844803f0415422621990331f8e076c00750878fe641ce8398ea2a10b17cc2bc864aa107179c840c42f1d6141fe4cf899d2035411e3159012916b23f4482899f12b622d44ac904703ed41f6809818512ba07dc45fc909117d41ee6d78dc306be35f283cc63b0b3a195a475c98911d541de31585f5202606b483ac9551147262445150739d7a405a7edcfdb03ed26464c98991103941c63f9900ea0df23f4482899f12b622d44ac81f70c161932807c421201e406a7ebcfd71339260e4c38982a0a718ac829506d831210948365035a06a22d2836c5f503b241ae76081f6a0d315043aa50679012201c3355065801a0362812c8070f5922f645e902508a5418e405843d108d4186078854ca0bf18fc2e4505d88d6171282dc67f0e5d41660598136a0af256c4ac5055829a0d12829c5f520a3409c326504f83ae07aa826c1eb209722ac4504fcf83a206147e781f69d833b040d65049830a)) (q (ReplayFast.packedGroup 6 0x3b060af85f103a23b0297eca5b14ee059442c87d5150a1ee46b95129a25223dc4d09130a5f7168c04285ff09a53fbe31881891fdd4be60e89142a5ef1c043fb881ca5eb19a43984e59864e109472c5299a53207f2979c3e907c605ea49fc93f13313b060c78ec11d453fee7fd85baa5e3202442352ef8e122072780c2df1e020ba2976c6d10b4a133a975c72105d14b9697292ed25d63882976c2b70586347a975c2bd1a414b966f592e51bcd4ba615b82c51c594b9e15f8e40a5cb0ae468c52e38292068a970cb7317061094555506b830a41aa96fc03309014b76304864ca5b7063c0c48a26898b131425a85e8a5b31a9435185e8926715b44994c8f94ee17d464752d7923a13fa965d2cb1b854ac6958864aa5ab1a2c16e822e835b06240d652d388c616e28a7d14f1fa54b462078ef108154b3e3848e84a59b0614560429f81360a7a965cdab06b235f2964c2d516594b1e01582e8a58b0c1417452c3854e19aa474c5e1040d236619384270fc644a4474839491a7234c46c52c18312428a95fc1d70c6e07b267dccfb195e044469d52bd891a162c26952bb8afa193a925c62b24954ae604383e1032e3b8a948d29109954ade1e090d4a56b057483b496f8dc219cc78f48698e1a0c944b7886907f54a5e0ae92969d931c7c76452b3885a0cc485b52b1933a25427fec05b035105fe4558ffc82f705fc003817a918715cc05d8edc90e3057c83b421390e2230c10952af8d4e0922956c8ab22a94aae2cf813aa307461480188b6a03b0014045493b830a07442f8815f0c62460c2dd893112763c44459901d03e94aa647d88a8a15742ac45452a782ba4a961e090768e7721c439d4001817602d4232891300014a8e01680d0a54302a400751c9886647224a2c7f31ffd1cee39d8944a20f0cc440592830fd6102c88388469edb1bbc7b6529f82be18c40e88fdf208d4a768aa929b9db2411a94cd1e10a714a5e1e081aca52b472c4a852938b0a153a5a0c5730af22d02948c02909014a3e34787d0a51b257444c811ea51718943255289a06a3a9a75ecebd10714a1e3dc903ea1573c4490c501f884a07644a88f111d453f8637c80af055d23b62f085df085a407a475c8ed11d63f844d190aaa073077c81c5111866240e41c0837f02964442942c7fd205d1b3e36486cf0cd54a0e19892819016103a90ac0e3242a14da93fc0e303e9481e0ec9206a4fb016c76948c5922623123a6c74f0e9a19aa93dc68908f903ce0ee80f3040943f60e890fca4f3249c29a52138e7e1fcc8109213106e037420b820aa4ef07440fb5275893217a28c7c18f231d49ce3ea92718f7205946b9526f88c214aa90ed21d03e949b63408eb724d7199c3e952698da2168426948f987ee23e44cd526789c614aa932d24b24c73b643265261a0ae193292fc7a30fa549760ca808c8e331c7c38c847ca4b7027c06852599016211a92bc19703954956246854aa4a740ac4be525180de06540e2524f92a6466645590032331493630684fea49707440f552499332491e82b864ea48b136447d524390ce25ba920c5e7038d48fe242915ca47b03bc007523b88fe1a242944ec98b0a3b224b2c65d12c948e636f88faa46f40d432552358102070a919c081039548c629c810b0ee948be19f87aca45b17742f281c8a4571f8c8cd487590ea0002914c4df0aa5489e3488480a44b37346ca82531b053c0e1be8f03070d488e2f381caa44324ac4ab521f8326072a90ec5d70a69486e2ac915ca43310940ec8ea2a42f1cfc29c85370bae485630781f4a427408449387f30e7e20cc2ea8538a4231ba4398520f80860a4a906c8ab03d1482e21f8206a41324ac4d288389267118c31689330b71481e2149142a40b00bc23e52038f563a4a900c533214e20ca8ffc58b236d460e8c185baa3fb246425451fb8c5e05843dc85baa3f3067c3f5843f076547de23081550b8d47d62eb81b0a3e7186c29551f184761fb435951ef8052022a8f6c7eb087e211a8f5c4ff23d32484457518f83b2463a8f3c03f0115479604591e3801605da8f0c92b1175024e0238092a3bf44f431050fb8f5e43ea8eec7f31065476e01480230a4d4766291802f08fd475e30784fca3ab00ac06851d38fce0cd43d651d18c1a20ca8e7c6111069473674c80d4a3973c4481090aba15643f28e4c1df0662433c8e3c40f0816203c7cd51c5924625a28e1c025011547060068176a37f1a0475b91bd8cce1f428cac19b232946ee2eb84a89faf1ebc7eb51b99dce151c27351b7891a15328dac7ff10c546ce2718524a363121429a51af805211ea8d6c6870e5d46ae04f80d8931306844c44fc181d63f02889d05d08d6444a8d4c18503a207d2362c6c50b6d469e315864d03a246964a88f1103e9468e7e681f4a343037429b519f829608128cec199001d466e3f98834a33343ac40d51978e021dca4cac995103546561998152a3271a3423e519189be152a3edc0dd090a14e23eac7db0cc61f528c7c7fd084a3afa8c6c64b0d8a16ea8c5c19902a546264388944a30f1a0c23e51858c6e40fa8c1cfed03553d0e11c8f4291b7028c06c487790ee236a8b8c0350d2208ba8aec4d90a65446e1b7827b0769423e455895ea1130cc41d750438b8a17240ba847ca07b00cc23e4885910a03027f3c4df0a993f2e28386209f8b1cfc299488590d6) (q (ReplayFast.packedGroup 6 0x17640fb47878f0e04c466193aa8807100c3105455a7620b82a29c7eb219551464028620a89f24844ab544d8106180c266544b998633846f782511c255126312937b2515432e0cb85e89d3b3a7476c90caa88f067c1db5445842e0c1414d5443875e08e411d8f791dda103aa20c21706fd50fe07584e50a99465e2ba9196a87b18e42e3543b800605da4b1c5f112c5207e17b943890332064304881ea8731c0c3b95437884a442a811d047204644c29fac1d127e940d6327903503f150d6304861120f950ce1c3868728630df43d287d09ed700bc3448f6aa85f000ca16c005020150ae1b7840ea8530abc20952c981464b22a13c2af08215096342822aa72700b49c954238cc208aaa10c685283f00b4115541d80a2003aa0dc6a70485506613282c315cd505e3428289282b009c11544478662111aa09c6650e610c0e15c8302a8231a9ca07c7851efd3b061e38ec0a81b010c123540b8e7e2eaaa04c6ad0485501e1b4840e954b1cfc5525405884610ac5b3540388462a7aa00c02501194ffe353866aa7fb010c12053fb882611229fccafb27d31cfc578518f8fc6463a7cacf9527d14fde31585f316714fd63f9902ea7e708fc1da53f1888a0eca895c6370fee44aa9f1c03b27c54fbe13e80431ebd0cae1fa838b06554fb601d8236a7d71d9c34b86c0a7d300f49f153e7861a21729f2c3db03954f8e34e82348e2f1c5c33540f9813e03e29f0c7810ead4f7e0e8862b03d12c562b3857d16294a2e2f6928aa7bb1f8c2f6909ea7b720bc43049478d82233e4a388ce9c0b1ab47ae4cf986ba380a664ccc904d2099c67c4cc99c0a09cc66452e3836a4b8a9ecc37f0b860df29ebc68b05a64ebc42b8734a0d31bbc1678f9a8607025c181477b8dd21ab43bd906891a712f479443038dca0c0c46982a0a0ef05741e69076a7ab180483c53d38c02071a9e8c5f318b94d66011812326b1315662a8c4f0abe319a625c57118954f3e2ad85611899312e2b28577189531562ac856b18a94f36374872ca797152c2a9812b0b611d263a484930a954f2631f84df0b0a1c6c2398522a3bf190c8ef53c789061ce42a953c58be6157c32553c38296029c007534d8be64d329e0c5f30ca13d963368f64a77f012494a53bd96d644c45bd53bb833e10cc10553b98aca1cfc9dc88330ba2175432592210a654ee64d289a71256415c29985cf0c954ede39f8fc50fc648229dac5fd00ea05c40e250518c5641429d9cd211bd60b2472053b1855a0acc05182e8898700a434184c308f94ebe377868b05a61cc29d6cdd91b521db46ea537585a200b406c4ccd85660b7a662c97912ad330e662826504b209c46614cc5998a09ac1298ccc998b4dd466253ab9c5637fc15b8e3ea75337fc69882c31c7d4e9e4f080bb173d2d2665f8d9704a23612574cae916914e96012808ea74737f415e8d2ea7430e1c0a6834ca7174e849c58d1f057e34629c5c2c127154e866998e01057a38b29cfc125026615329cec005001a05e29cdc003001605e29ccc25304b237aa9cbc7771efd34ae7378e25058234aa9cac1e50c414e4e345822aa31b17b48c65391913225729c7c0bb02414e36347822893df02fc05c89eea7170b246f35389805a089a9c3ca7707dd4e169a783eea70702e44f9538197ae4dfe2128a9aa6fb3a648ea537b9db207b27efcfdf0c994de637a82aca6ef01ec037800ea6eb097c6ed5373a536432a9b8c281044d4dbe5ff8c33064e30729b6c00d02f94dae74c933701a14da62e2817ca6cf03c43aa53658d1608a29b1c02b02f907c631a80bf03dd079e0f3860b03e14d8635187eea38f077c8e352bd8a6e181c32546d18da24af29afc6270c954d764108620a6b710dc8a65359813e034a9abc0a301a54d5601885cc91d3186447485caa6a700c401a85c6a6a319843aa529584921fa4356884696734a543264b3396721c0c3808b3296732fb43828b38a5af4b5c4a9534f87c62d7a9a6c6290c95483645b80bb0c6a48329a5c9a512563f129a4c5f90c724cfc3d28e932681471e8e38208a68f1e949a2c6870fa54d0e2fc8639267b171499e85c8a6831f4c34685c6a67f17242e2814d267b00cc0bb50fd8c2e18642084ebd88563af487e533b8b4a1b4426953398b5e16b47e1c5fb1f85348e2ba80bb1a454cde015802f0b8d4536990914ca4071044901840aa29b453426ad321041608240ce84d4a66b01dc035800ea5ab00b496a52fd813e03ea53bc3e914ee0f8c97e8a42a6671ff495853318c36148a997c42f03be103a996c1df04114cae2f085e509a14bf61f1932b25fa29dc5ad532b94ee0f8c1ee8bcd03122fec1dd8870a5134a247515329892a03bc2a653278cd21f5a976c08525d94c966d58d5906ae35f2991c7e3213d457e8af83f6a643076c0cc8206a63f1ee47fb4ff58c4a3fd298ec8c508c94c6e2d28140a317076c8c55319885e082298bc19921014bce0c292b494ef4bcc1f48a771ab14c56395852a800302dc000531390fe25aa988c18925694c3e0ed8620a61b062483b530b8046034a984c55909b214da934c5ff24d14c1e402840ea60307841a452cd83124b3253bc15d02ca29da97ed2f307d20f8c97e885926022fec0ae8d58a6031f549808b5f260b1ee45e053038f560d22980c15f1abd46760ce919c9f8b15b426c84851f894bfe61087b91799) (ReplayFast.packedGroup 6 0x56ae7bc8620ab5311cca2551fda3fa2552ad3c09f02815696314864cab17562c43255a385ea50e2ad0c95112a622ac80181ed0c6623ecacfc4f110393e962e38fa50b9156761328dbcab37112c43255998c66207430684faab2f42fc0f6559592f2265aac9d11908ad564617d8456a3d702ec8f5911eab1f057c521558d8e965622abbc4d92aed560610b82e8aa9756043104937926224dc81089212a9620d2368c0870da145de3f6917681ab0b4406a51cd856a4732ac5c8610f0256263f5843b24b111e63448478ab0f065c1f081c8a6370c3c98d5585891a1634a515583832e021c1f08ee4aae30f8491a52ef8c664bba2c4c48d0b1217fc94884cb0d1a55c441755739e5255cc23e558190163c14208957f8df2139aabec2ff08ad55ee7768620aaf30cc4a2052f788364bda280d1510a0155de2ae85349f3f17e47cf55758bfe12342c484ccaae71a2417052918b1212342ff9291200d55c6344867f09953c4e789811caadf1644994556d88c21ebca254ffb8b221cda0b0c1611ff555ae3d783bb070155a633f86d28c5b136431648df9192237c19744478826111c20855678fd2211aab2c7c90b91558e24b86b2aa33546443d49439256250aab0c1410a8204daaafc18500c206c2aaec02d29c949ae32f926a91f323e481f555b8f160502aacc24909261ab42a955578d5a0a62aaacfbd048d542632f9508aaa74b643694f7785223ddc14d5551a64e20baaa7c5530f021532aa6c09f2a91552e30684fcaa9300fc07b5547876e0ebc3f3834aa637020c98d5545a04220e2913c035244d550e33086650da955061ba953f806208b2475c8eb08560e52263c4c70db154f60188f38aa77085c1c353a1a7420dfaa9cc09f01ed54de3308663102154d63f687e70e2901ce9078073053554ce96c8f7eaa630904121804d1f7954be9b084c4aa5b091402683b2aa5712f4665847caa53201422c840ea5eb02bc1594c3589223e0260fc66325e9302e6058429084a307a605cc350856302aa93c5df0bc20ed2a92c29b05221a9c75b552388be10c442e5521842e4b12a8fc45f086a21728c3c4bb230d54760a6836b0691546e0a6840eaa33231c11855178cfe5424a0755158a7a1882a89c68b045954463758846aa1f1bbc396550d8d0249ac36a550b8cfe1b4ca84c6650e59541e2ef85e10765536e2f085df29b60ed2a82c7a31021540e33086690fa554060718534a9ff00fc0444d5d9aba36d2736c6610cd21f4216bc68f05ae507a6fcce6d1bf209ac6754d5d9aba069c66054fd85b21ccaa7dc217165d53e6a7c82e0a9870a4ca61829aa9f319849d854f7a9de537aa7ac2db0e6553ce3d294c4a9e31a1c34485cca9df198c334872ca47b0a94a6d40d581460352075c0eb247953b61528410a9d7175c29d54e98df60b92a73cf59099d5396347822ca9c72ee42148b7ea9c3164c2a754df8d0e1f42a6ec48d1f01536e11c800ea9b3112422f520fa41e0a6aa6bced7207d35b63ea8d6c8a5b177c29654d5a88a085c907d20f0115534e1f1845ea9a3197c12454cf81e20822a66cf6b099d532e246943ea993008c22f83b7025e09f4a63c04301191b162b584630d8a192aa62c68f0fa54f362a78553091a16c2978d3cd25e21cb2782c80b1e0a1042a61c04304914c9e3309326a23b20bc2fd911ca983332c0e252f78c664bdc86bd0d708a552fe001800501ed401e2ff8589200d52f617d82f515cd52ee40e924d8c124932a5cc34b077152de3808818a96b0ac4330822ea9671c143b954b18186032400751798bfa05ac8bc54af9efe19fca0954ad866e52aa36bc6610cca1b5aa55c19102a549062ef9240a953065402854a79c7639142da8d64a1e3177487854a589220142a51c4d3099a1a0c24054a1807e008c046549f8c0607140e3808707d5281e2ba85710ab6281aa4ec9a111ee0fda316c62d1235526e0b99496a7cb065c9f25499832e02041f081caa92f0f9c91a5495870e0df43d2834ca927065403881c4a923021c1f381c2a36f16348db548f8fd61f941a4548d8bfe162432b548b841608242f086190cad52262ee8656a90f164432b85dd0bc2153430e8204a5a718b496954858c562ce2a41c63325ed447e31a911ea52f062494b49338bde24caa22c3e3288931566258c54a79f15949e754818d023d5a8c6c62523194f5e37793d6a8ff06641024cf986c233e2973c2b725cd4a0e21d92829fd707447f5547d8fe6406a9cbc6a1272d4b8e02092e2a6eb028c9ba5371804e4dc2a3dc0a9055523b61eb88eca417067c9055039887240e28fdc5f123f51ea63d486690cce1d543d58846a8f3064c840543d8bf250f27a8c37b1ea1438e2fd90e2a8ef0ce48125475864a0fec14e82e4a8e70f7c0cb93d2a4cb0594932502f8fe6108c8175471917a07e2a21c331043e0874a21546f8fee076447d51b98c4202ac8dc50b38fd642ca484c197010e2422a27c045096612624c3c4d9130d50c6a1883868a0715cc281944f251551b68a586111ffd51ae0ef880528d3190c310546783be0812a32c1930396518e81590aea4cb18942f69264a8c31ff49dc545f9cce34a427c8e60a8bb154c2d44ffb8f723feaa2dc3e508bd512e2fc86390b894a6639f842b2531330e140822a929b330ca25894d1bc6098c66b5459a6563b8a9d1d3a31c513fa62148fe8a8af)))) (q (q (ReplayFast.packedGroup 6 0x108485a947cadd7107c0c781d11179437686e81db28c93fce2e88ff2add31bbc7cd506b82be41aa947d28f07015b9e0e5845f008609f412256e58c561932a96c3af0cce1f9ca9656e383420ecab70c15f1f9d4af60ec841b03f13b4621190211e223b4290ac9271e2248522e7c8bb257a24ac2e78538925b193c328860712595b7e314864ea2e7108c305c56722e6254430556dd92a6400cb6dc6292d294e1e9c383ecadb30f2c7ec569f83c25a7a2dbc5ed0b6d48be3f3922ea5a717bc96954a182465282a49c603292552063bf9480a8ff076ca3f52f58df24bd23c3c1330f0d48c62b49230a533063c94c502f8c5240ba95bc189256d5896b128524a9af18a4a6b95a48fb30dc43d287d8ad2f18a4b4b4fe983b2408478887fd1fd15b5e3dc8c30ad97108c39f96c8aa03038c5d451e18d5a3eea305c0e30ace5b2c328860b0c0e173c0fc91e12a015b5664591cb182d571605495c4925b174c49656d38c16193a496c0e3125a14dab68c41f16e5576eaed895cad9f56942f98b42ad83472cb6056cd82aa3fda768c1f903f6184476853c18af24f02b65c5670c9e45cc4a8499d933a23f2b64cf11204220dc41c861128ad4b7634787d8a0df108c47e890520de408482b92dd1da15b1e3f996c5877a403ab61c2e52a260b7a68cc2c71a3157263dc95c8ad83254432756bf8d0a3a5283ad07503555ad62e196b4abc73d3caf1822ead7b1fcc40e56bb994650d461056b980ba2c3ab5bd5f10f795ace02d96b2a4fb15f493e54358bea061421587e3167250d43058ebea48f491c4d356b5a35a14aa769c0611da5462633a9188ad670f1c0d85173924e3c4407181fb03f2175c8b956b18dae1e5a354c6a90fdd532e2c694ca81ab00b406a56af842e0df2b56c3bb07655aae27180b0ad531c8c294852709c24bd417382e506123d62b53c7250e99560e78d86912b0611fa947d28f06f95a962be8650aa8b55144a856a38a56149c26f85aead4318a47e9569f867a52aa8bac0e30ace45d2b4ec0711dc95a6e26f854ead331cac41756979dae20722dbc6250b6d331620d8cc4ad2b1fdcb49c7031039161626f85850a515a4602981c8a527137c94953c989be16143a493c8a43b249c78886110c1a4872b47c4750b8d485e0719216ad1b024436c894cad173f0c7d1905cad13146c287854a92d31b04232890d12d15a1e27082aea42b038c90a85d70a715a1626f858124a94f269e4957aad07038c90e4e9b83ea4854305892712a23a6a635ca050ace31aa95ec8bb1e2224ac4a892bca78b0cf40a951fd8abe47f49e25681a6f61932931c62b24c64f7aafac3e72be959fe0ca9090acfb124c2f452098e7e48248ae567b8bca528c01984cca447177c911567982be16eab3bc15f2495588e39580cd2c4559d674c80d8ace705547b456718b9217342fd8f28acdf1a24240566d857e366a928c5fd24a2171c23a800eacd74044b34d64b08a1599e11c8050accb0bd42295663916a114ab30d2c90f2d446e14c911b0521597e2318db8a327171c8c985c8acbb4984482565b8c86033439595dcacb300c41135657a3a6595675a882eaca723fc22b54ad82d252b2b18c3e72c61594609b81410b1a040276ec1551db9593e30181712b7d58be3f5814b029a458cb17564da1fe17222a1c1970fd610ec92c88050c8217f42f48f790d5612642a18620ac9723fc45590ea998b107c5b24775998a1dd2b24c8b508a1591e3e68f9eac8b1ebc7cf56438f8648bab20c25727c558fe2268d9eac7b1d3442354898b325222863c7cd218d58ee1988384ac730554a4b563792a622ac92556358e460c3c1745633a6523de2b18c2172bf158be3f5843b24b20ee48be8414ac5b12142ab84a8ac571a2434385c4ac5300ac0bc492d925a22fc0fa5627a2aa412c88256258d121cbab11c217060e0ba2b10c7031b7d587631b961cac3f3f0c1bc905cac3b1c24af7961ba17e20727f3c5871fcd58667cd813cac2f1ebc2e55615884a41f2b09d29b257d5846332872eac1f020418a8140ac1b11d42924ec3830a3b0c0fa41618c5e0582b05c59908d61492b04c7c723a541f6314907cac0f0f5ca8f56058b4a1332b01c59f0281580622995ffa23207b2aded5bd03d952b60f094acabfb04d419055fb8896218291dd23b0a4957e60408307039657de14d8291032a4abaafac07b02de070aaf9c59d0e6d57c632e897eabdf18d405f81eca84700b405182d128460abaaf6c41b20a12eae5d580e313c93c4e78981f8abd701a4a58813cabd3167c29341678286059aaf3c6df0e1957963e795e388e61732af0c59f0279577e801959f1235577626f85870a51576e4838452abb318ec2cd86569fcb0f6c7f255d7854a104a0b3c16711c557561798452aba70f6485955d1a1ce115aae7c0b903d95736225885eab970bd422b55c98e062062ae3c0850281571602480f6ab874cdc06955c189f655b440b55bf88e2332c99b9353006d22f645e81f6a9771c0431b80bb0aea07b445788b31242266ca5d55bd816604f291fc557247d47a626c91e909f956e631d95b8ab770eec0aa90baab73195c2cd885eab6f033429355b588d617ec7c3806d099952260668140a1af1fdc86b881aa32318ec2c19489232156ce17f80e328e1440e4c48f79220553ae30794eaab63160c32b55af8b461cdaad6c6010cad) (q (ReplayFast.packedGroup 6 0x42c41ef83e50106180c0e280ef02fa002c123814b0c5612d43318e9306165224ac281550d96037409f9101026e1554059973f15ca2b3c5698ec715ba13644a6946127724dd43f884128d9718ac04186032b0a07140aa90b107be1b2c8d181d1016605042aa864f12a23c44b6a921d03ea063c9228c12a4f3052c006830b262e0814b8f82b3024e539c17046cb87ca180c5678ad31d8e2b5426c8559129a4a2cb9d8951090649e225ad0b107ca020c30181c50b4a198c330830b291203bcac281550d9605f4005800d0296139ca8684b5027e050406e80b318fa4b5c4268459264218ac8d18add28c32b945638acf15a61364a3051a3a4c6174c8d152d7827e139c32386450c4220449ad810098fb51e40804c6d8c5658146498c6d18fa4b5c648550d8c0607140a583df0bd24d8442686470c8a3b522d2c0830c060714077830b29124b7c2d2848f25b2134246cc18f11b151463dc89729cb302ccb28482d8c8e5ca22d2d0b107be0f940418603038a03bc0be800b048e0534116830b29124b7c0aa882d05c2169489e87150e421b54a9984cf09a215542f194508b4b42c41f2822d061620b417080830c060714077948925be191c041860308b2503c26784d10b4a178c978885c905b42c41f280830616522430181c501de4b7c0be800d0296053441683df0016091c11695852a1a440422c932102012fee60d8bfb15aa396461856058c5617b4945926312a62b1c55c8ae320064a1aa86c0b301060c2ca448603038a03bc96f81552162191c36a894d099e13442aa81270bc60814b94913d28a219ac15383df160a3b1c58c92e103a24a22a28c7ad0f5e463458c482d845a020c18594890c0603bcac2931b05d25b0c36a86ef09a2139c335872d0bc620043d6882d0c41200e04186030bca200c99553df8106180c77194590bca200eb0286d481df020c8bc830b2912180ca2880b30192030ca588f87292606540aa817321620fa41ef973b01de438c32097051dd25434401872127be54c4a52953301ba2a24576818f23454f7e18580c30c06020ca4981730192065485883e92e761904a4490e32e0a3ba4401872107be56bc57995312a65200e170882f1d96200c15951a383a2468c9ef40ef8c06020c8bc94512962524c0b980c901863e1c0ca90b107d25cec185948901dd5cfe31593df2e7b22ac4a9864eae532c9c5888b1716422c6c31992d681df065485883df07d2020c301950d155654c40ca949302aa02cc0418603294a037409380ef099a1cdc230973d2e52304c60e8c170ab2360c6d1826319795ca60c79728ae7b2c9c5888b17163618cc2ac91e924955ca65da81d12346492aa86c0ed2a6252a2a28c08322f20c2ca448603263604dca28972907ca0fa4a8696c301523e1cb9d82e90dde1cb423795091efe1342b9dcf59045a1a14268550d8106180c23893b502e2172ca86932aae535144041830b0282168c09b80dd26363b8c0e196f9032e05540b9952315562dcc5c18bc1084a1fdc0ec9729116e22ac47b83f724964dba81ac1d120695146041830b0282163409b931b0c06438c320964f2e763b8c0e196f908be06540cb8101109a4f0c055945108915cee870917907d208b417482df0152003c0ca804915ee54cea99894cae0b020c30184cd09a2169409386d50d4e52a2850c08321414b5e26c85590e024b5c3275391a72204727f1cfe31f3d36766ce9704a7db231c46e93ed0cb60cb2b9cced922a95cde4cc905725155cd60e581c7007e00949e157338d0a08b23bdc5250a561dec3c59731908e2172b97d241076553062fe817129815cb60658140ae57064c8158205027e076c857572983b2063c21281fc9db718cc05d8edb257d5c9e1bd953eae4b00e4009810500c95c8e3368699094a1dac36057218cde252c464c465121a2322b8fcf010062544c11682e50cc25c7605482b2ae37159cb6f53b3807e022c00280fa9a334ecc68c5719887a077caa5c80b2a95175e2e985d709555c5e94a93bf033a0832849c5fd212556fe2fd95beae2b266c40d5713885a396c198840b075e0df41bf823b047243443e787c7055219aa72dc42d2885380e72d8e0306a239a2b56c95112ba23d448383f708a20c94b56499d8fe6108c0e888bd08a617644ce5711924e408429b570f8c5e5b82aa7c6371156400c8aa954f207d5916454898f22aa4614aa7c1552c89139678b86f50d5a3c543ad8fbb09ca553a9a0c5fd0c7e4d0482f570d9d4e3b5c8c2570b8dde1bac20857098a96153c24a80f69f4f3e9c78a570786ee53926fbc04304f2023a6f4cde91bee09646ee57059af235ec1378d84ae070f3452053b3ae064ecc1618d32ae070b241628d209a33380468c93b29b3b367413282611b6536766d282691b39362e6c58d510b6a3602b80cfbd24e95bfe2258ea4872f1f8c1cb56fd8dee0ab2b7dc15d1f9d5be60c98ee2ad07249c7889682adef189c2b9864ea48b189c92256f5829605da9c2d38507d947463f588468a6f14e429b85d523a15b4e823895d120e254c4558951204223d431585f50ffa10740eb883707f2414422981ed079e0c0a853c0f1290e185430c854d0bca0812496c3df216114ee2b3921512a25b4c49641fb83f607e42eb85d90c1e184429d90a710755bce0c9820aade3004c33684f909461192b77c2d31e7125ce0eb8972addb) (ReplayFast.packedGroup 6 0x48562b49214aa57152407e55298c861cac7654fb99f7254c2a33c19328cd1756493902122ba17544195513832e0ecaa86c63b2b61539e31b9692a99b00940be4ff19fe2520aa51c027011152762ef9734a6bf3b5c9af529d82ba4a72a49c327293a44c2a44c7f7125d51861de8450a85b597422952618ba249829fdc3cb2be21efa9f6d18502aa0c943d78382a7bf1fcc93c53b98b065a6a8dcd1b9108d4e0630092dfa5be5bca8f4d5d323d14c6e3f184212cd54b7eb9a8206a5af0a7417148f98fee23e28e7d71112a141be47e906f116a40842e891cea53306540388ee2a4f30f14807525d88465b2488b471b8e3619aa8fec5f3090a47f2922cccb2325487606380cf001d48262ac935f248a25428f4d1d10fd638141dc51b390161fac2088f431ef146966db963f1b5d468ea7885cd0b92147c2fd9204a20321143ab50a79ab2370c1b08dae8f8319e43e044f389e612842324f61880e3e42398c2b50e611f062da8f851ec21f02437c5b510de3e121facdb707ea366a7dcc39f1f713e563918526842b3e5410a50a581a202841025025801200140464f839afa367c1268d909dab00240028088899307042648090865b1e74196488d81ce223446b46718ce20852763c38d27d939c60cf91d10c3e083272ec3c5213106b61e281ac9cb317dc8524e1d8c063e1c0078071099933d601f92fc9903064c0e594650256076c1024c7d8866067c8bf83df03b65cd4aa385df1eba0ecc333834a98170f5c198908907661abc7ae4bfb8c6a3e7ca25815508c247a40f34ac58b22429a55fc19501da08124bac0830c0618fc2358fc30b32593c266816b1f0e03148d948eb838e49740e1482d838654ac39b48038fc623aa365c7890db1134624784d0896b1a3490244af86e63a4a0fac00b001a03ea077c005095d00de0fa80370d960f940778083061652243018459105a102c15282a7100612d406495851ef231f4a94840f22022366405885c9007000c005817d292507d636583e907be0f9407780830616522430181f511b2524c0e281910692198c333866910063d6424082df000a12d246cc083061603bc36583e507d207d40a0858d026e4c6c01b947907be5224301814d1d26198c33386d525be1344248942d02f920b604185a31df6050485b81f581923e0c46c40378d9607d407780830616522401b80c9105a0f7c1f28459229a2fac5ff80830c0656142d1885b10a6528c2418bcd18122fd49c08c030fc6156c904482d8d9600dc1858083291203bc0fa80c9158a180c1f283df157e1164416914d18e221642d18efb0faa528c30b85e30f5a304c6148975159d23660418603292607140c894b0905b180c04183e507be2afc1f483bb08b2453441688d9109a1f548128ad91cb2307246ccad9183a30cc46c8c98905b020c3019585157e21642d1885b10a61f5409f94a301ba1794241849117f620b461d8c9d184232245718ca303ae156c94c482d8f7220b2562c60301060f941ef8abf07d22c6c42c85a31df61f54a5186170c3211642f1917f0f5a2bfc5858a9112ea2c1201bc6cb07d207d418580830282168c58d80830d960f941ef8603006e2afe1a29055029e071201bc6cb07ca0fa467a8c8101060c2c0a0858d0b4604dc98d83df03ea2afcb8f86cb07be0fa4a4982410106180c0e2819121e2524c18586cb07ca0fa409b8c8102822b1425d8c0b05be00dc9504c0b9d8e544a562c4d11eb2253255fc84d08b21d5c6058abf15ae2b1456d84271c3932061858083026e5c7c8994c0b9816320270ece6f1c721d8c7384c81990232549b78c990e7e397267ac083061605042d1813726361b2c1f483df07ca07d4a44860319ea44cca4990f1038a064458d8e1d2e763b1e00296509cb325d46194e1d9c3a09044a64e1d8976545c01b92a105c533d6041830b026e1b2c1f483e52e3d31b6a8b82e8905b33d4722827104ae3a0470e92d9048d1c760a581e48d970c2c0418ee30322065436594b1026e4c6c0cb96f9038603bca449651000a029c054817d08be0b7c172836f044659bc9ef9509109a208c9fd46cb8106070c7718197032203bc30196310e3a57e20fac0ef0106180c0fa8a7729323b8c0e181910d960324b18817c8d9707d4041830b01de1b2a38ec21902f91b2e53b8ee3032a0644b7c81c30c065264b189651000a05f2349c73f2e2107d6041830b03ea06040c98191032a52c43158aab0282155409b80dd09cf07448d2864e83eb020c1858603038a07d4064803109ce0ba22d2d12f1651139e0418603038a07d400180310616032400282df0dde12d6041965128f20aca257c0a92d8507d604180ef2162180c0e283e50b4a198425a817d23460c2ca449585001a139c32f83df0016091c0a581550c8e1b2c42881f5129a3d6442684cf0c8a1554310880b1cb231b20fac0830616522407790b10b4a12d430195850cc20f940e2817d23461b2c1ef84af1eb221342678555105a02cc09b80dd1d8e18ac0e8864f12a23c440fa818f160912be041830b291203bc85885a5096a180cac2866107ca07140be800d09ce468c365871d0016052c3318647109a19143ea86210d26202c96b84af1da91c7632f83df07ca180c0e2817d0016091c31581552cde544c38e9533099e155476396370c9d468e0a5830b262e081493c971f024e5332365c5a50cbe))) (q (ReplayFast.packedGroup 6 0x1fb4b7351078862441ab36c64d0ba640020fdc56903f5440606e90ce9b5344046d441fb884607eaad7c7af212543cead790f2a84324fca4150f3a2ae18042d190f3010611740e5967b03854f2617f957d08a60eec20b938083f71cfc29b80e303f542d685a8836a0cb00ac8328178a35f0f5cb94508d8bee423223dc47b235e070a7a7d3531e9d3d8e7b1970096830f147f749d183a2258a4e7cb4113a215ac4e7518d82ca46327e6c1d124963f340fb51e59db2447a0e6c1cd08293b263218ec8895f1e9425750d59b2e09a46bb4eaf91ce3aba835c6670fda0d2c1d9504b804a479281dc3c503123e868a08f85a096428a51ec435076d260670b82651c1925ae7348cd292933f0c5a2447b806611ea4a3c1d10be241aa488d0df027d223e2fa9296911b17d4437c1892d651f0631f93c88e8718dcb7d46bda1be090400184d48b17162c92a469d817628f4652467f947a32fa0d7cfed035d19769c69355044d14c631896e08547106481d427f83a2061486a42378cfe1ddc397409b8dd21df48d64067ae1203f200ad66d002a35f200fc09b0a622234151401584fe007c6cd82bb0df60ad4bca8db91b3e36bc3488f1b19863d54125828304ea32e46de8d910d3200ec32e8dbb094a5c8c4b3896b118e21fc11b838d1b560dbc6ac81a7002a019a32ec1330cb909fe00f8d9b057659b415a8d7d1b72367c13f8f1a8cbb145406b465b8ec21a7429880e70e86252444740638072006433a84a109e6043403146598bfa1712195cecf0647540455542d784be363a00fcd9b057659b46be8d9f003e092c140828304ea32e46de8d910d32128c00c86752e42252c3828946803f1becb368d7d2f2a00b46cd82bb1b3e0ad4113942105ae36f41918d591b860d3c15a832b003e19d47c287c110de2444381865b12d61af2191c2bb1b3e0b5c6e182b5005a08ac32f94211b7a089c1a7837506de36bc6d583230657126c251979d19710c8e3ce82bb1b3e19d415a8981197204bc32e86590eba1c0c19187bd08b625fc6db88dd0655196632c825d1f66364232ec79d0cea1b844b388dd0cba0cac34b8db71f4237024c0c675003209ccbd284650e121c143de89810cb15e964878911130a25ac3de87030cb13e1600f8f849d8f050c76357a38c7e4d52bcec12f2f395e86045979f80120342bced02501a108d634c803d04695e56bca8d08af3759b46df4cc3804e330abccc02924f55e5e6cd82bd1af926c605f80b913615e4605c9790af2b36fc1608d9aaf275e2cbc7d78f1b3d5e4605f8a02af1f342415c8d9aaf1b19a439a578b856a035abc4c9011232228c2eb8e58af0f57d4007578587964ad2bc1c1d10c56598a443c88701815e0678d85caaeff49140e4537b8c56075c45dc0b926f6193a29bc8bf135222ec49580e30e7e14dabbec41d20a1231633e8467118a256a498c93125a54d5601a9354aef7482c30f91ecaef318c40af841b1f9d5dde1ef87eb076d445e2118fe9222d5dd61888081026d5dce24285630a71473e8e7928a97972f2c8988bd0a6671f8c99951d383a222f422985d911fa23fc81088ab21d620d2400c80123a55dc60af85b8aedf108c8855545aa8a411abb6c039030e06aa498c931124e48fabb5c18503a2108c75f51b9a12a10f440585e7237208228a8d15110395da6185845eaecf57bc30892eeaecb4a6c925576383be1882b3cc6312cf1265649a861113295d8622b90e7a1ce06a2bafc1752b7d11a605a8867121611a2baec1552b7d5d6e00480d2aeb318c40af81e8aeaf43bc0f352a98c62075c8a087fd25515d563208620a05f07448175753a17e253aba8cf1124ed5d3e45488ab2042254c41a85d10c995d360e8842303da22a4788902124ee17648cd574b80f60722ba4c40b082207847cb574793362072b48c457023e0eecb48407d842e01f2b05c081039156d6ba2861d0c3216647e1960b12ea052cb7a80c52b6a4342ba2c61d0c32166423680cb0a495d0e2a08756ae83212c80387569e6b1a3c20583711e694e060c99380ae4f1a3cb934ba783be202c21e8410972b2e542b68557174d2e565ca855b172108d611a88cf0d7d559e12194092acd5cfe31f846b0a455cee0438ee2a26f44dc3265729866210b4844840b06fe5c16798845e9e333c6437780db05615be608281aaadaf16b482e85aeadab028406956c997ae0a36b6b8c3a85171b64145828d03855a4e0cb83b70396071cb3fc043280159be17f89e29a0b341455c5651877a27c2b1ec0ab01f5341657187b915a9331668281051969244e6628a9d08322a7a440d0672c79018e489888100c5264e0ca8992ac23197cb08564f9cda46b2624cc4918861ee45ee563f993a300c3dc8c9095432ddc550842516cd54560c8967ea5d31e5418f52e784025452755c42303a21fcc80885d91fb539fe3009498896312c436c4e7b9cf63aac73b875f1cf139ee73d8e7f0ed63a0a700c1250409379e6f392e925ce38826f3cdeb1c020aec6f3563781e24eea8cfc19303965194094919eac6306441a6560581ae190c74c55f1885e10cc1a64e6984ce096c6ef4df387fa3ea21b1c3631ad50d661ac835506be37ca1accdf506b2395a1b1c3631cd156c6141902ca52b0534749842d069501f618294450526010c94a407180e201f4ac2c00f29db3de4a765533877a3f72887c631221d) (q (ReplayFast.packedGroup 6 0x162270bc569242d01ce00180729c270f64a2145038c4e140a708c0352b05383631f95e29007063c4014e0983c63c126f7c0cd2c6918be31792869bdb17d48824de9810a4cea6f1c7e72c85265e8c19218910718ac44149218c6a2484307860d2c36447a490c635017613fc8f589210c22265c40e4de183a2573a6eec1d90c52598a6edc193276a4532674c02324b53386406922e99bb008c051813101a1256e33e931d12b5335e0188375044d334622184870891260631f968e849b26041268ded04b23822126c253049a392a4c0ce1f1c2209946f0425584aa2604762826f04da335a4c0c25519a238341388e1684ab09544c0825704b233a24c0c25519ba097c71b425584aa097412d8ce084c30984bd38de904aa09746f742619bb6260413082691c25376e6ee8ddb04de378abd3c24d04a65e9a504c5591411601600280a909a94eb611482270cc200141584dcfa8f660126d3cdcf09f2372a3b3d3ad1b4e1d8c3b38dd29b4f369c3af8da4b00f172c322580584120774155446d8a5216bc236852ab007067caa358019b8e37243b08dc4a2cb198c8b250358c5640d2bffd0950bce418abfec42f01e24cb2072c09501ca2212bfdc17d001e06544be57f98c6202dc0b181e8ac170f9cb05523387be065c2fe9232afef117cbfac31710b95fce1989441055d5fc63f9961ca49f18ac9274f03842e3c0ab5ac63f2d695fbe0ab886aafdb02e408e57eba87a0de4a2557e98b8a0dec2e357e786de0dc42e657e582ee17327fac15f1fe95f8e029811aafc30cc41eb928eafbf0fa491941f983a207e229bc5690a6d57461e295d103595f760418ee4ae37269c82b971aafb717cc99157d98fc6477288ac6bb22295f5e0af81acafab423c4a953198e7e1aec6ea4e9b83be4c622e7c18501c6159c2e78e9aa1b718ac86d57d382aa1ebca1057d1886e45fa923c155248d5f3e0c990b0af9b1064b00529ba5364502a10c63722aa22cc4cd903ea4871fdc26c94208e1b490c3864f958b3e03347ca57cb83ae447a923c6410b8d39c6a1e8f512895380e21f8e708d8b17b4362435986b2380a91bd2472261220e91b927681831fdc31b92bf22aa207400d80970182220c7b957c99156413abe3c7fd0e7e20dabe2c3cb2d6d5f0e1e7959082c317c40b057c18bfa171ab7dc5fd2df55e6ebcd8d7ca41b074490692769d3b18ac74e57378c82171232dc6dd0cb5524e7a4905aa28f3b8c3019146a49f411c0ae924e8fb31a3c3ec53dd850a5c1a918d4ef28a918963149737250d121e3128813090e4f7421b885c8c4b48c4be08bc1090e18942178433086e105c5c18bb513c62dcc5e19131134e415c74f8a5321c2524abe0d3dd177548c69ee8bbb086e2f0c9188625085e10ccbe197c116e55f0e2be89e2af835f048988b82af83269c82b928b175d5efe2be937aa4632ed4243c4872462455c5cb523199024f749188bbaaf7b136447d88a9223d48c621b8bc317425ef42199483131e408435bd13116e5121e21b8bc308662dcc9ee8bbb19025ef4898862513c6105cbde97bf0af62684801862f2d2a26944bc892b1346246447b87fd0bde075ca4491851236520c40e83f90f3a1ed436f809d0542235446b886d09ba121c3a086b724624452bdfcbaf086e2f0c42c8bc12f7a10cc5b9913120425912bdec42f17054f7642d93dc835f17bc0d792d2ac5b0dd474882dea247041c6524535890a118c26c962d224614d2b5cca4b2d7228b2525c05b00be292a9eec42f17065ef45da8193086610dcbdf83e5082e215c5e190b917822dcc9ee8baea17305cc85c57bf882e2f0c5b99493a9262d7abdec433086e2ed4529972b9786408c5b9533382ba2d7a5b6d5a50ba2466a312cb6d176a1894929c85b177518962198b73158a494c312842f086e105c9998bc3245626848018b83172e455cb8fd48317414cce0c485f717861f8c91589a311364ac62428ba8a4a72db46408bb4a33f21645de4c8190b22f025d8c85914a918963128a529727216c5284b7d8bea4c8a5b6c42f16da189421b8a531706408c5e14b6d88662dca312c43316e62df41f2972b16da10bc20b8b930c4a17b45d8933317052ec621b8bc2972732045da4b7d885e2e0c2198b7316be10dc5e1841729252db622c919f032640ac2178433086e105cb958b930be6494c5b68bb116fa1f8c3fe862b2561494e0c99252972742c44be8b92a33f064c815842f086610dc20b8c8117722dbc5bf8bad12fa0f94a498b5a990311640c993d30c02467c0c98601039601d491993d310b24f542178c8121ba048c42d971f0e662cbc1138d18ae575cac0c990b12f7a15540c980f1040a18740ed854d0bba5192b95c5552f7e03c422d972aaf7f2ed40c990b127aa216c5ca8ba0af7b2e5c2af8ba8af7735640d38cb8af734b44157866906915ede3d48348af6b415c8234c819902467cb9552af85224abc14d57b386d23e0aa69c31129a54a9e0c492a6af63411c51d549383ae1ff4a4957afa04222ac875901aa39f159439f91ceaf5b1ce406e93b8af570574bb057a9933e332c04457a7849e38da400c7c510015adeb3c97710cf25ada85ac7fd21695e9630e8522af3b00141175729a7763814bbd57238b4e1cdab80c7e7067e0eca8f2d1e52ded3b6605d96f71db2079ab7dc1730b955b861ef9256ad670cc484483b32cf7) (ReplayFast.packedGroup 6 0xa409c5377a1d6207291cc3e926ee070a3fac7f524722072c12c9532ded475e2da8816910b202c20a405783ce07ac0d4801303aa074c02d80571109249605d88b1124a475c88f5823a042415c5b64c1b983a306cc10c62b226b44d47534c3198663a9c618581d85f60be450757a782f6510c1bf573d855e3f8415681e30c412c36b9e8b0caea33a647d8574b855a3824157573d879e0f0c52f47258e4a14aaab2c6412ac959261f3974aab2f076420d9648a33318dc8cc4edf9dbe4b4a8fac5f71232228c8fa84a8a50310f494054cf8cea00742324d3b815203ea657cd3b021e045c6574d3b996a043469d41119b4632f40888d0e961b28d458683c51609504e3c188468903000c24053c58cbe504a9bfc6430a514d7e19d87aca5fb18fc86252d79ef226249e2495b8942256a5c7d2d7173e15dc5c752d78ad615cc4ed4da79b4e343a8a8c62b2e7a079a27fc60f0c22454427f529d83ae52ea92dc437299d47ee3e785c8991f323c2f685f114f530964298bb48fe34234a808ecd172d050e5af87f10286214cbd38c25253a2ed23f8c7f114a512e625c8604a3c74dfc5a651c183ae18dcacb9184a2970d8c4b083589faf4d946be4d738bf24cf2648c3f51b55312692d800325f9310e2e99750988302cc96b4c3f8006478a5d6c8ab21fd1fc60a188510fe1201e39180cd0a511fc6bd38c2502862d7c40388530c3e5f443f8981d18811fc642987f10bfa17ac7ff8bac900f5e9c612814316be201c30f97d11555201e8058c4303ae299c8058807183617f461f85770ae215f46088c1312ea27c2403c8070ffe202c3f58435032e0f7cc0e83b30bfa25843ea90a698872dc4c0e85fd188531162b8935f2905310e0eb8c0314ce3242620cad92016307261fc6370c9e3f5c4a94c0fadb62b26a4180c094cf17b48a54a6584760eda404c005238118be0cb84eb9ec60ee20a1d7a7184a050c5328bdd108220f440388090ffe202c30f861709d6213c8bf8601188e2b240cb8a671166266c31791852906310c3d78c41301a56a44b0982094cf075c8aa910f02aa603462144eb83ae18dc3f88617189260342fe81551fae07ac4a988a91166266c40e91850f5e3114ad296df0be623ec61f84eb20ba3102532d7a7184a050cc118d733046210441e97a7184a075c0a1880710121ffc30b884f14ca299c623895f115a22cc49a899b23f64614a418c430f5e3104c07933f267a4174ad48149187e19ac2fb8fbd256e0ee4607582382862f72c10c66b303f3ef41dc4d73988a4a745334c4998922f7462189730bda3112564cac92016303a532c5eb0bf2452c532817b02ba35ca612c80b02862ddc4288c2510162e02952c189254930960a1880b184a202c5a797a7303e202c4298c32b03f202c30f981f14c60574823895312aa22ac451924b111e2b1c9058c0cb03f201c3ff880b0c3e185cbe8981f0c6e1fc440d881d0f5e0a343808ac70bfa30a40e88fd720ba254c3248c26b03f26644588ac724ca492c618815530196076403880b086a065c1ef8fd512c2071a769c5771da558560ec96149f733ee41dc46838d061a042e2581b884a3082c0cc9512dc935ce3ea8c491ae54dce3159372b02f001c046492d832e24b2151c5f5078a10648284167878a414a0a1c2a316bd006e0a1801b02ce0cb2151c2a3108236da151c80b0546106c5c142a38c3e0a8c9058aaab02b0b7cc09d2e5165d60463ff8864b01f17e47d2580d8bfa3e92c05c0a31a3160267ac85c4afdb1ee460d42a39016201c1a384172fda0a8c5b957ed90162e0a7ebc6370fe2185c455900303d63f5c40d57c9af9223fabd3c7ff17815dde315864d0be63182b12d6250e653ee61f08fb8aee323fc229573391ea23f28ecc58309be47648b657218d7636f2b4bc42328af515c8cd568f8ec64e4a72bc3bd064e395a930c7fd083a11448089261120959e61ed81c8acc72bec2158a8891970e1c413943287a70f4c47988caacaf09bc59049838526098457347bf93061efab21c21715ed58d63748687104e1cbab17c2791f65586e1439732abf31a9c36a55e384a208529eec4a327b9560e3be86e90ea955fe9cd8244807300e408580648aff0094a214231807a08c2206c465081a15fa32dc1090cb538867208d2105823882aa6c22306fd313e1b18b5e8ea7197c3308752989b15e42be8c4e93ef15bc2b58a0c93eb27d42ba857113ed27d64fa857d189915162a2862099f302a407b436386c633e46b0835f1ae55356005800d01ed100e2028402a90f004c0898064a3ff47fc18e465b807a196a8ffd1ff1fc20c642a7858b007e02a4a3d809128f203da8ffcf171e2a3f848ff90248cb7025432d4f898fce3e22a21c14d02f11946b4b8650a503077c94051c585ee5fb2233c4a308cd1c2e33686970e164714360506f884641ba550c91315414f7600c972081df027c07744e78c56139a76dc5731db5256e010895a9feb17b47fa53938c6e5af2462c02111894cee0cb9776a50f17c4bb844f38cea13ca362c6270d893db61698f6c846f1ba411b525182465532264c5f12cf10a3e14784c89bef009c6fb4de3901a378a917c0f1290d485e01393dc85bb0b749c951eb815e55fa8c1cf5d0cca3e6a88ec63f24a1446e3219656a20b0c14a6a4f058c824472762c3d9223538de0a4962e9c3f5264afc45898c7a))))) (q (q (q (ReplayFast.packedGroup 6 0x576e0c98fc72f0d1c6e388871a917715f445d4def9e4e37ba8f4c331101647a2a03c5652e214fee4a996e4a3eb056cbf751219ef2032c294510d818a448214ac299280e0a5284fd5cf0c22539a28ac51505d1113e21083c50bea113a46fc7f904ae237c9f14e59884217d42288e5924f1426605c81e6889f113c22a8e598c12597235cc6fb28ea0e02234d57d1206225c48088a305fe0174bc48e59035204848fa86b90306061c0ad84689d5f0ef420c90512132174c2e88eaf11f9403617f95da92e31804b708971004a51ca00dc1d7291218dc8c29155257e443400d46dd8fe618a42fa900d2b4a427c4a8895312ba1f7c3f090212006241c41b96bd08a219cc36e93fa889f406c1e2844eaf130174bc4845696472e7c5918b138e0a2c4ac50ce7d1bfe0b24698589f84d633925cfc709173d627665f8db304ce3612c4dd56b1b6d543e17482df2c56543ac4cc85319a1625e8f58402b12b3e2c68c589388664532c48c94d15d50eae1d583ad1ec5623e243914c8bab216c2ea8bbaacc74054b3145d58baa214c5e155c18fe6405c4c889a08bab5704af987370aaa32042ea8ba0ab831cdc2c88ba88bab1cfc3f986330e0213642ea891f131e570288ac5f700c24452a05d40b178962360b897fab11718040c981c4ac7b18ec8624545809618842a2963caec70d241a287ab2ec5622697282df15cd621e6f38b2eb10b4e2c597588384a63852c40cd19165d61fe18a9335027d0b8e3c282e2b0fb4ca426f986ca26f17d489b587bb0ce4d8ac3cc5fd03764912714d3372ce937f67148dfcb0ef1e843f7587587d248d2c39d0df27fa04dac38c2dd07c64b52c37c24730db000c00480d8b0d717742ef86b2b0d320142094e299c520adc71e58639afa538e6cd82b71b3d34a671a8d29058e399a90bc3371edd3e1640296fc9c5b028cc314e2381460ac2710cebb0455382e363866a9a6b485cb83942f026d34966fa8e23056e38d201ece0b056e383a00fc03d0dca007a52cd0bd14b1347e0e881851f0a5d6268ed4e3154d346e2b58882995b391469a82b91c5d329e653825904ae32b2653cca704e23472654cca91a36097c69242bb9c420aec68f82b91a65347e71682bb858e0aec68f5867801a001c06c586584c22bdac31c02301b152e633387ed29716186005800302f9617e9b98a86b0bb17f47a7585ba25e2a6aac7c84d16c5538607894e096b3563c5ac50a5804633a48525859855651ecc2bc0ad04093d3e32091711e9e5cdac2ac6410b995e7615682ab0cc25e72c29cf4f0b89457e21485309f27001c0a88f9283b31ff40ec842922be481ac28cfbd25b20982c27c00d000e034283bc18520ed61367f488a8a6db00149b6584b8d1e3d52c24c027044d611e9a7829aa37b197c8de5845ad2e117ac20c37727191fa621886d51eae1fa492c533b886236da771c6a71f663b8a86ac4352675363ec2090d51b1d610e1e38b72b08361046d9824f1b096106129983f84ba35ea5a4cb4904a6097c658583d9b5e32e41398dbca51b071c0c89494951b01745464e9f8afa4a3474f53918afa4e4474f56b391da065cb594ee3832e3b8c36c56e3adc60ebac1dd0892b120cc4b71c6ad2dc560e63f5819f076e60debbd8e05041560d63fb8650b06705cc0e15831807e03f407d81dd22fe3b52c17cfbd1f6554fe0ef8410a5231d4c7ab87570ea64a427b8d3032a7e3dc485380071f2d54fe9819295095e198ca9f907aa60736bc6d5835106aa0d4c6e18d7d2e4e35627b8d0a729ca0d72799c6671ee10a7e2059303082108c614f8f3304610d766d78d7d06ba3562b4cc6432d315b8e12182450fd65b8ac16c03112c25a76331822cad2f0c1457b5663a642067c105980320d63d72577caed15de109c57d556bacc62bb29c9c34f07ca4d3c048526780ea070a924c1952d39425e39586432d45259633989648dbf108c8cd87df0fc21fcc31b81d11fd6267484b974d116e400c48d93930dbe19cc16384f112c9425e0e896969fe33fc489844f789ee2a225aac629290615c49244b198832425cb99946089ef2bbc27b8b1a954323dca4444f795da18a421281d9031e3f3490c928902aa22dc7888b191156400c4a881ed0c521fdc8c2864d2dbe20743d785eb09ee417c588493f884a3ab445b88f729120c9480186371fa205547ee956b207d110631f9266825b39fc0968cd110a639fc0968cd1109e212c9ea8441158a2e0c5d08bc117762ea43fb94830c6613640eb893e825b04b455083e908bd2a86c168b551cfe2a845c18aab16e62f0c3fe81d920e560b6096982d07ce214c8d28b8cb05b2d5473f885315562e345b996f3aa662d7a5aac12d1cfe0204300819322fe5bccbef81c50c32187c77d86570b4e049c8a6803116aa217c9df829525b255a45bccd1905d22cba5aac0810c02487c1f38e7f27aa212c5aa982d178618040c997df1cfe2e0c20e842716cd2d565bc8ba516d244a45aa582d909645fc30c8efb0c02195c2d38ac51cfe60ba096c601305a45fcb798619025a195ac16c307165e0c541888e7f27aa1804550982d0c7a212c5d08efb0cae1644c17cbbb17862dcc5cb93b7175160b618a83070e6639bcc168ba3173f1c0c5cf582d8e121c145de44ff8aea1c0427f5829800660a2c15c3172c0560a69a78311043a4abac13c61d0c32032c2c380f10a4a) (ReplayFast.packedGroup 6 0x106461944f5a292015a266c9e305f22bda179c9e305e62cba1c1c16f2c91015e52985b302be015c0d6c17b1ab1015e9bb8056821b14c4555405780ae5604c76405789ea63b4318838300ae133445488ad1e22228c49a928708c22aac0af85f1030a5de48d481ab13e6038c029805d185a55d46134057835a13d41c18057177606b41dd90b3030210ecc1d95890e720cc40af85f131da18c46ad895b03a227440f589e30f5e22a445688af28823c444518979165e46a40d5810d2b45256eac48739137e256c45688af114625e48469197159635568ab8ace870713d41c18aab2ef22e0a266c15f0c6245040f581d1158d0e0e5dd81ad066213d402b83bb087660ec318815f12b622b449a84c90f5e42246ad84cd070609d46aa44cd89ea06b402b8d5b077642cc0cd8181066210ec86495073076562439c815f0be263b431885b302f200cc01290792506073c4b181eb0f5e22b44579441114624d44bc81ab250e35ac2aa84a1099a2e5a6b5d4390ee61c045a24d5b889a5c3c555405782be18c46ad8181030a574c56e8a9131b6115c47f890111561b0c80188a321d6079c943881d29ce13e402b4d5b82be18c485188a11156256e0f581cf250513d6c7695811ab606b41f6815f0c6213d41dd83cf17064504a1088b30f5e266c5dd8af72d2a54ec59744f59ab613d40d683ed02be256c1ec8d6a9ab716cc9cd84f5035a0fb40cf843f0fd618c46ad83bb07660ccca219629000a00cc4f18d6d170645043fb88b31776266c94e881d22b22e826b6c19f087e5dec105854101f5356e4ad83d91b5d256e0af895b1ab6115c47f89011156228c8a081a900b62c2a6adc2ff303a2c824adc9f3139a4504c0e959289eb06b4c7683ed087e1fac0cf815f0c622b1490591692ef63bec10581cf0c3a187c7ad8f4d229a07ac2f488ad1156195449a88ff250e11846b6852512b6356c67f84f51741256e21f914d2ef600c4012814105d6115c1dd83cf288e60e411d95831a125e5c4ad4d6d8192032cba88d5887db10fc8f441ad835a574452d816508960fb4b7f85b302f663b46b6884b150935b62d988130f7235b2ae8c1ad0b6605ecb7f844b07da057c6ab558190962f020d6ca53035a4dde42798ec835b63b442581ad05d6057c2f895d116e53fbe31d858322d906b65e08b7302be17c41e28fef035a4ddc45088a30df62054455900312022eec0f394e72b2202cc597958115ed63b6529929f31da16cc647901531dd63b6c768a52a8271fac405843b282563c63f5843f2826187c90558ef8c622ed43268953115645045c151e9833e47a486758ed82be16cc6478631176a19344aa88a3035a2dca7d0c15f0b66306c0c483c51f41306e60d8c0c9f4321c47d0529f94a62aac94f8bb4b1d710fcc1c58e98f5e3fd27f6c63121463fb494358e792a63a9c5da58e588322dca4adcd7d1a1236ec65c8dbf1b7213e44ad54478fd610fca2358e19ab236e42da8dc2b0231fac21f9810a6a3638483146a18d424d447ab58e38a1e0502c08d811108d615e3189856b1c310f42f390ccb0af079c8be815f14c536366c68da504be32d27adc7591eb6615a5a4cb491b21142628485190c4149d6005819124e9637e170955d05c963767df8d1896b316cc5ac5005a00a5692c6dc2fb1511380e0c98e03076d4fb680193ec9c7338d471c838f1c1d380ec6d8e031f7a3d72c6dc6ad048a013ca2952ad82aa4ab2c6cc1350a4d635e31892f710ea51bac6ac1d7181e1fdc1fd50bfa17e206220fc41f031e22f2564c7f703ae114c47e88ff11ea22ac80183f92d2a2b22c69c4f716394c7e0b2931eab230f0cac858d188324fb27d0cfa116fd3f9e0788fe6a6ef057c2f88631035a2284455900326ed445619283fb058203022b0c56122292d660b28b5881eb085c9f640f381e603d400753eda9124fb48aa58cf8b2a1332ab8c1d108365802a6dd4990bba55c41f08081032e40acafa8169229a536c00783a301da0142be6c1d72f9945f60eb81ec9a470bf46915121887a4cb200dc8f7003511a62bd8468a0f3574c2f09078910b45f43aa888509c21ba489058cd887e067c3f585952ef6082c7a686550bd1632e3f383b2b193191c42e58c7810e4abac62c2172a424d5e9ab82e0b18706540e555a7ab4e04fac60cef321f962fe0b7926695432a844d058bd8cc61b4ac26d84d257d387e10b8e1ea1e700dc87958bb87be3f52c5cc1d12c395d6e001975a9ffb0f347fe58b7a79a16b2437c8a310dd24863808575124162d630d861d081d5d9e80188ab2ecd62ce1859594b163075caf756b387ca10b4b594e679cce0b146fa571591661ebcb8a50f7870243dc172559588660f5c22f481fa9ce565440f4121a8e65b840aa805303ce43bc09058af885262b66db845b1b3d62ae31b94e7217e573ac54c48708bd53a614e94e8b14f1beca9056a5a03e5a92620c6fb18815cceb9983f6b14b045432758a38ace193abf7c8451b814aee31592baa01b02e417996009c23403495d468d87b638441c3868d286140d60eb862b083622d4229966d03da04540839034acdb22a44558f1112a659b24c8c953002a264291bc57d246d238e02e91fc910f221c471578983ae573abc3c95112a623d4455801ba006006a36ec41d0db95c4619294888e831d044b2565d887e1fac7a181931dd601ec0b7922d28a5)) (q (ReplayFast.packedGroup 6 0x1d0605d88868ac70b2468444db8ac612148d897732aee136c3a048879dbe079a0a2c5f11682062444383c50fc610847f6889f1142228c49e867911ce40843618397028a0e5289ac16522694c162be811e953b112c210940515393af63f18ebca5d73e741da52bd804a4aba34fd5291fc251aa0a2c69f028947668948b7091bb074421188dc865b075c3fe841d0659453e39f90b4a1f7065403481ca8dcf23d4810893511fe0fe437383f6a1cf108c8e94e59878a3962276c7f509d930c63f988a9116630c24cad299001d25fe211816523a5250631d91d8912b15d42f7805f0d76118c9c78895095923768068b2e9077085ca2086e3a1f60df2197c631132905163ce85f10c625adc3de87fb12fe20ec46e86e3065e05144a0507f88422cbc229900d11fa184483f50d9879e016c873957c9fe74264597499592c626542644e73879e016cbb0496588864532373c6e70f3a17c4318883508a21f84be2462d8c5a2682276c7e109da25926eec59d2b6d30c6810899b2d1e20da60dc6310f723fcc4a24991834226247bc95d68b77453c2dd493382ca107a443c5f12fad107e1de931a81eb1f8cb35405780ae212c2d9841f01ea1f549828dc2891b1234a264057883e2ed402b8869a4ca2aaa40ac0bb2eae3aca02bc41f02ca015c2d99149176a3a9c4a9895d1156241c88781cf24162744a308c1a883f2d7c07ac0f51096107a3ffc0bb1741107ea5e81d70ffe040c07a8631109e35b420f841b2ae22f045dd8453117a02dc05a87f72b6623f40c6818b11ea51bcc6b86e707f1107e07a8057083e0f6c40a8aaa8fff03d44278057083e43941ed80f50ffe205430081970c62278c73f82fb038e0554555841b2f92114a40ac43f27011ffe300819713e6213c9ea8e7f186e30a458581c7039642c40aa8053184e13d635d893281eb13d407a94bd03ae2ed44c88ba089eb13d43ff841f1002190c02b819707b61fac42480f50c62112c5da8ea712a622aca5e9789206a45f40598b2f15561caca23843f302220bc35683b30f9619ac1b886f505cd13d602b841f09d203d431894bd03ae2ed42f690350c9a25444a988f51156400cbc4917d016a566c3ae8bc115561fdc81f87f5103a10fc3da886921b10cb6b99845281eb278c07a884901ea0cb427a94bd0836015c20f83db032e0e241a781a50c622ed42f68ea72cda57b4a168951209e45f41758f1102aa02cc80092bd2fba063406e809505f6092c04083d5027623bc2d488890a5e039a17dc2fb177513d602b841f09ea0f6c87281970c6216cc5678ad9158e17b432681d712a622ac82795ef02aa2a64bee8acb0d8a15ac23187af2a760e1c9138e7310921b6c77b8e74865b03d402b841f0c86212427488010c620cb4618841b31ce22ac827917d02b2058c0598bb50bda3a9ca1689511e224af406e8815257a2eec5d482f501c920562c3916d2d4e5a6a196c057083e13d455540f5a5d603d41968057083e43946ee8bc100ae107c0cb90e507b6074440a863128ee015c20f819721ca0f6c0e888150fee18c40f698e72bbe2e82196d2eb09d22aac0e8841f07120d3c31894bd0836639c5e088ab03da07ac0ac81630fee074431888f72006246ca4483f9207e207404c832d0582221aa5ec057083e30c68728b82902b18c42d98c33186230ec61489531156247480181ed03d60554bee8c270d8a15ac231959909e2205448d4ddd8c622b645718ac7159e17b432687f703ae568207ad2eb00ae107c1ed90e50c62283450a89bf13e617b4326966d083625444a98ddd11ea400c26680f505e551deb368bb4a5d7107c02b89e309eb10fc1ed94db3071107e27a884b083d435e56e8d6d2dd52b265c1971f17811b863008e1e883f2dcc20f84f50dc22b2486b92eb099a4dda975c4f5083e015c1f3821728ee18c42d982eb1ada2aac6ad8fd102aa50c286bc4f5083e1b84564966f26ed2b2602b8601109e387c56492eb15b93c7e1e18fdc95934ddc17dc2fb15ed1b8620f82b500ae13d4318914913a22b24a5e95811706075cac897cd017602d4370884f19391b8622988ff200623f447a87f721ae0fe440e87b50dc23c7aac8c84f1ad956064278a0ea97b2b2402b84f5229227440c986312cde114c47f88ab0eba18042258b83209e05540e383e70642367a564c05709ea45244278bbb00ae040ca5e8bc113a218c45648b829c3f0f9c70f54bd85f604b457b5477add6213c56e544983ae1fdcbde53ed915623dc9f652eb9fba0f0c590472985f62c1238bc7290e2d107e5b984f5109e18c420f92eaa8731c143818c76a5d727445978b8317824bac5dd441f80ae18c48a48bbb083e0bcc9bbd6eb1555107e55581d11fa23f7420f8155077648d4a5e52eb83ae403417a8ac8a3d3118c56547c58f8a51da8cbc2e925d650ca27ac4f522b318c45da85ed0c9a42ce4a88f1120f32dcc7568aaa9eb72b1c57187f722fa0b1c40e49918ae602eca2444f5976a264427a88491eb627442f686311ada50b27adc84900ae17b4318864d12ba241c4a988ab16e62e0c5dd9591209e58e457b4d6dacde2eea4c8c991178135ae1768af69ab7197c36694c2932313d44c889d10c622ed42f6864d205225444a988f51156400c1dd8b7317060f0cb2198d09323015c318819330b22ed45c18b2f0bda19343fb899093a363945c1495b983a) (q (ReplayFast.packedGroup 6 0x3ec01f988b03960dac1bc98692a5247aa394c1030e5235b21aac7bb06a91e6e0aa81e686ab1b941aa8aab1026025c0a2860101ea3fb402b844b28ce037442f95d90f365bb42298d9f1826240c18487930176225c86f8b051b7a046412f8d908f37040c2668ba107ce02ec90f93591a111b960a280f502063fb404b863108960bcc372907f0dce18f4300865725d2367a373cae3202a3082372c7bb01ea040c1798fed2dda2dca21cd5290e565a143e5894086ab051420b8fc9155505161a7814514a63fb421181d101ea18c40af893b030a4be4b87920d116e22e445586c311465fe4943908d0cf2119448789850f7a1e6c3ef976a828b294c1aa81451fda13b44098b8303ae1ff48a092a912c622a445688ab0dcd0fde5978ff3223257521aaca53028a0d3c7f686310be20fdc19787b109da1b9415a83550eba2e0c0eb914122724aa445488b308711b967f684ed01ea040c179845311fe22ac8a0985727062cfa276c41d17050fde2f88fed0c6230ec0eb87fd083a45044b188a9115a23d4810893507f20fdc41a88370dca1e743f096b6887340844cd919b09da5af20a2c34f087205145b99039155510e6555834f028a2dcc1aa8439219e2f0406e8a53066203d4081815f065e1ebc4458e731006410415382a5051a2bda401c15f01ea39cc04b815f0c622bdc59783d9017243240f388ad115e24d444b9287023a0464250805324d22e5a1aac0572b990a361ec97f28307178486640f593c6060c4018fed01ea108c0e8809727aa1804318828d0c7a215477d86570aaa16441aa897f221e22a44558f1111fe07dc22881810776072c434c08105f50d565f58c0317c22fd42f784632d961cfc2428987122a49743b684a6851b3fb407a842303a22d7c7f680971266306c8878c21115639fc47f9109164d03d67f680f501ca2d7a095cdc316be0d5414640f5812e4f543008fed089621a431e88551df6195c2c8893103264054a338fc91d5204ac20b815503962dcc1dd80f492632ae45678add15962b4c0b2873f126121a67f6886912e72ae4571903b183521a67f690151f92105c5af893318363082401c18316b216cc0d6472990aa2f02371caf7172e4c645d441459fda051452945b9864a200a0c1c1830e52278c7f6842303a2025c300863127aa25cc2d388551c3e21a45b983db032e3f94858815503d622a44568f11126a07dc2e985b90dc62e824b9c0971fda18044b982fb2dd6439c0aa8fe516e525ce04b86311cfe525c0aa8fd116e521a67ee915307862c9a394c18313c621a455580970c02015c22587290b4e195c30c917f1da2110a394c097158a18044bd8fed12e61ca4768c3db21b91ca64e8872892e73fb402b844b07121084221932112e521a64348aaa9c3f387c04083152bea583c8d5813e90d352b404b946701da064c815886892e7025c300897b032640ac7f682fb08a623fc455897321d60554857988a92e725cc5b9497b87ce020490f472996e23034394914f182d25ce80783bb21b9060e7f68183084614c4529418394a6060c4f1488b899a0bcc264c3d92af1060e1a7818311162aac04b85a7158a21545e085f11fda025c3188b831752075c8a09139255222a4459846109b2266c2648ba091172aac7f6834f028a222a0c1c9e312e6294c7f6809703062b1472c810c83072eec7f68b8303062ea24b9cfed14a60514497cb730f7740545554145a7be0512264c63b125d060e20e914121165f1a000c3cb0be2059431882ff2afa5eac4bd88ff00ba01540c188ab0d86079c26492870f760002497c7f7103a23ec37d84d70a4521a6857800f02de622a04bc8691da2025c072c3551705025e5da8ed11d4e254481080e510d22f5c898809686ab1ff420e81650c62413c45488f5125e22ac47f9021106a11442e8835512e53b46072886900ae18c464c8c09226a30f2470d65113d521a60728bb511c221a45af48ef979a521455c48e1a02a3fb40728b5f12662dca445d01516e5219e54c976f14811ca63948b708dc7118c5cb46c58dc60dfa35bc33120820ebca8382a71f7a19aa0c5c2a7054a19ac00787ed27e5058e3e5954c81cb3fb41a786310d6e0e245da85ed1d4e254c36191b1012e03945c18331207240eca169029099a0bcc1dd883a81cb0d3c7f686b707122ed404b8b831fda2ed4470903b20520eec31885ed285a040c75389531156254478886b707120d3c1988aab03a25dbc7689277249607b404a8181031a062c0aa8163253e5f74435886707022e5c44588ef0f5e039c1ea86c505da0392470c34f1fda1adc1c48bb5012e4c6c8d840979d4e254c4558951204223d42f6863103ae1ff420e917d07f20fdc8278835106e50b404b86e505720a840ac87df11c14c6e81c8b82a363015cafd5197955645668178bc0a077108c5554fa1958e40bc61d4e59883a500a4b2c1d103ae2b1a35bcb730d6e2ed47f68ea712a622ac4a890210bda18c42d98421203650b4814861121d60bac1dd81ed02aa02cc6b682f3099a085c8cb46b7a2b22ed47f68ea712a2408472c8fa10d6e015c2258c0d14c6108481483c312ca2c2a72ccb73176a3fb475389531156254481084211cb2406c81490eb077605545298193295a518c0e14965abea25920a2d03b02891b4630186d09fdb015c5e14edf82de08841be4b418102561a443d1531489) (ReplayFast.packedGroup 6 0x514c3f5819722c612542a14b1996be2dcca998aaa91bf2ffc46f8ad8933b4524055498d80022ebc055844b21c221924c5d60b042e0204afb428d8be62b2a055c0ab051a2ed44c3ca53208e25447888aab20922e0a445c62b12ca411c4a889531e2222ac0f5815d157241245eb47c594f62b6461996d917fd0b3e3e6953a851b02ac1468bb514a62aacbb78bc2851b02ac5da828d14a62aac4458b5e851b294c5da880b089602ac0008baf208e255445187c50876562443286410f9a431c70490410dd20abc16782d3051a1c9c8d2963b05f63d5c1dd81551af236946f681a904d62a423e2d0b3208d1a7e3e48eca8a8f18aca1684ed178502ae22580ab10c511563e28c0c8157112c0008baf0d3e02ac22a898b176911565298bb5089600045d7869f015635b4823895d120e11545b9819f302210fc905820b107e21940e780dd0f9a2eec823895d1132241c4a988ab0c56151c827845713c6069c982454793e6573c7598b3f2d3230a222ac389078a274422a40ab83be448440597ff212a21940ce86410c4202ac2a380fa8d3f1a7c5da89871317294c5c1937316bd261e80a8a530d3e2ed45b9904712aa228c4478b5e8d3f112c34f8862930b308c36e8c208f8b298c0a28c3c8d3f00045d7959b0d3e1f145da8b731706294c0008baf0f9a1904315904712a622ac82781551ed261542e484610bba2eec315904712a622ac827815512ba241cbe18b9715ee0f64a9d8b2f3162572c5d081a71fce47f45d4497f8e2a431a3e2cbb500022ebc34f838913a2059c529469f83be202cacd86410f9a1f143108ecb174e1a7c7f097190e4e03c43a6935092e711ac29344fb8e02247480184fb2ada52da4b1d129187124ee81086de839b3bb40e6866a926b033409d4933884630c44ce49318c5659b4827492f8f5e3c22491c62b03a23ab445b88ab03da3c444a898a52dd5201e2cf8806923f06141e58fda8a031c2405f961d25de183c280491582e22602478c40b2602104246fd53316dd09fe2fb827e88df1fdc0eb862b08de114246ec83716e122be9258fcd1156174c9fd489582ba492a445c1852f0920de1e28fdc90371ebc5fd480389fe2dc20fac1f51d710e0e1c18a548ff718dc80447f98842113c22947e1812232e23efc4191632592ca3047bdadee3b648f287bb12a6055430884612006585c40d47bb81765bdc8f289530c1e2474750479d9f6e3b9a39ed0272ded1ca62ac843926111b9e23885ca89ff02ec27f94ba8dcb10749a597c68cf710849db4613883a18ac3fe974f209d113e47e97af11fd0e5e3f9862b083a5e1cba78b6d003626820a2d04712aa228c4a8902111ce17d43f18421078a06242278145072e406caa283950362055c46f460d8c32073cb2645d18ffa10742e84589acd216222e8c15d0796162680884510bb21744874455182ba107a29ad62b1e9513f60c9902b03be2afc007446f91fe241c45590030c26567c95f4439a442193a1eac8ab123a400c0fd4383a6e62d820fdd4b70f5e1c040fd881c86ab45c44c541fbab3243ac230898c83f30bb4bb39652831711bc2e540139b8232e46e18d911afa34f468480130cf6578a0b1cfc32fa641720a2c3c5261904ae7a4872e81eb30f450b8ba51946512464540e58bde155c29a40979fe227ca02bcf9522ae37ba000cfed0002108c07a809702c6306c394897e80033fb404b812b0c7a015c000860110aa195c072814480af015c7f68b5f126624ba000c163025603d404b8a53000221545dd412b80ae3fb42d987d512e604ac0c580571fda3f2420b8b5f1266306c373418b82c62f047f687f302c2294a0b1c05716bd051602b80f51fda025c3188bd71806075c20e82ff216a580439f80bb17ea160c5f540df95720f2c513405781ea040c04b835503f2015c5e083d510aa35b202bc0970dca21545dd814501be0f6c198863106aa025c07a8fed03f2237437281631002215440287290846074430080570b66112c0fd83831752062c21c80bb0aea2bdc789889501ba2e5c2a88f570b1110e622580571fda03d40a2809706aa18c446e80df0dca07ec2d983831741062e0f9818a87070f6c1988163100220140f986011752062c1c140df8dca2dcc3188355012e03d47f688dd10aa108c0e887e31d7a472c0c788911152247c75f97f917761fe43fd860d0e72108c04b86310b6607ec39e8ba908722e8405d85751d66483427e924d01c2037c0ac91888dcb07e45e043d59fda108c0e880f5012e18c488b925d28e2580439c80dd01c602ec61693b9185107e67f68355084607440a281a5069e03d431887f322a65d347558feb133a403405d81070f6a0bfc17c81f907aa22dc47890031236248caf396bc86ab03d41aa86e50f76025c0a286010e523f940aa8fed09da18c43ce47bb9fda0d54276805708961d062218db68dcb2aac0a283551fda204c27680970c0203d408180570c62064c37283db1fca05543a0879d88a623fc455904f17051d0604b8601020635b426695d92e762e843a08b968dcb1804225844322fe186442f86570f2a36849c083e70999111e210841d18190e0e42a95290e56137c2c1843912824dfca408ecf24a25d020c5c19706620f6ca5683830316111c7bc806f27c90d5637283551556025c07a81450c02040c0c98fc928ce077c5e0863d100a195c31092e70156)))) (q (q (ReplayFast.packedGroup 6 0x1ce42b98bf517c25a140c3415b96e607e404c81450bfa064c0ef816701be013c22587e308422ed431584230c8220145af83bd083e5184b62815511fa241430895650b92239c81090570f8620e4327864d0e7215542e985f3072a0c941ab89e3201a056c3908413054e19ac96c879706120b2c1f58df4884710842118b5f077a5b1c50a873d0f8231da211c62b0842108ca3096c7120a285464490573145108e60389eb17ea5c6ca3e43f195725b1c57141f983f2059c06f83f116e621944918aaa87e307e406f88de83f3059c0fc8bc285f3138c7e1846b0b2e05ac70e41f9813205142fe804f176a07e442482f38c562f043de89e283f344840a280df01322e840ef843d1016064c2fe863f218a15140fa85e9291e4a020b3c099028a037c225816715562dcc06f96f2830f2faca998c1282cf17f40c981df2056267455f93b52185037e04c814521c2037c0b391971769037e5e18bb5013205140b390e501be061c266937716e5061e0b38099028a2ed48728173292207e206fc0df0132013c187818716e62aac78f8af6830f05cc2fe83e71315037e04c817321c207e47e19491030e35ac06f8ac12da25e0a06fd6eb15c62a4406f8ace830f061c59e42a3810605cc2fe83e7245a37a20fcd079172e3c442f9981883b317ccad2418795323c7c57341678132112c0b38831028a438443041679786452404c415b93a62d0cb7b8948828b00045d740df878607e204cca53028a037c04c888b028a037c3e2809981be05140008baf009e1d740ad8e59013218ac2fa976f208e2b1c4ae96d30c261b74bbe8907285a575417c815515c60eec43382cf152102660008baf009e1d740ad814515b2037c6199049117e26a436f8c970f9a19043fe89651cb222dc47b83f903b20c9445581850132112c7ec816721a622f41dd83cf0fba2c6ca2093f1168e178415c879b0b91037e0a2815b030e0a8cbb780df2076414a151c18702b605145ff8ad9079607440c284231fb5061e0c3815b028a5dbc555418782b605140008baf009e1d7456c81d1030a108c93b88b7117e22ac4d486df192e19043e68ecb0e3e1c8463895ef168d056e04c8bc2828b294c04c814502b6061c14a84ed20a60f2c5af415b82b6051404c8001175e013c3ae87cd176a18ac2fa8bc305464984b6986130a8e0eec0818155099a54ec17942a3828a2e0a14acc3d26e630220c3c099193230cc2e88bfe828b40540a2415b813257ea0a2c099009e1d74225814502b6059c0c38ea513a2414a0c3d04712a622ac3158001175e112c1a784550546413c6118155088e5b4c829978907762c341678b3c82cf026464c8c1d1866256c3fe87e3078a40420adc1450132013c0ef815b02ce2f0c5b9855116bd059e4028001175e19043e68ecb0e1e1c84b9e8411082e059a0adc001175e190404c804f193230742a88421078a2ffc3e68ecb0e3e1c846388b470c6a02fc93c84510c2257fa0a2c09902b605140c38c3d181a154422a418780020a8c4c2414587e602640ad8bc316e615440a2415b993230749ef8c96813302645da89870896026414a8bb50c56013cac494131092562c39c874b14a62aac5d485f5208e07440c291a70b9e254c06e89e3115656f204cc295009e63c45da8849033e10fc3f5862b00022ebc3ae8bc114a617d4823895112a625544ae88f51156400c451890707e22e0c0eb93730fee413c8be96ad16be20740ad815701661bec04c845707760ecc192947507f60b0459740998fee207437d903f0ce602cc47a844d058e2cbca3a83b307720f6457b8f9d0bf62e5c03081b1030e1fd447d809909e21c321f8d04712a622ac4a8892710922f04ac483ed219e1ce43a58b5f01ba2ea4bc294eb12bd0a5614a8bb516e6294c82383c512b10a5614a8bb531ca059a14ac6cd052a5b445554295809e2e0c14a83f098372a143bfd10b15c51b365da816794a6059c5b943f190922f02176cad3090a2b2a14ac80b089a105c1758bb500022ebc027844b03be5c5c5298b730bea411c986818912a625540ae88a316be06c402982ed165e2e9c153928106720a541f8916115ed0a5614a86cd1c150bb640581df05d60bb4bb38af717420a5431f86cd0c4213843bf8bfba15a418a4c6c60f12bd22d61fc8c411039013e225804f10c521a63fc8b7290cb26fca9989ea8a932b946119533181102ae64c8c1d15b2454c64b404f9776013c0008baf015617f4225898d032e15244b28bb50c562e0c432815516da38445559597116a0eec4f1845310d207225b6c41b155521964988aaa8a9317f4a2987eb032e604421f86ab163221943208b590f3a1d542a484951d723bac78e81710b912d660cb8fb907652c663f58197087e17f4a29817307b6072470180871e9a59724c6c04f00022ebc055959b21c226345da499d83263aa24c6cb5f17063abc5b94231aa663abc563404f977600045d7959b0c8226744c680ab0bfa2c640cb958928a6378c355804f2aca17242e3874d0cd6209ca278ee70de60724ac381cf07760bec22b88ff120a22ac82b8bb50c56193c0f685550aca15c4059852918d1013e0008baf015626344ce959b163256242fe94530d5610ec0cb87eb071219041f9817102d62d643aa8ef30cc23b9c37481e31ef23e1c4c9804b009e1b4c1db83e12a82366cbcd8d3d1b222d241184b598bfa) (q (ReplayFast.packedGroup 6 0x21545dd81f905f257cc4f18a531ada067c86c8af701be2d7c3e6903907b213b45c183f7065a0c94a2040df803617e442a95f313c635b431e83cb0b125eac20b84ed00a60174866880503be2e5c2a2846b319d026600d81f9013240ec5298aab174207448a18635116e22ac17c81ea813307e400d80992c8e294c1798b5f202a0f2c27685888133026400d863d01be2eec4f18ba1245e3bec80a863517522e5c5c18fc509b2075c3fe894281bf055404c8bbb1742040c6b688152202037a17cc1552c8e0bce9998a5283f30a8c00d81f905e60be442a801b030e40ec22988fd17762aacb6581d124ba51c4bd68ba885f3006c0fc82f321c218f42258099030e0be44f185f91cfe3bec92290f885f340ec22988ff11562aac5d081d1223d0bce2fc863d0896622c42a86572176061c6cf83e12bf907e60fc82a38036212c5e141f983f202640aa801b030e08c681d91d3155507e600d80990bf218f44258657003640540c3815503f2160c2ca859d0eae2f0c00d8187032e17e422584ed1706114c3fe832d11fa0c9481088350fba3d8c1da83e103761b6419086e31b1a2c820fccbc301bf13b45c180df08a5061e6b68e7f05f5037e47f88ab174218d4827409990aa006a027d1291839006e5da8001175e037c5c1804f003602648708b731d5e2d7a0b3c5f31821006e04c801b02ce278c0eb85fd0c5647945e08ba120be3f0c3d782a3172d059e02780df13a218ac04c815502e6413c82a88ab11fe11441dd8b731cae2d7a027c0df170607e40b383570132064c2fe804f07b62c64a2391ed1f7a185c8fd9066809f112c027809902ce037c11881f906ae10fc3f585fd0036050c5ac91ed0e9607d478e905f030d08c600d89e283f3059c1ab804f0132006c315815502e6413c0a188ab23da254c3a5864f13c6159c5d441d98b2e0be4b9f41678036037c0ec8167158e303449189f282cf076406f816712ca02642fe801b0c5607e40b98231137e2b8c8f28acf20be3f0c3d78acb054740fc76b9084846307e400d903513e224fc50a41f9803618ac1799597206a23820ecc0df17060264555862b126256ecacb416781be026487081d902ce08c20ecc0df013218ac0278167158e212461e906f1cb222bcadd845082cf013c42480df08962db42228db6803700045d780df1706037c0ec89d10132006c0c9816702e642e489983bb20a217cc5cb41678896037c0ec89d10132006c2fe862b133a05540b5904f115623fc22883bb28c9006e04c85fd03b20d840b381f900360a8a1b0c099009e438442481d901be08c406f896503b227443158549250a0bca0ecc001175e02640cb81d9276a0d8421f914c86c3037c5c18357813217f40cb862b06ae05540e383bb24c22f0a1abc6131785076606f8b8315562db404c8397032e0e240d2800106ae0f6c0b997dd17822e5cbc381d886af037c5b680990bfa0e5c1ab87eb12ca065c315959712620eec0aa8b4125d60c945af8361079223e4593435781be02641c4862b034a0d5c1de8394872f037c5c1804f1092026487085fd032e18ac1cb83bda25a2f0a1cbc62b15722b94309926102aa0eec1e481c901022a421cac00115c60e5c57243579f4230f2179cac11d5e2ae2118cc0d04622f5a151c0df0c56565c1dd82a305e60f0c1e48bcc854724c40aa862b0132013c04081c9245a06046f490011e22254432685f318223abc5f0401b83f2059c06f89130c5602640d280012b2e59b415182f307863084bc3864d0ba6400400d88b685e713dc59342a38c56059c0fc809902e617f402782a32c1606048008f1112a219342f98c11127e31820fcc16701be244c04c8ac115c63abc55c82f315120f0c828846f0be607e456742f395c6037c3158099009e0a8c1f38acb0be61934a1689531156400c9f68f5b042e2a620b3c0df0c5602640278c0d158e30ec75682311e3e3c445eb84f712a20a8c32685f3184d056e2cf8f2081bf059c06f804f02b60ef45da82f306ae40ec315906f2baa2ea48178103013205142fe818717822cbc3e08ec92a52114c0f181e10b8644742664357978656345d442f38a7645cc39c95891785037e4f18395176a18ac0b3809902b6065c0a2804f077a037c5d4958d178640ec83791590c820bca06fc395028a013c06f83571751037e5da83bd072a4564027859f028a18fc0ad80990bfa037c225841f1f2a0334391847322da108c64544398fda59f21cacbb5077a278c31581670132056c0cb81450bfa037c1ca903b205e41bc21c8b5f115e1144179815507760f2432081c901022c9a21cc62b0bfa18fc5af88af08a205541dd83c90b8e3f0c0e4846100a602048fe8b0e872b10e45e1862b0132056c0a285fd2b12514c39c8483072a2e8221cc04f0b3e107c027814502b602642fe80df08963e542398bc3084710ecac487eb206e0cfc5ac441f82b6051406f8099009e112c5e1863f0bfa202c21d95890fd638245ac87450e8e1de419f82af0cd6104423997a4877b059c55543958ab210e490d43578c82164c38f965b22da1f04065987d1ef10bce2fe88af08a205541dd97dd2efd07e64ba8aca830f2e843dd8ed905e611849234167a02a056e0fc815b02ce051406f88df16e62a744328187077a54cc20f94610e7a05544828acf20ae3f0c9e08aca830f18ac54e8ab911de3af4b60860b0be6) (ReplayFast.packedGroup 6 0xa8c06f9467032603742a280fb0e6e3bd401f85550a0e1414c45811d0b8a055425780b90f8621a46d593611b7e370460483291eca36f2151c8050f9a431c7b3944a81bf04b4081801b000221546b6809901be0be443442319ada4dda07ac0011096006a000cbc105fe0a8c000812d0206006c31c85f90132112c31b83570462064ca60873710be16842c7919302aa05cc07a844706590d5e31b82ff054604b4081801b01320d5c42783611ada02ecbe68b8286c30a8c5d04357909e0bea17fc2a30002006c31c85f908960bfc0c991491f92530439b885f082e16848c9815502e62f04196c12d07120cb405d81e7115222ac81088ff28fa5184604432d98f25b1c5f542ff978208c61188a5307124f7c5e142318c6e0a8c096801b109e08c453784ff14fd08c604c812d0546006c42782fb020635b41e2845711fe22ac17f8c73017608c488f42ff825a0a8c31b84ff17410bee31b880318250a8e0968103003617e404c82a313a257646b6845311fe2e0caa78bc08547000400d85f908960a8c8a495b885472f0400d8099025a040c000838905460eac8388bc28547077c31c880b087a43140fa82a326924a02151c63903be202c31084e109c610f42fc82f3233a003c866804b1dea42b4119c7cf2b5100061198389000204b4081801b21ae213c17d82a317810bee00d863915c62b941f895af0ff508ce1c4812d05fe4dda000c12d0712006c39b800105f608cc427835685f70bfc1b096eb0c6e13fc56740018036166c1ab82ff0036455c2748001065a5bac51383c508d104b64f1812d05f6006c31c85f90132112caf99723245e3bec42583bd03264384a608ea902aa05ac27e839707860f2664f8c372252300a1e1c09907860f243ef8c0917ea2f8433d8bea877b04b400d884b07120f2c1de8bc305f2113a1e5c42117850f266148c2d184e4edc61e43c38832111c61e439796e2304c60b8c1118461b94606412d85f60e5c4f1801b0c72064ca6085f90132112c9ea97231df640ac8c9885f02e605ac8a497fb025a0faa1cbc2fb13c6006c31c844b2be65c8c42f8389072e0f0c61b8c9d14fe553c47f8e5c878702644e883bd11fe400c56443bd88a20eae1e28a52872f077c8dc4395866e462a17dc01b05f65c8c4f142fb872a2aac4f1809916e654ccb7582fb29362d7a1cacaab071220dc529438981322dca119c09900360d8411980991582289c9ef8ae4846708cc6118837150d0d8604c8c2115c620dc542435781322b7446e8a7e865b29a404c8c11106e2b2a17ac6830da50bce0ba898081bf006c42a8c9f150e037c604427f817618d427f8c37190647042ae881a835302ec2ba86352afa23fc48288ab124a47dc0f3418782d65a7a04cc001175e061c00d86390132112c0d4819f2be60bcc17a81df219e09fc42f42f58036061c0d495f305e635b404c8bbb13c6067c5e086390bf22e0c0eb87f72a9e62ac47f8917165e4f24abe845314a60eec1e583cf082e10745af8af7178663343f594471dea0ecc11d8483066a1c5c17a968b1ec50bd626f94dd0a462e5c23085f70af64112179c01b030e17e4aec41a981322f0431b8187003617e455581d105462eecae681a913c635b41798b832b121ce417a8ba92a0215a490a88fd112222a4abe811f03d605540d38a53032e5a4217ac5f92a190bce20d954f2ee106a604c801b030e2f0415195cd1776074431b93d50b3a294c17a8b8303520bcc5af81eb079622a4455904d1e2223fc02991a908ae572c06e82eb126a2cba17ad54f116e4122151c1d10c6e006c3ae884f17863fac36f87af13422eb47cf427f8fd6202c2a28ef483f758f424a8f788353202c0d4843b0b3a18e42fc81fb034209fcc1d97eb08ea440a13fc3312b1210ec1ec9089047622120fdc33108761facae98f9d077106a62ce863909be58f4ab781e1221a58347bc4187803618e404c81a917822f0c5d086370fd6061c555819f109e3bd45dd82a309fe278a0c3c1a917861fac04c8bc10c6e2e8400d86390bf2213c5dd84ff13c607ec20d8b832b121ce40c3827f0ada156c5cb8ba91f8253744c48ccb08e255d213fc7010c6e1dcc1ea8976830f06a45e18ba1003602645e0884f03f6106c5c195890e7218dc5dd84ff13c61c0417582f5089a0bec0c38b2f14a609fc5d4855b09b213ec4948977247e45743b88b9709061ad497d427f978218e42fc859104fe17940d0819b287e003ca5882192a1d09fe3f595d329ba2d7c13f8b9683f702645e08637177613fc4f1801b0c7217e41968b8306ae114c47f88ab123a400c7fd8efb172a07ea1abc09917822eec0e8863700360bd417d8187165e294c0c28fcf1fb6055417983bb06625aba196c09917822eec00d92f72a9e061c45b92f914a50a8e21f819f1df65dec7a6820a8353026400d81a917822aac119c63703a23fac3d78f9f02aa07ac4548933127508c630881f98c6e22ac801879b1fc506a6418801b0c7217e404c83890896405432b84ed10be1e2c2d385a10b1e1e443ca87810eba36fc6de8db71b3e370433683ab099a1a5c6c8824b0d7e233c119409980022ebc04c82a281bf0f2c0ae957d11fe240445588a303ce06a4059805d18c61654889409983f2006c04c885501be294c17c8bbb20762aac0e891431e2223f4b328b2f0462247c6b682fb2c462d7a06fc01b0132))) (q (ReplayFast.packedGroup 6 0x6145c189e3316a1fc22e9c5d31b5d03d607a8bb48ba711646db459387be0c2c29b44fb861e0334af040f58b2603d2096c42b20e503d600d8505178603d400d812d0ba613ea31ac6012dc2014ca398155142a4f54879885b1cfe184e63b8c61193a13d4593460f87be065c300842d076659ec1d745d3a8e61804b70802502fa05340aa8baf0c6207440f588a91fd2174c61d83df0faa183c5af45d38ba62d7a27dcbaf09f61f545d78dc3180e074488792ff239622a227dc1d10ba6454c5e6412d9782006c597812d28e6055430096e107be18dc31c885b0e6e17540e885d903d622cc4cd894f0f5e196425e84fb170614de216845e89f70c14b4b86d91eb250040218d8e825b17544f1885b0e6e07448a98b710a6e52ec5b4858316d503d65218505147603d409681fb975e1f540bd9271150904b62ea89ac81eb29540e8862d175e176452381d10c5a2ebc309842d10b6074407a810309f503d631b86390bf204b43d7894f133222c40f58155301e3f0c4c087a30f420cfc07a899103f518b62e98a848c27221c542460f885a0d6422f840b1e620eba2edc1711ef107ee0fd85e88bb33fa4b2245d38f725d4c88745378a6e1cfc93f8e170bb224ac4d291dc8037006c2e8c5050b9f21645da45bb8c621b0c48d83c509ae49ba2d3c4df2e7d16860af8bae883f3bb420f4533816653a227fc4872ed1013e8dd908c8037013c2828bb500362ae400d8aad02ba006c31b85a10c6e006c2ea89bf0a66216c56e84ff1aa914ce2ea89bf02ba06942998aca8b432ebc68285f10b762b9217dc85b15b909fe5f58ff117ad07562ea86391f3e35cc4048c3f01f651fa00dcb5f00362f020e9c42f2ed105864b18b70812f30848948c3a8037006c04b901503a604763f985a0812f455c42d815d034a07543f98161175e18e42ea948d023a09fc5078a03012e27c213fc2fb225209fc614411d885e3a6c08e8d5883ab18dc0ea8c9f09fe31e22d0c7f7187907560d281d50b372ebc0bd927283ab175450b401b8b361fcc0e9801b165d074e0b08baf0c7218dc0d2843320664c840e78d732e2a257a00dc7f302c22ebc42d85d50bf205740d285a1003627c489489f28037074c6088b7103aa006c17d41d3a2520f240e98c268b434d2442d85d50bf218e421781df1d36420498b85a1081e35640238d7300a620340bb803124d649b49a2933704920ba45a496968b3705740d28c630bee51b45d785d5142e14ce02e85a083ab121429941d38fc606240ae85f7211a4adc44f88a110f2074c0ea9021115646642ed91dd0b36079a2d0ccb920963562299c57b02ba1cfc2d085d9211a227c45089271156263429945a18fe64804419860f211e26822cdc69b09121ecc3db80b70e7516562f8946c837b1f9c19f915a809f06f42c985950b362a9c02783df168e10cc22f83052cc5013e5ad8bb9009e51e45bf459b837a164c2a34595837a293c2c9c8590a0915460008b8a837b06f459745499f86023227ec5fd032e60342e487e70f4a0eca171c62d226108e63dc894e837b13f42a48551149e151c55383df032e10cc81993211f8e598c1059547060a08e442e858f24725cd49e19363037a541c0188fb705360acc171458f8bfa5cd22a8ca4f0aa2151a2a4c54914a516260008b508a9314144b88aaa89fb13f42a48b6f17722d6c8948b7e8a93152427e8a4f0aa351e4553454989fa151e0008b8889fb13f45b98bc316be44a45c1454594ae14ee5228a432252291a27ec505155610bca3c84fd2ed217549c3450580022e3227ec42f03be51e474d9081264217840ce829f10b634eca8684fb94a229545268921135913e60008a4889e71fb453244ed84360ba2275c3e12175136638e8620899b05a4199918a892b0ad415b82b91afa3cec684448381ae18fc9b54471a4f60ba2237c6830da9108e002842288d3417c79444678fe6539a22bc73f280d115618780cd2c05114e3188635173511463a98940889f45949b0444dabd604fa223c703217e0bfa211c4e32475108689e897e883f4b0c208441d8ebe1c2a1ecc3d91cb5056e062815a8837190c39244198cde119a1a9c7eb14790ca61a9832887ef10d4c5d43f187ca62fa1f5c36f30590f9e27c94ce87ab048c67443cf8ef258d21e5c37129e50f1631892868787006427943bd8bfa245203ec3e300f90eaea3c8c7c872f10ec8d9438987b25c4a1b0c3e322090d5e2168c0a865b202c71b432984b63b1a17fc6371bc10be600182408547455ca868f62846333ec662810b2245073631c85f905d20b8405195c283533a64ae14145901a5822096c6390bf24cfc6b98ce12b5207840cd812c823b20240fa943b01f503d631c943d1f3e03d4239926b023904b60e687ed303d04760f184e32af503d631c85f91f3e603c4c087e70f4a262427540df832e59e204cd1711ce100060a280010132112c4e880f50e81006ea868c168003000400d885501ea0e241e5812d020635b406f8001003618e42fc80990896114c11888ff115606a40aa9647023a064cc4581c7293e61e20d4c1031ada026443481e7017631e208ec389025a040c6b68001003602642258ea5023a0be43fc411d81be03d4096801b0c7217e463c81a9193d037e0968103003600042fc88551ada03d440288130c7202641c483cb08a6240c44b823103be51ac86284e30eae) (q (ReplayFast.packedGroup 6 0xad41564781a33a08323b8ca7707c63832101c0a9040604023a8c7a70bd1042e0858d3c812f025c14d44058f4610142fb44a3805a00d42954117822e36ea20ec4a30839042e0858cb88e971d2c678826d1cc91d2e138826f19c91d161628e7c8e8735f41628dbe8e8327842b98bb28e7b100c7c54039894600e239dc6f5059b0b3479242db82660b6c06b4039803219bc01c931327d51c962b98c4c8e1f282450042d98d160b64661470d8d124812385c02329fd1b969e78c530ada319236fc6df1446017c50c46e393b601844e246df80b62a3236ecacf23d22b52366c6ef25ea036c15946bf817202fc50246b599fe34342da8d168d37512c28987368c6b51ccb1893d28c5b198c334872e8bef1bdc40845bb82be18c445590f50b7507be0eb86372262109c4d088ab11ee400c45a81ee809f01742fb89191146013a303c15f03ae18dca41898f133223ec458893903de13bc1e245d1a262109c550453b8c0214ea2c4d43d0bf218e4416453b8326071a229cb5b10b216221e4c1772dea546a17dc0151b7d09fe2e8801a84730b0c6be41d59b7e158c6be409980465e8204bc023241d006e04b801b01322ed2090cb2d25c902660d28121013217540ea4099834a02640eac17b175e057c6ac4099856a069409081d51012475404c885b0bf218e415a8d7d1a120b24bcb8dbf0dde58ac39741d5856a02642fc863910b63e7c7d295030f4646b49b581adae7a4e2a090c00116a206940ae81ad034a0ad431c85f90132141442d85d504721ccc06b8d1908ba07540d2815d056a026442d87330baa035c17d880902424e2a11cc1a502ba141442d85d5056a026439b8239101247541e482b5013217e431c944b267e09fa1e4c1a5056a20248ea9503235a5ad47f0938a85f735846b882c91a0109fe1ac851308ba346211cc5f9287a144c6b08d7113020b1416482bf1aca340425f8d6283f761241138031038507c69c68355044d04b6219845e8243540c157411b8cc65e3204bc0971769038e2c384df2c66431204bcbc30036141442c809703f60744071811b180e1fccb0e8bea8237038c9ea885b1806301c3f994e7133222c417f89ea81c70744071811b175e114c0b28121020643cc42d812d03e231dc31a8c61017e30842b6846325a610ac3f1893683e30594ae48945133217bc45881f118a104b634d8c9c82432ebc0b287d5056a035c42d8733024204b450a86df03f31c1463b412d856a035c38187b92f2234e2090c7d52c7e181c507411b81c60ad42ea885b01ae1ccc07a811b0242281405f87051a6504860e886370e0657043f994e7133222c44f8947302aa07c4501411b90b6175450740f581723422071d3d510b6455c07a80e3175e1f54b1f81650d36181c50840e381c603d69ea811b142a180431d86570aaa543405c812d05ee03d40908c1882374f540e886370fe61c0ca7395c1133222c417f89f121fe51ca071c6010c76195c2aa950d10b64f540fc8a11190a02e409680e316e251ccb70815500a6079c877811a83f3216c9ea89e10fe6180431d86570aaa543442d93d503e602e409681f916e2224cb708f0d2fc507ee52181fb04722ebc0bd87d510b614ea11cc1fb056a175406b885b0e66182436f89b683f707440fd862d175d07ee2fc85d510b629fc31d86572a1a15544db80f514e9075699f835882c3120c68c409790b207541e48161012e07ec55c82b50eba1ccc599947912e22f3413f8bd9084e121c73741fb90b630143ea82b510b61cccb1f92cf17d1025e0b083c903f608e415a875d0e662ebc0b287d5012e341456880bf0e0a35d4c3d8d3884730ad43ae8733175e1ee438187d51d0907ee0fd82fa82c30f24300863b27aa543432b855502c208e460387f329ce263c35a9021032651e44b89213179508e636681618c0218ec32b85552a1a455c5d781610d7e251411c85ef131e2b2c62b8193242505868ab885b02c21a6e4a285ef18b90f2615a85d50132216c1e480d70e661b7434d8ab713762ccc36f469b856a02642ea83c901ae216c39986dd0d361b8c4e08ad10e0a1b7a371c703137e1b7e05c8d328dbb0ad4a3c8d192716116c6e7469b856a216c1e4873302c20ad42ea80d710b607ec56680bf0e1234ca0fdc85b03f50f261e48c0707921b34300950d0e6e15542ea869b0d6b1ad44dd46cd90b62d721e4c3c90d7f2b8c04bd47912e2025a1e4c5d510b61cdc2aa86012a1a0f2434d89bf0d6b1fcc552881e8d371cdc2aa87f329ce263c0c9921312e251e481086012a1a4ef20b0cadf28f225c40b043c9955207eea3c897107922dc20eac1d503f518263048a810e1229b229dc2b50e66059429d8a7f1aea1826381870514e107ee0fd8a5a8a771ee454241d58baa075442d82b50e66035c50e82b5013214ec9c58433202a067ca3d820a83ab17540ea89b68a774d2429d842f238d075605c82b501322e4c2fc885b0baa18e450e91572a1a0754935950324da46b43a887671a125e6c99b84be825b07448e5812d11521824ae7467b829a4d8a0cac0c512fa06440ca910c83b30ef40ec4607856a040c05c8d5f1a2e613c9b140f583a2038c8e2889111265a0c45586072b9d006e5af801b01ea14145e18bb5190205740d281d10b2a1d0c4af896d175e105c45488ad116618e42fc8f111146266c8d4894f0f5e4cfc2ea815d01ba) (ReplayFast.packedGroup 6 0x4a743fb92bf22aa207405980b7016a1bec37e8a411316055c2fa862b0206191c5a281630c7e2d0cb51805d08c247f4254848910ea250a3b1c2cf14a62d644f1904712aa228c21b94d306161d8c21b9769077629c4a6986bd26420c2c426876d0312428c5d78b83174e4a04bfe97ff212a4cb484182a506d23bcc2f08047233a197c17994b125e20ba23b6c4372ed229c418594d3181a2c14bd992808ec710dc4268bc1208e254c80188ab0c5628243fb9185175e20746cf87af0c1a1db43b180f11b7a1a846e04b5994a60b3c4268b5916b610dc49189f296b7274c4ac8a1496b30b3c21b892317060b3c21b89231b9e4c84538904712a622ac648834d0f4a198c3d4935b24b6609c07886190c3a082c83085e12086262a49ac0251269248ebff8923174d29c61eb9447086e534cb9442cf8c8e0b3a4a1c6371285224e1f4889291bf028446f455789c65a1a1edc3db14e10af615e85568af7040c2bd403984e200e2101c04704052d260d09666933761f443c443f887e266a49ec7c912791c2e091870a968f4384c2e470d8a3e1c3258cd7fb02ed2c3e1a78f7095ab00347c94ad19fca4a32566cee328351ca6313872880af57cc02b4a73994e32a201ec03d1bbd266e0cf9836846b096411a48018f5e1f344cd46b98fee411c4a988ab12a223d42fa81d72c264554c1a80b302aa1ae2210c221070e00ac16f42cf859e2eea17bc55914e50b3e42e8a5305ee2b345e1904712aa228c2fa862b13c610845b9927d0312408c57b8b8307c62a9402981ab02aa057c1678bae8843121c8238953115640e440083d7033e2e0c0eb8ad115ee0c1410b84f30e2a5484a2a80b30cc25d642108bae95a315f4243904712ba226417e805b1d3e4e3c06e8ba1041a1cac30f90c7227663a45d74acdb1662b3217bcad1090e278c5978ad501720bdc9c88b0d81ba4cb256ac9e317065efc5974ad195a22b365e1904712a22dcc8118b83090e5ff499680dd15992b468238951277658dc06e8bc3159b115c5d44ac98aaa15c409e80cd14dd2afe17e8a2c853b1fcc0eb94891fa65af41fc83250f5e1bec14e90f686af067c1ab90ce954b10bc10b8305255e3ddc0ce90cc954338e40c1d0df030654c254ecdaf1b6e0e3c6c8493d88ee615224ec15f078a24f424e81aa929f4274898493783ae18dc21387f32262268445588f72006447c95f8937129e207405a896e951b064c96f4a75869e01dcc144a71832e05a4199972e94cb064c85291d50385292e07d8049147929164c798231331288e15a8a2294872874504c5ed141128f6a4e83b69447616400a4a0982be2772502c43314030fc48a649f788ea5a8a4fac15513bb5ce4ad249dba25e2b024e8c193217127162f996a4934b3fe4b6d499d8c52401221dc43b3075266e7fa8bae9317262c5d74991a66a0a6a4c6d6e512a2254c788900324325b6c5b8498b83ae436a266c3db0fd610fc2668f432bb51836104820b0bc218324c3d767304905fe0aa8173249605fc5d7495b8c6e256a4c2d0ab05fd25fe0ba86e78bf61b9a4bbd611281d25c6319924292d703c47f385e50415062e2fd818a92c718fcaf2495ba576254c4559003213d2566b6e90469293402c6084945a2be2eba4a1c7f703ae23ea49fc1d712ca2b14616491faa4a247a027c461009d0116022808a9277010c04749378ffa0fe2022c041008a3bd249ad1e70f011626300863902e647ec2c449338c02495a498d10d0a4d24ae300921e835f01840d74929996a36941358d78924b191c429827e92473c5c996491f923e512a490cfe10c41247e14d829109761a9c07f491b8b3a5cb248bc0bf0ab63a3c0998d36922b49ac3aa456197c22fd42b08afe9227216c28249078c8e09fa280c6370a010b5e65b82d71b6524166608cb105923292481c0151981240652589f900c226da47fc1850bea469a16dc51b05b523be32f88ee91fb1c3c50548f993f227dc50148ef8cca1cd2473c6ef05a61a2c710441980321062470c12319e923166dc88c51af9155e62a8c5918de155c63f48dfb09e0792467ce271ac616d471746e5a9e21cba15ecc4b0dc9043e71582bd1bfd042608788cf0211043e0878cfc8213352c0848e3c916b1bbc45a8fa8821f34840878d2e91bb002480e453d8a7a47aa467c115020e353245ec42d055922d6402973c916333c412d8e6491433ad406b489faf2e342244bc24f1bf5224e02181b907be0704aaa488b8d0a57e23a5c74b1c7e38d41398cde820b041465c48858d5a3e9a43cc0032f3d21a615a82ae90cf00b4c2781771c19219605182d1254521562f98d1a820b34240828d3c9073009ca7240d1856a034241bd4ab215d20d630c97a4906709746c84113997234240898dba90373f843ab8fbb1e2e206a416c229044e198475d481f8c2e47ca40dc6ab0a9915ee2bd89f4868f4e841a3425184a225ac70a4251903609447348df49037331c1278ce4902b37d41288e148dc75ae437189ac901b203473a84a519d9203624f84a119e11fee3fd88039bfe331c1398df48ff71fec133826919e11feec4f8e64857f38946fd82bf1cdd1fe612182410cbe000c11547f18482090c0048f2c8fcf2eac55647df9a8e0afc6a447dd973227742b38b9c8f8b31dc6308c9301ca32223ddc009000a023a3d3c63f0d051e8640895052a6e1eac1c08f548f37)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c5d7817b1fea1ebc26d488d900a05745968fe1055e5d549938b2f1d96190cbc881e68f83190449e95bf130219ac36c986a8d3f190438a869f0cd51ece2be8e9c8ac322345e6404f809e2f0226dc56106c5013e5e188771076294c82389551146254c80188ab12a2249c2fa80770c5615140ae9297249e165484c96bd1db2079c3d98baf0166013c3ae87af03be2e845b9905d0f82433c5cb8ba901ba136a027c6fb0f5e191c5d08bbb0c7e41742be8b97009e5a8a43bc07713c516162c29373187916168238953200622ac2fa862b17b61e0476d89dd2f124afc8c28baf17de055459d80b30f5e18fc0b185cd0e4616145f1846111c62fe241dca530a8a4dcc5c1478194122f5a3bdd37313e51ca60fa97b68ac3086c20f453982ca608203bc50514a614e403b82958bea411c4aa88a3252e2dca03bc5010a720a5421b885114a64c84426814300ee077cbff90952ffa4cb499d97170e7217840c080dd0ac21e045fa872917d515865d7817b02be21c46a9838f179901de280829510a2294c42680771806301c1a2c5f517ae31145f540778a020a544288c03052a14045298539270a2134603843712d64c841a2904712a622ac5fa856500ee16646e28dad1b620e2c5e38163131501de823843712d6255448c8bd70ac225649ad831100ee2cdc0018219255d14e6280829510a2294c21b884d0286191c3f5920b22d25dec80a93bb2c6e073c39c877b01ba411cc498953115614e49b9895f185e1ca46154539a08e254c4558951124e17d441d872917d22f3c5f6856513164554bae853890772fdc41d8bf28a731ca429c848517bd20ee5e88c4517c91e0631f8ee7122a4cf217bc7810ae20bda3c0ca6d0aca29aa3bdc19f31264eec076861d202a4c8488697451e9a17a430284750a561dec37494b926cd0a7e4aa88a30f010a562828501052a215c3238a530a8a0a7c217908103024ad41dd97f6853f411c4aa88a30bea4a5c9b9829f16c915162808b5e853f411c4a988ab10ae405481981cf16be4dcc4af8b84852b151414f904712aa228c2fa82950a0200045a88781a52e2d9a2a2d0150a020a5414f800116a2115e9b98b76853f000452482958a8a1404c648457053e0a548238955114617d441d87808a8b1404c6484570a8a0a7e0ef842f100a5ff498b829f2032103cc0287a50dfe54a4bb491eb2eaa4e1a2a2c5010a8a115e2809015277658dc06e8a5308ae2e049b98b5c88af0a54823895108ae2dec9b98b5690eb411c4aa88a30bea20ee94b879fa6e630323c0cb4d20462d3a383d04712a622ac9b9895f18711bfebdc829e8dcf467423b874c8d2b02cc76e91a288e33ca4238457f8be627d2280c0b70a0913c619a98ca899321445e241bd90ae2cc205bc0b7037a0d5e42b8bc086033c6cbf341bd816e21445e18357016e21d452984c9042e0ad4217831307c6411c4ae889912aa228c4a990030d86415ca69824b0bea077c409875d0c5600043f981bd154a356c02984f116e606243f19323035606c44f18155071614041c38ba10f5e1f1c3b188170f3e107c18086ff0e0e1a5443b4501885e077c39187c12a42031c06788e10f0113c610b83e3175e50c42bf883a837b06f41ab44c9885e534c42881df23922f0c8238953200622ac4aa85f516e606243f189e3165e02e44c381e717425a840af889b0f5e2ebc82e87c125622e5a1abca53016e13241ab8af7208e2554451831709e10d5e1ab8874899302dc26488511785132605b887514a617d44098647106256944aa88a309921b9c280835786ae2dca373c42f2fee453484083bb019208840c081b105d2014caad44c994a617d4ad28955114621d41ab84c916e6140657b84f1911a278a264ca530bea56944aa88a30fe620c443a842f06ae060c0ef88130c8e5fdc8a69081077600142f0818125a2428c1b6836b175e172c82f84c908c22cbc2808b1089931b9c2e58f291f0506f61f18875102647242648389037a1ebc5d796cd2fc1030631587f7208e254c801881d1156254447a85f513ba05544ce87af2c26075c3068381064a0fec16080c109e2250a1f6c3ed230921d605b885110ea294c5c183d72e5521d605b885114a602dc3ae887514a6204c3238935090e5fdc4ec4935a08e254c801895111ea17d4409864713c627748c297f702aa1ebc20b9711070121d63068b828ec715cc9c7460d8bea18ac0eb87f71db6535c82389dd2c261ebc4a8895302aa02e405a838111ea400c192881d12de0fea1f6c4890f5e05541928380816f02dc5dd42cfa3864aba05bc0b7059e21345e040b7816e1d8c08182cf086e213430683e310ea077c5d3880b25020fb455282a7054a01f419c86cf126a2e9c153928106721b3c10b83871e061f3c7878bfa90eb1d8c05b860d0c5615f4b6f89531156400c2998b828c1b1d8c3068af70edb0bf40ab46fd8f9e05d41c3460d94a61d8c05b82cf086e183437e969705d6016c5868e9e8dfb1bf417e8af68dfb10ec5508b728c1b2e0c52987630afa5b7c4ae889912a6400c45580b7059e10dc3158a09230a2ebc3d786b90c1a0bac06e811f00b65a5a299d2bf0fee207405998a68913075c95f87f7103a14cc1fd415788ba367a05bc2cf016e10dc4268157124630ea0abc76312b62cba05bc7632576255448c8953200622ac4a882cf0afa213431597bf1662) (ReplayFast.packedGroup 6 0x64c5eb83ab18750a7e03b9479053e2e0a1d5d31f068b163c5d7429f853e01dca3c8b8300ee064c1f290b9175e00a42f68bc30c56253c5b9429f80522f0c5af912916e503ce10580f330610a6e50b912913e1077661d8bd7023a3ffa0e5c077032618ac0e581c30bd605547ef41bfa3b22efa0bec02900ee064c22b807703ba0a7c22e829f061601dca3c829b037e00a45b8817d08e90a7e323807728f20a6c0df802916e211d4c648345006e1b64243819322fe4c8410586bd0c32187407680f1053e25321a2c07700520a6ca3c81bf16e211d424498c908b245fc99083450c320eaa1a2d17f0d7a0d144a64489832640acbe781c30db20954237824088eb2bf45929129161106fe03b8193005206fc22bc3e901020c4491a848708ad11be001800b1631115e105914d00623dda0dfc07703ba06fc03b98c90536191c2438037061651e40c9917f2642082c30c861d01da03c414f94b11e010a7e7ac94b102824c542d441bf80ee077414f845d00ee0a6cc648029037e121c8bf93210d7a18641a283ab129a2bea1d5c1930db244cc3018456837f121c14f807728f2064cc2c829b319200a48bf932104161af430c80dd01e21d5c1a283ab037e115c4a68aef15ce4fa47238e31056e381a22bc6d922ca4b6423787ef26c613140a043ab80ee064c89981c50db217f45d791cf129a2bc21a2c61f0c324e349b2882e853f01dc0c998a9053e04a422d820a853f0a7c5e1417d853601dc0e196590052064c0e585fd2f9e1b640be429f80ee064c0e585fd053e2eba0bec3ab02fa002c1a243ab80060d161208d8e853f121c10580dd01e2473c5d4429b93c601dc1f8988e852b1d7c72741f5ae4e3d64018936883bb121c03a914c811b199c8de93a0805301dca3c819307be10cc819820b039e00a4426858f175e02340ee8b5e811b01dc01483df099a63aa014c0772066073c0c9843304160f7ca3c8029011a215c2c78baf03bb299c29c8c3a811b01dc014834f0c8e21740fa8baf03ba02320fac1930866082ca3c83df2642600c0249031052a40ca0eec0772066187c0e794790bda059429c8ea71fee230c4a987af185222ac84c9699167d0236014807703ba10cc818947903260234a608baf0a7227ca014c07703ba10cc1ef802903ea598c21983df03d30c4c22f402980ee064c219820b20624c841ef903328f200a4c01804903d20a5685d94c1278507a6315807700520a54219947907be4c84c01819320d6082c81981cf175e3a9c4a988ab053605540f4845f1eba0c1405c8b2a8537064c219820b26423f1c91c83aa852b07744ea40298c8e01dc42e81dd005202320fad0330c3a064c2198fc704160f7caca87950626292c51e87491eb900a60c984331f8e082c819959502de00a2046c1dd2066064c2198fc704164c841ef80f3149500a630e83df038e49040e185dd0c060edca64803f27de09f4525808d063a4f2c014909683bb10cc99083df28f2064cbe78a0528c6624cb31906b0396070c01580310622541c14d814106961e44c5e40778002013c2a28077208e07742fa829e83bb013c80a854500ee000422b407789f2013e5298545009e21342fa904712aa228c94b829516ea1514529904702ba01dc0278501086e17d44aa88a3252e0a544f8814303ba21440ef924f2fda3b6460992fd03e90a5680a81dc83eb1ca494041dd8a02013c21b884d0286294c03b81dd10ea067c8f6877b03ea4dcc0ae8ed9185107d60fa8baf208e2554451815d1ffa21d49b98953115630ec31f885112be073c58592fd1dce0f74279875483eb4dcc2ca8c3a83bb013c4288a53208e25544518501009e213403b89eb03ea158434f8c0303ba411c4a988ab068a2f64be58bec83bb411c31581dd02aa11d20eed697109a10dc14a8baf0c7e411c4a9900317ae301c8c287af20be17840a1843f108e1ce414a8baf0c7e15f48238951124e2d840ee92fd0c4208345fa84d7234107768238953115617d431581cf03ba07b43ac80b305ca1becc1a8bd688eb254c45581eb03ae2f5a21fc5df0fca3e92088cfc30c7e417c2e685df08ea211c8f381110a825b5a0fac50100ee294c027884d13d6411c4a990031156254447a862b0d3e10fc192874f03ea30142448bd483eb013c280814314a6213403b89eb23da136c34f874f087e07d481986950c320774b7a8fa322f61d649aa82de8d2b1d3c426903303b63c7430c81db1f6e59c4918834a83eb140403b8a53009e21344f5857d028647b439c84db0d3e1d3c21f904712ae25e42fa863f03ea05547d1814d12c205dc82e86630cce4d5406780250da60ba4c2386fb17ae1dcc4ee82fd164d07d6280807714a6013c42689eb0afa136c34f85010c7e013c0a191ed087e1e743a784370fd6294c03b81f50eaa4bf40e781db03ba3c743ac86948e9f117418298ea83eb199c3a781f5069510fe3f5819f086e47e41dc934f087d1a5631f85cd08ea003c34a934f1e851a562fa96c31eb21a54170469fa08e254c455862b0d3e2f54bc48b348d3f411c4a988ab166e18ac4ad978917b1136e5d782958f022d82027ca530a8a0a5441d8433009e077c402840f067e10445298545033e1404823895311561a7c153887707ba13cc26d48778a8a294c823815d10ee25544518ffd15ed1a7e21981df100a104486780a914a601dc280888c89b7)) (q (ReplayFast.packedGroup 6 0x17b4315815916722f0a0acc45716e62ebc2f6862b0c9a254c361839107ca0564198842d07f254b40bf97e080fb2eec22b81d102b20e4415090e5101610c400e8baf0bda07140c68345031e469c03e80dd06562e8203ecbaf0bda063c8d380dd038a00744ad862b165e07442be928b12aa24640c683e5172e2e8419184df00be2bdc03e817f1e05017e2be82fd00bd0d160ac8391054243945b942a188ae0e441508158831b15f42f6862b0c9a254c48e818c8543191c3158baf0bda19344a986c3068a0a820c6c0bb0e0249340c642a1975e01de2f683aa80bf017c35d8077278e12aa0c6c5ed0c5619344a9900301761c0428191d7118505665af8bc1003a0e445d783e508ae2e0c2f6862b0c9a254c45582ff03a25fe48018951124e23d4788970d13ba1fdc76d946f257e1ebc3da87b102aa05643fa80b507020c941fd82a111aa235c435886d09ba063424591748723115c5d7801d1d4e17b41c88a52878b295c8978a468723255445189531156254478881d102be06148d496f92eb107763219654803b115c5d79265003a2d7a0d5c0c901864b5ca58401d93c600740ee8851175e115c753895120423c440e88857062e0e441f296b308be105c0d594571d4630821c8c45710ae2ebc2f6862b07220eae1f68bc2872310b45d785ed066223b41eb90890c9a254c36183f90d8a54b4bf0939b006209140bc819b1f79007600e89e2868b0f94198842d11da42249599041032e0fe43628fbd10ba239cb178ecb06f6037a073c331085a0f5c84490412e0a1b1200ec3ab03ba00741f28489175e115c0e881ab29a6039a0d5c41708624a2461140e7975e3a9c4a88f1103a22dcc75184171786202cab38a9c803b07741d584c5049612245d784571d4e255445189530d8622ac4a88f1103a217b4246818f1d46469c529815f1fea5d641e2887103565db400e80950cf20e4424e972510f621f4444890d01ce0d1423244c588ae2ebc244848d031e294c57b83c710e112367538953115659dc52f4489975e3a9c4a986c30bda18acb59848907f30f5c19883f8891310b41eb8647087621748888801150d10ee1eb843a87f30f6436243ab83ba115c1d583f9175d11d60138025070d0fe62f683eda90a2dca1d5c8310c8e10b41eb96b310ba44444008a52864f191c409885c83bb0eac428832707562ebc1f688570bda07721f6c32707562ebc1f689d910ae2e1442b83171d4e25448108f1103a2191c1fc83e52fee105ca2b8c3c87f30474753895103a217b431588fb12aa228c4a986c31156254478881d114c6057c0c291a92eb20f140d580dd016613bc02992ab18510c9e1fc832707562ebc42884c487f30eac42b8327175e07142f68aad28a22a6a193c3ab10ae0eac428847508ae0eac24483e5175e191c18b97f7082e44bc6518ea712a6400c455895111ea44bc0eb85ed0fee4afc1938d9f07f20ae45a544758756215c22b83ab175e21448978a8714122f121fbd7271072070a1d5cb8308ea21345d784750756135c24685391d4e254c4a89003115623d426d83f71805136e75389511e22486429c8bcc87ef0fdc19298d5180d123623a83ab175e17b40e2848d156e514426d448d89ae0eac23a884d175e07146828ae30bda07143159451230a26ec4cc90571272192c32485b70aaa15945588461091a2aca26bc3ab175e14e494d8a5a875711d45d783ab09f2140475389511e2248645b8884d09ae283a280c1c515b913e65d7884d14fe28245de44db909a2b7a1d5c475109a115c5d78ea712a23c4490c83ab08ea136c4f884750756115c26d8baf1d4e254c455895111ea400c1fb832531aa279226dcbaf09ae3a9c4a88f1124320714323817f30ea428436c8dbd184213dc35d8c1089af191c21a90d52c0e534c18583e5175e05fc0e1868d1f6646f4c7044cd838a2ab21d5cbaf07564a6c4db43ab88ea21342668baf1d4e254478892192536297c5d78ea712a622ac4a888f520060f5c52a85ed134a0eac52044cd88ea21345d781c5099a4a6c51444cd838a290a24ec185093911d623a8b82898b44bc29c8b62895b12b4724826d1cd511d623a8456891344bc4f34475a25e2f0a22bc1c515550fb60e28a9e87570c2c1934345a1d64822193c62b07da277214fc165213107ae31587bc839715ac9a641c580521412079d35705d101de32485770d761dd2014c29f10a2072c014807703260a7c21b820b2fa2076c0e78619109a51e43158c3b13e630dc4ad92bb0afa2cfc4a9895d115622641938bd707564c7c1f481eb175e05542fe94c101e60712193d4790326082c06e83e508be2a3417596970c06047c02f8c26839701dc0c9829f086e082c0788029109a51e461b8c2d1402376c2b28bd7175e5b248c64029853e214403b829f03960f945af97d10c3a076c30c80292ec60c9c1a2807703960fa40148b71160a1db44f84345853e214403b829f2fa200a40e583e516be18740ed86192ec60d14193c3271b550d1603b829f086e072c1f28b5f005221345b88193041603c460b8c211bb615943128bae839701dc0c9829f086e082cbe88345053e01dc0c9843704165f4430f802903964efc54e41cb80ee064c85c8baf1d4e257444c829f086e117c175885104160374be881cf00522dc422b857d023e014c0e5434596be14e41a24457940227c21d5c07728f2) (q (ReplayFast.packedGroup 6 0x2fac5e6961d23ca10940c78b3713d6215401b846082230f7c89587f703a20074088885118f258748f28b4b142e00dc631857f2175044600e85fd2256074408883f903962e82088cc9f16aa31e2070cb83225602540708851078903865c1809503a202d42458b5517d60594537409583a202d404a80e1170644ac0b18111174247944288a1682230f9400e81730bfa0c5c8508ad128b63ca420b96fb0f5e04420b1c64703a200740e2816302ce072e5aa91e5141d059e5018c731826407c95d416387ca05cc8509875306636bc36c84f71b7a09749fe8d9081c302548a2801c818305cc2fe80df032e0f943f5843521aa267c2788fbd048a58bc48483870f9e123204ac0b502c62e0c04a88510182038453740c1ac2a2dc45aa8c12812b058c4288b83012a0304070cb5514a1030605a8b83149a02561eb87f703a218ac2fa9613030a411c4ee94d7234e25444a981550f5e025447a88ab20060bb440e832507f60b047b988d523ea038460780c082c72e0c895816307ae12aa0b1cb83225602d40b18b5501822a1a0b1d12b18f104468c294d71886263a085d057039502d65c180b510a2042a05ac01d016a0a340b3862b0222129c7e18155209e22bc455842512a64aec5b8411182ce0a840858111003a18fc31583df086a13f40aa904f1156254c95d8bba82230a8405a8382821702d424e828c816b0a3489582a102ce00740b180b5021617f4254410ba25621442c28a86816b00740b38163016a17f4244835b27a21ebc95d905f255a254a05ac0b526e6294a05ac2a1003a059c146912b078a02d40b1862b08c242144a88f1124322f3205ac01d0c7e050c323810302c61fdc0e885b30c5610d48e88b53210a15e42f9895112a64dec32889dd0912535c47a88ab02aa1ebc95f85cd016602d4239835307ba117404881570222042a1a9c5e10ce610d4a838353064a1e7435683fb0cd63dcc3cc87bf11a90f16c2f8c08851b071454f81c5155a0f1400e85fd038a058c14643c585420d160e28ab926e6289a150cbc1068a0a8400e85fd02e63f0c1e28b83003a44bc254c4890be6214463143c5803a05cc2fe8fc3038a2b1c0e2828d851a12221a2c2a1078a12a41a28b84895313341e2c167054212a45c1875d225e21441e284ab950e585461143c587ae18341e244a9838a059c1508ac7038a040c00e816309520f8c9c986df197112a60e2875d0c1a289a253cc9d18c22714610449da25e328a150cbc102ce007431f82a10bfa424c0b987af1f860d6c5c1448d886a1faca2990d501be267c358888109310d6e244918527a2266482b92ba85432e0c00e98c902ce040c315816305420d6c2468a530bea411cb09818512a602cc8d388ab2006037429980910209123624685f52c2a263459e448d94be2614520435b803a0f5c21a87eb14a636bc0b185f513ba1224a6b8155034e17843d78cb9076e37dc86042a1803a059c0b181c5020618ac150835b208e254c45590030a661b7c3f0435b838a289a150c1c50542584c05c8a98868b44bc26442ed87ae0e020b3c34510a20d141ad8b83003a17f40e28167142a2b8c64e897507f2318461085f30aee063c212888282cf00742fe863f05da058c24485f313f20fe40b3846192922f821fcc19721aa1faca4c8f9c82cf424c8a287af29ae265c0b342ed8fee007431f81c50c562b744df8975159617cc324857712a2254c4aa8927200624648c296db103a1ebc54c86fb0cb2033418584612bba2b4c17684a9094e014c3af87db026d0d6e5c183f909160e0c00e8163172e18ac2f9864913ba535c4a8895311ea22ac80198d506b62d7a245c1c512ca29fc3838c0287f3122c0e28965091a0fe4c0d8c1a87f307144b2801d0c8e058c1fc8b9707760f8c2f985d309ee5b94212895514be228caaf448d97820f5c00e816307f31fdc5cb83f90fee13a43158b970be65b944ee895112a6055447a88ab20060e0495f91151039122e0e2801d0c562b8c56e8a27137e1fdc0b185f5208e25649b98acb133a254c54c8ab90aee1ebc455900306161ae429983d715223b4c5604465838a288455792a715790d1600e84650bfa0d1450b8ca3187a25d463185f30913535c49789dc868b2e0c00e834508ca0ef431f81c5225e2b8c4df89750b3e0c5c56585f309122ae48948ac107be065c85d819512fa05ac09e815b01d61bec569855f306912261f2914529b111961a2875d038a12246518ae5187a2a1c9b99615181211946114489868a2e0c0e2875d0c5644bc5718a270bea4dcc0738ab908cb0f5c06043f98be61ebc4ce4345803a07143158345142e328c64f8ae5187a058c63185f30c9215dc4ee94d712a2254cc1a81550f5e3c4447a88ab20061c0c82f921931aa2d2c2fe8c2306b60c2c5438c0907ae1ae21a2c457053f44bc5c14165afaa411a073c64d12a2039c7f491cb1819039e563894f158101de7f48b82803b01f45d7801d00ee039c40285ed0c5619344a988ab08ae07445af8165053e3fdc46187af17425a6459740e796be14e45c14077975e17b4315864d12a6115c1a2807d109a1b0c073807687230f9410b83052492631a1a2cb8308ae44bc03e832b909a2f0a150c1c514422894bdf8a1a831b002cc0b407d975e01f49328baf00fa4c7c266407d96be01f45e0417f96ea2ce45e2407d80fa21440acc457175e) (ReplayFast.packedGroup 6 0x17f41f2803708e625340dd8075037210fc07191930c2a188c24488430bd23d3429f824d027a02cc55581d12d0217cc9e8857118a1122692c85e3279510fe4a6806900ea42bc7bc94ab0f524d042d482bd04990d4e00e8b1a85ef325c9388bfe83171314428853909b61174218880b0a06559c57b848b087e0fbc282961f05ee587c2fd894d093a4c2c85b835306da0dac0c5443f898a214426d845d0862202c28185fd07ca10fc2444539803a2ed2239c5fd08e510fe2fe880b0c7e4bf427e843f03c206ec246c1f51299122e2628af710a210c44059567176a007426d845d091a210c281848b07de1414b0f85ad05ee14ce2fd849d08ee43f4265848f1de5141604889011b1a32fc12c8cb28917131442884db08ba10c42fe83e509fa12262448473891611ca281c009000a53b227ec3bd09fa2534a72847289fb0ef42fe81bb13261522246c0fd098a10c44059567176a007492c848d07de2aac1928bc0891b1f942f185e70bbe214422e8431101613141f288f1054a0a9c85684fd09121a3c2394489893a123424444fd877a4d040b581bb2839136e36c85fb09b513e66c584f7925209941318cbe89e310c4840932d2ffe17840ce85cb0dce34ea277cba7054e214418597fd21025ffc3aa85e1033a197c82f94b106a5139e02d818489bb202c21882d70fd21a149cb92c70791136e218916505ae1fa4a8e90b70d05135e17e89d684af095c6cb44c9ad762a12262c4c910b213145da44c9898a0f8c00d8c25098b0fa49a783dd077613141f4934f07764bcc52944c5838a289c96692b4895312a4255d047144d12a60e28955114628742fa92971581129e99f8f6f26791276ae1950e891b18fc85b90fd1f2e0a9400380d301e61a1c1a9448b9eb25c9ca7285c7000e3e5c85b44898bfa18fc85b84770b9605c474994ef01e511de2448477005e0d4a244c0d301e61a241a944738bfa3d6432c85cb216e05c4b4e8e92854343f42fe86590b923d64019920305be0a841704469803a0a2c230c6470bfa217422bc1970fd63e7486a4447adaa14d219fc33f2a59038e31f80e28753066cac242cbad2e202c21882d70752559c6c7816705950ea63f595892dc6115c935950302ce1d541ae8d8f07524fbca6e844688af429c1658d8f07523e749f785fb088f09f4c4e42cb9eb20b2c87e85cc8517026c52981d102ca2d7a13ecaff18061aec5f041cb85ca0ba415282a7043219ac4c484f282cf0b2c79a409b82ce026a06fc3e502e617f419892b301be0df48fd83892829030600e8095064a0f9404d80c108ad0726a5681730bfa424c1c383810c2e088417692492b090306216814481370c941f2801d02e617f404a805f319210c4060809b03920a2c223827d153a072a223c3e530650a2e218945a839300740e487af03960c742308ae7139a111c59041cb83962dc204dc0c1101610c41f28173295a17f41f898752142516c87d92410516559c0e492590f9e026c115800f1b1e3824573863f164636fa0e5c9f112b62cf20e4c38703960e0202fc325012a6324234830515ee10c4405801d01820c2c1828b73031e559c17583e5101652b40e2862b13c62eec95d857d12aa257427389191132037419181c900a601c43b18b97174217cc26f805e88d30c9404a864707ca548a0e4c80b02e652b42fe922d039252a42f3958524b23b7c11086fd06721d3216bc6d90fd2197c16b44618862202cab389e317760bf471c4325864a059e0b3845790a20d6e5b9915317850c96529832507c60eec009862b030a0d6c57b43ab8bea0eaa192c01308ae294c0e8862b20fa404c20b895308be22ac801831d08c2014c140832502aa0e1c59787af103207b41648d7c88c332e4bb281a71b5d115e529801302ce0fe604a86472a465a5c3159843030a0d6e02d89e28543147cb6a401382ce074404a82a100260d6c31583bb00a6061452943839b9a365412c8da286b702540b3801307c60d6c146880b2ace055c6c88cb904ae28b21adc62b202623fc4a980dd1156074431581ed08ba416217bc37506ee0da485b967085af1fa47d6818a830b17d40c288a72025004e0b381d1012a004c150c41708620a82009d4d3012a059cc64880b242e559c00e83f90616004c16b8af71b1e60f43dd838319850b5e4059567003a0b5c029813500da01e40078e09299618fc17b42d785ae60f454e8a2e85af2bdcc2182d680270c2c4059567003a1b643f485fb0cc21f3c34286830f4e43f415782cd1f36532c350801300a6131c17bc35b05ee36ea009c34f00250fe604a86472a450e0e33082af21fa0c04205435b8c5617d48098955114606140d8984315ed0d4e16f82e9054e1cb2192c5f5030a41d480942ed86de11a42e542c183a20a8683e828d910e295a0e5c36f2f01059e04a80b5003a10b41eb833121920ebcc5a9041256623b4323816708be0c34189878d0f2a1e4c7988f2f27b212fc29184cb1742369c2b988f882cf214400e842d07ae07440b18ba1028a2f0cbf88b2e828b410415382a5066205140b3837d06fe05d40b687cf1e89059e82082a50442088c4c486b682c70f5c2168331316a4104959859f100e04441c48f1b27b1044629192c90a490386b03885d220e0c1421d40b5803a0254323885d071210ea04acbc108ae03845c18095016a04440b1900b16e5058e08887f703a2)))) (q (q (ReplayFast.packedGroup 6 0x140c06996c307be405442683bb175e3e0c00e82d3045a586c3a987671b1a282c2828a788233011c80a801310b20f7c26283bb0372004c42b884d008e21641ef8ce1100a5a6421684c5038242dcc5a840b1d96046416982d52a6a1c541cf91e128221ac496598b7051a3e0404882a184fa13dc6c2428d803a27a45fe8d2317cd07060098859008e0f7c42b842d098a0e6408c86410a71046640296991d9603bc208861d0a72129c2ee85fb0db216c42a6848a81df0b4c7c1404788ba004c42b804680975c1c0794047898a2bdc262804728f20fba023c4c5023203bc86f80130a6655240258047109a116442c83ef0a7217f423985e9031b113c4a6411988b2004c40284c507de216408c840b11e21e9415085388233004c26283ef10b22134402811928121d5c79987530d523eec7ab86ab038242dcc5a840f0a9a078414687d70bfa11cc27e818d03520ba2146c8052d323b2c16985b100e225320e0c349000e064411685e90382253208cc4c50026201408c840f07de02ec2fe953108e6078485b82a7031a44ec17487c90f864cdc335951525b21d9c5dd418d8bfa2014393872b104e42a4b9b81b7037605c481e94a52b09046626284dd07de004c4028503017611cc08c8827215254740dd91651299046632085fd05d220bcae184af1f323f0c071c18d22f102ee009801790b214e2009c4d108ba005ca3c9015098a10bc1f78183065a145400b947900264054262842f07de216c840819d0302178474d80dd0306077c1dd828d01c62ebc4f18ba1177602ec02d82fd023243b485140e38c72038a28ac01728f2294a071c0e30a6a0732146d50d22ae34ec9d9840b06d6150200bc013098a005c429828d0baa145457c8baf07761514ab583d70a7d15160d280888a2b191c51a83e500350a361468013002e175428a83d7178214fe0d2859b16bd145600980170baa2ebc146885307762f0c555894708562dca146c01310a6191c14683d700350a362628013002e17541468a1d07ca00dc42d87d51a0a3bdc36c8dd6851b2f04009801710a617545d7851507ca0a3228ac0130616175426283ef0faa00dc42d86010db22d7c3dc92711c8a3a040dd953104b209c466d4017802e004c42983d7120d141617e8aa9274e347a23bcabf14a10b462898514802f116400b421181ee3a4411840899512251c516401788ba14141f2834f0026131415a885b10a60b441b58375216e102c15280890a7e15144a6956b197636846bf8d93002e084446088c708ed151612182411efa1abc9cd804d1de914fe36c91571d2231b2044c37507ca004c2629393004a455c2ff8089093a4e6a168c01310a61314168989a88ef32ecb208dc90ea61d5c7ab90070dc50b4629f801310b614141f284c508ee090ca04941b0482437c7be86af009a3bd45d7854906d2102c16982d1046215122a4c243048201347be86af1dea46f4001865f21be506c2a482312eb6455c23f84f88a9326b40af84f71aa111de29f801310b6141426285410a9217e47cf943d01c60db423b82a50815152626280130a0a216c29f854110a60f941dd8baf0a920ddc91398e08a932534a8b82e901662aac68f828d14a915068ab863b0db225341bb83690442088c7cf98b5081611fc16982d10a5514fe009885b0a0a0f9426293931daa455c2ff854101c614fa2a0c4c50a0a0f9400988532726626c42d8baf1daa455c98585ff2a9215041bb8369244e62d485b840b1d9a195c1698757098e1d9c9d386b48a8b1d9c4f04541a7fa3e0a29fc639093914ce07780f68a0b004c278c85309df191c00d44dd84860904333800b06910ea663585730ad627ea009c01317690cb68a682211f05004e0e28013065a006c1eb80aa865b131457b8013065a2aac1d483d701361322196c45d08b2004c26284dd07be0eec19644dd87ca006c1ef83e500fa17f423995311f05136e5708a2b158649f44e144d1898a2bda246d15315b10ea65af907714a50cb6ab585d285ef2c7c5478b0322a62c720c5c35b1781038e1ba837706d242dc2e440138862202c28184c5002651e49408ba7202a4c5c1f7836d06d60da419c853909de13c2009c4c510a2004c1eb958908ba0f7c07184dd077606e43f5880b0862062c5da82f71c0a3d7c0268043073204dc61f8c3508160b4427b932504fa361217bc3bb03720cb417b894d2ac20b4401680cd2aba43f41e4967085ef18ac2818053087e0bdc1d48f830c2a3d640138839011e172c99485eb0aaa19344aa891914a606148b78acb1dee175a244c0530e1604c41c18489030a2b2453f448995ba15dc565432d8a060cb4245863f019a12244a681371eb20404a178c3f2e0e1732244c43f0911122e2d482bd0705122631f83a8887f00941e443a99f063d6441c85cc865b17ec17b894d1eb24cac26883b9079663042e242f780f201b44c4800f067a0ee20c5c3bb098a004c1eb83df03725624428845d0862038c26e818a83732c6c5488aff25e628d20c5d5890fd6062c7af804d008630d44808cb8831756243f5880b0a0614142fd818b037253740d0839b075242dc9a9849c837317ec2d685331eb2133c4cf94a2831717ec3f5863f1f865ea4196848c81c72ebc3ea817b003a0bda009c18b10a213145da80e307de2aac0098bc081c7131421888511016559c5da8af70a72136c0c5845d0a06) (q (ReplayFast.packedGroup 6 0x32640e2862b030a136a044c01310b20224009800b10ae0eec08c83df024e060c13f912f0689060e6048a87193e32643d98a16824f298c5eb89f31866057402d8210823303bc08c8bff13d6300c5e68c090c5648da08cc29b02ae0bf40df40ef987a303461b89f3186615f40e2862b2d822b1a069c1c504fd0226426801388ba004a01cc039226101e621285d2808f088400285f90c720bcc24e4013808e004c03c83d709dd01e602380130016216c5c189e300f22dc426b8d9e80f30eec2e98157084e0bf45df404790a6004a01cc86f1345004e0058039012a0f5c13f8851002500e60058039008e0ad43ae885116fe2edc4ef8b6f126e2ee2036c85104fd011e009803980160252009c0d302ad002e1dd84c501120f5c80a801310b200e400581b88073011c00983bb109a00e442b87af0016022480a83d701de04643e487c30c8210b41858805098a209cc6f818300da5574b83802726a601e409b81410bd61b6406e853d2e86293cbaa8767039e316456b80611d8501b60c198df054e0ba406483c9024e02dc098866b035608fc036824d18e232542b68c5a8307060caae9707004e01e409b81410db20374ba1818d11fe1d9c56e418d8ece29fa0c1d8df054e0eec17480c90792049c31580b70cd606ac11f806d0911049e28186d91f5a1a947c489891f0104665d7801d023229ea077c03901124054023830b00261314395965b019a34d4174408981de002c0238013100a213426283bb07de1f341b68baf265e55ac0444119a17a2a9a077c00b098a0fbc023837700720c2c7c193fd283602de49484f7196209c46c2400b8026131400583df07ca216422c80b68017116400580130072215c26280370db221641ef83e528f2011c1858805109a204c15a97492ad60a9c414882705d2032406684b50a7217f43e187c930f245e42e381b72a625614335849700a217a407581270d520af47448e8d19ee3a1c20e8e8a80171164009885907be0f94262800b016f11cc29c400b808e004c01c830b104e20a41ef8859006e0f9442b84c505d2033407794090482437c7be84dd001602dc22640ef8db22534c3c8538808f116402340bb8a9a153c2498fba808f004c26283bb10b2011c80a83d707be06e40238ce107be0f5c01c901500260c2c42c88052d32215c26280bb073e0e641d090b70816103c76582a705aa0b4c0f08727282219ac7ce823f2b0a01e430280ef25960a82077c0252f32173203cc079026e05042c6942e8177011c1ef83d7002600e418588052d32215c26280bb0c82129c76585df0bc217ec1dc86d9067a03bc0bb8031087e2532077d67103061732023c0390616004c40296990232485c02381df2ffa4cb4208840f23d603b41b48621296220ac17440478026201408c8039061613140238641218e0634c3980ef15ed06368d182d506d6102a077c0130232201402390c700720c2cb4c8857098a0634077840a842318ac89b418d8c820da41b58f690b9a1b640c1d7991299011e00988050232485c1f2803906162164b4c8857109a13141a98047216e102c76582d505a661cc1c28179273600940d18141129a1b648b2952e808f0d4c5d7836906d63e0c12193fd2836090432f80468233004c01c830b10b213141f78037009614e205bd8b528b9012e40296990c8219648548ecb0e1a00ce019847080731174009885908b2004c025803907ca21342628119016e2bca08cc3d73135012e01c804b00261f3429c404b88b200e400988050096077c207836907ae13140c18f8281a7277c17e8bb28097004c40285032d3200e41eb83e5109a131442b804b218e034cc5a840b05a60b541c290d10232090ca0493fd2836437c02686af279a62dc27b8c35057a360a08cd68d0bf61244b9b81192a9206340494119ad1a278c11884bd098648942a687dd0aea1d02069c64106d60da47b485cd23465a3417c847080972ebc01c8013100a5a640258ecb216e0dac1b482e901e600bcc70404b802600e440285032d320f5c262872701a6102cb1683690095034e009872700720f9440292170a065a641eb84c505a6012c0bc939b004a0844067c01d13bd012e5d78f8327fa506c1208047890213e201cc45d008e0f7c00984c50776216480a81b901a61314009882731be0a9c42b884d008e405442c83df105220142168503019e012ca5f85390f921f0c33587ed02320e7c1cc91e127fe1ac4c5a98b70aa63e747c085bd01220af46e88dcd1a7e368c6e580391979046608c955d2e4e009c11895bf0db216c41c181c1971e277a08cc2e92d1a17ecae140cf81a61314009882731be0a9c42b884d008e40544148859085a0f7c40281190f921f0c33581c1073257148f086b1047e62d420785531ef2033c23641c18f86637c15387c90cd61fb44028503045a103c1dc81e10bc226249a981c0845b1f0cc6f82a7100a0cf420392fd0eae0704b8397270f810706174968d019e05dc7e1411987be40543d7842d07762ebc0bd801d045a070408c422d94b22ad20e0c7a50fae1d4c340876717650466c5a93251eb2557429540d380262014b4c804707be10b42628859202a0464a5f94d502ee034c1a98641094e17ec2e6927b1d95034e0239015023252fc2628013100a5a64216850301a65b0c29980492a92216442b81c10c8203bc76541c1898a004c4028047085a) (ReplayFast.packedGroup 6 0x62c4f18bc1036e072455481bf00b62a7c94e8cb903562a8a0e4cbbb05fa62bc5c141bf88ee2874c578a46836f2f1452b805b177e2e1c94e8ba5197206ae8ab8090831702ac07b864700aa01e400d800b085a0cfc0a291af21125f848de957e81ef02ac00580f7061a14dc02c40fb876e38140248f5d1f3a03ec24986550a9503de42e805590a6016400580ab086a214c03c98eb10a214dc21d805501ee016c0c583cd1572301c2348bfe8317202c0058cb7087e355c16585a081ef28344df84691429015603c885314f601e40558435001663ac428885303165624b71833d0876202c02a8537003a0b2c61f8177087e03dc0158104831726cc4dc8469135502ae055818b0356002cb4b989908bd06ae0c596970156002c22f8853085e2bb457d8af922a62a420c5cb73001601e40558a53078e278c02d8cb701223b548ab930b0ffe341a055c00b01565a5c0d581b708be062c005969708be10bc17b41b7835602ac03c81c52ad606dc2fa910b152a2a4c9918a8a836f071450c828b146d06c600588512a4506be0e28a1d05162952055c0ab012a30740558079012a002c53d83c71b5d02ae00581ab015610bc0c140ab8356002c03c885d061a117c20b80ab18360b0455541ab835607145da41ab80f2002c4288a5315560fe45da418b890e05f20b8c095176d03be1df93030b722f1203ccaf702e201e400580ef28e605540c58433086a2e0c5e0818d978625b4555418ba8e624cc300819710a64e045c18bc3031610a4555418b9cbe60bc1d78e1907d6225a0c1d3e708bd05c607781711556121c005938082fb0254c69417180f203bc0f9885308924b846db416788be214c22440ef80b201e600580790bfa03bc0cb9145030e42ec29b925708ae0c34b4b885d0c72059c0fa8127b05e363a077d479024e03bc42d830d1556002c22f8b0f02e205f46108c1d01822f320bed153178105c664c8ca301823022077c12700f2002c0be812700f217f4005885d02ce54c40b8845b01de363a0b8c6390bfa05c413083f7301105f6b4b952309de05c62fe81730b12011c7e188ea82cf18e439b85fd22ca1b6426384bb0d0660cc3e985c4824f01e400584311016214402a956708be5a5c0778d8f05ae1b640b58171132903be0b381c908e501e600580792d6614dc18680ef10ba24cc3079473067a5332077d6b32b1243549f78f5f30c2070a03cd479155601e40c5408980fa0bda03cc8530a7101864058f7908210156218880b0a05004e571918f1945002e03083e9269e0f8c1ee800b0776004c03c81c500a901e602a807926e60224894884d150d022650f912f109a298203cc07914c5004e0058061002629dc2ea805880f34bcc2324061802601e40058061161621640eb830b1b3e022442d8b11164e2c843808dbf2a2e36f43b789711b76164458b408980ae16748ab86d9164236ec3b78dbc80c3004c03c85d5175e03bc044885b10b2060c1eb83e50616049c0be885300c1061662e8c631fe23042030c15f07ae0c2c22c818d030a3274630806109e906162f8815f0776589c0c28ac5259a06bc565412782be075c1eb85d506163bec8ab845910a618540a3818d030a30846518127191106160af81d70fee06ac0c2860716e106ae64f89711915063663b8c1318f206163fb842703de0dd46b7418390b60f945d883e514fe0f5c52f85d50616060c36c8a6902fa1aec537870108c639f423c8e748307455c4298a6f1fe22a1a0bec59d019a04f40a0803f011e088486f8f82828f168c9489254824f1ff417140ef80162e0a044c92500f32ed407780130112215c081800b02fa01e458585a5152101e600e801301de022442b810302fa002c1dd8079024e0f5c0a38345225e0f120a3cbd7158e4bcc531412787760fbc08c812725b6051c5729023144d051e90c88b91146051c53f85f520da06c40aa80611ed231720a3c62b225e2a1c769906d2ce6318a08ccc3d158e298ca1a8c0c80f3215c081817d00160eec1f283df006e046403c812793b6308a03cc079157244a45724119987a2b1c61393f7181903be4268088813b025413f40898016016604a8bb480732dbc2128aa6802700e442c80390112004c00583bb00b202741eb8aef0ba5027601c8059120d02261f184f080b3214c01cc00b0072022402c83dd07c64d3c04e879f00a9027602c934f07c6022401c83bb2622015202cc0890072004c02c809d07ae2c1204ec3bb109a09fc0d281c503710226009808907c60f9451a4089801600e41dd808907ba0fa402a8a5f038a298c03c8a268113002c009803900b2022451983df1605022604481c5013a21341ef8a39225e286204eca8b225e2134583408996020f7c51840598016004c5858b1b0776071403c8a9080ab213413f40398026002c15a809500720f8c58d4039812a00e41dd808907ba4d3c60e815d031228346198c9726de075c31b87f722aa413445488ad00b2015447a814711ca250c1fd836706ca02743db82128113025458d40398072025453d4039812a0fa4579401380262164009885701120f5c1f2801300160eec4268119024e03bc0c18185183a016c01c91310bd6323c4d186410f9a228c89f85c8830b0f5c00581c50c5617d40734183941a071489789be824f0f945318a7b038a44bc51341198026022442683d707ca0eec5438a1700b6))) (q (ReplayFast.packedGroup 6 0x4f545d786e108f60374079947312660554029861301ca03fc36e8db881ff03fc4b68b0a81ff25b461b8c2709ea30a2079c6d908f603cc5718c9d194630ec6108b2718ee31843fe901708c615b42f786bb1346246425640f392ca11ec07280ff01e6421c58240ff95ba2b1c5608ff1159d03ce23d80e50db203cc07f972118e6118c73a8e3b2cae398207fc18518a103ce8438c0c81cb31e4b2f8c6281bb0094005885d0c0243ec2ea93d50616117c20b83f1006e10b4a568f79001e52c415282df05ca088ca848eef0e5a0dbc37693d3038602c40c0805301ba03ac3e280e5155607440fe88bf135248ac5b940e598f2318c0728c8a818f0094185800b018d01fe012830b0016175410b8a7500fe08c4a6191bf2f4e3c0a063c21703ae39b4a2a943329ee4e740668ccc80bf011c6128bc100be2aaa04eca7b150a017c513404789e2217402380250616002c21a845e808f0274023809517fd011e04e8095008d0276012830b0016548a046c28b1571022e04581c080ef17f47ac935329ca1962039c84d17860a7c5554043a6a64cdc1744025804a173c014804280e316042d34043955600942e78025011a215c4f18043178601dc8978951257630da021c9e30016009442b808d013a10b429b880500e60c1400e8641028a2f0c5dd8b5f257641dc981895114a60cf47888927032e42ec2fe8e172982495c0fa8ba92b0a01c40218d8f08720bd204ec02510b2009442b8bbb13c602345b9809d08562f0a04ec1d11d463c444a892bb17690236426802481171c942bd8c590ade31ba039c00b308901560058182808f30740f98c96808b1324571402580e6216c046800b00aa0c14022809d042e00942fc81cd008e1cdc8ab8233241e022c48f4025808a02740058055060a117c063808d00e6085c01240c7801601541828537008902360058055060a01cc022809d042e51cc0cb8601029e05cc0b781692e76216c0a981c90526003c8df80f3018e0dfca90833525b21c5a009cc3b00263082022c08d00e6011404e408d80e6015404e8217060a002c42d80ff28f227440c9808d2e76052207fc07302ce01cc00581b080e701cc0b8818d00e6015404e80ff02e2053e00594ad085a0cc482090891dbe48f207fc073029e01cc64b8055060a002c07f845f082e068207fc17f01fd0276278809c835f10bc22f409d813a03fe0398170813b03fc1088851035e0844428809d02ff08440398bb710a218aca3c807300aa2dcc556811f02fe17cc50a8c610c161b4464441af813a0636039818d082e10bc5db81a180e61dfc0d7418d834201520a7c029176d01e603e8c0080e70154109821700160c1403c8073029e17e442d8047039a08cc0d0842d037e1cdc8ab818d241e2624aa941a1860a002c22f408b81160684aa9418d80f2216c429814f0c72015418281cd018e0b4416f92c528961014366414f80f2216c02a830500e6084caca818d029d075e10b830500160e1c0e7939d2f4e58a42108eff2a41053e02a8213042e053c0398079060a002c22f8025804a39b4a2a943329ee4e6c8ab91c32a4900961c3837f2f4e0e9c1d283a3004a3b120c6c07910a6053c039947302aa06345c141c98016117c0cb8601075a0e8c1bf8e6d28aa0a8ca7b414f80e603fe02a8305001614da039c07900e6084c0e480ff0f5e01542fc800b042e06fc42d8305008e0734119814f02aa50845c140ff80aa0c1442d80470016085c0df944b2742075c33380ff06c1053e10b800b06fa52547e1814f2aa60d820dfc5f9037d072602a8213042e01cc03c83050016216c04681492986455c78181c90499059e0058055060a059a126c055042e0c1400598c529de53dc9d041ef86b241541b141cd8c7217e40e6800509390526a6186d32ad253e2039c07903de084c022c85b00aa085c182800b029201cc2fc8639008e0d8417a86a30d4e0114148407380aa085c182800b049a51140398097238650cca90424d842e3c0c9cd82ce8293015410b83050bfe05240239157039b18e40e684472a1d052602a807f842e0c140058149288a01fca6182318cbe46f4bd394308293085c005830510a63c0c9cd92af0d9217fc25b807f2f4e05e4c3b81490bd108b67768f79001e103c1a1841e81e7542c079421389e201e20f7c00b00f206c602a830510a6191c300885b02a6006c10b94ad2bea4abc043800f054a0b8416f921d2a165424a61415380de630a07dc16b02a501e602c80fb00aa0c140058537036201e402a8305001607bc22f841704260c945b98a2716fa2b920f7c1b100aa01e40f78213082e007404d817307222dcc57297db1595084e60e848d193107be03c8055060a516a03cc1ef013a0154182800b0a6e01e20e5c4ed039506c602a8305036101e60f7827f03de071403c421183de21720f9cad9201630ca0f7cbb500aa0c140d8809483af015410b830500164e8482e94ef3189073e1c3814d06fd072600192bc837f05cc56841b7902a33920d5c59712e5062e2ec8944823f10ac5e240fb80522ed207bc16906664a3a055c5fd08ad01e61ad8aaa807300e45bf405b877e2d7a02acaf700aa02ac03c800b01ee216c0c590150866067c818903308be082c7e3861d05d6037407d85df0cae15544f18bc314a6016c08f889117822eec5c18693253a2ea4a868ba0831703dc42d805500f2) (q (ReplayFast.packedGroup 6 0x3c6cbf440f3a7523e2c9d540ef801601c2073c33d085a13cc188800b0c7e039c0389171013b0f2c04e40e7aad20324404953d13210396bd8895311562cac061815d1475032637486e48187492c54c409da6aa5f92036c42d0622002c036885d02865624038917100aa010e85b83cb0b960d541e4401b8086006c18883dd102614dc04a4055a2e2614a01bd703166d006e01b8055003501c6c6e8de680db1ccc31f862d2c224d14b15933f267a19ac77681e10dde105202ac0371026025421686290016191c02a815710ba050c03685eb0bf6569436c89531b7a22ac77b81d103da0b1ca0c8fd71b7d01b60f88d7d05860b146848dbf0e6618b42909345094d015601b8813012a10b4314800b064e562402a85eb0a5a56944428953002a22ac801881d0c2207b4059889f26ca0bea02ac00b03e2204c6d78d7d00aa01c4399979b1b7e3efc2b140558db236f413e826906be493c51a40439026191c02a806d07ba0c9c0218435006e204c00580950186117c13a852d0139030e00580370086204c04a806d07ba0c9c21a809d00962caa04ec9d302864744409809d00e203060f58b44813b050c24189d30c8e02740a1848323a218fc70484a71e2a0f3c4fb8396813b273c2d89127168901c682e926b2a060f3c038875480db010c01b800b15ce274c03681f1309240b42fd8ae90cfd01b6021800b15ce0c9c0a1803713a601b422e808d0bf6120c0058d0902ae0bf40838a9711fe28fa046c6d9012202da036c00b086a0ec2021c6471026010c02ac0e10129011e005831c80870c9c21a86471026025402183dd008e015429682752a450156005917107ba191c04a81430906548c6dc8d0904ea56c49b880bf1b2236f49ee8cb8808f010c1ee8813064e10d40a191d1008e2d7c025d07b0b7e0d72023c00b090635f444f8d090dea0b24ba58dbf0c7e1cca021c327086a050c8e8800b0086055c0238d7d22e2335c9b2938d0b9a36fc31f8b9e808f0b0c1628d091b7e035c28f8521079e4df42e6404390260254323800b063a548a00dc00b00362a6201bc813012a10b41ef8197006e13cc2fe83272dce435201bc81308c10096b3f83b48037074459581651475002e00580c31769002e00d802500860c2c005803710a25654025809c806f010c42b809500160094185804310a2011c42b8537008a009402188570186006c02a84170016011c01b807d019242e2023c01b0086215c0608aaa8037006c03680428037010c42b801b16c2010c42b801b008e0714046401b8086215c04a801b06ae010a02fc6290fe6291440b401b8c52012c00580250616010c42880470036215c1458ae501ca10b4513815d249e411c3d7895319c222ac80181e72d7a02cc02f40e58086012c42b828b0951011e0218857012a0094021885710a2030c00d8055082e51e401b804700fa17f4bef80c983022ab40e881f71e222544bbb4047804a010c42b88510186006c0408055082e164ca3c803708aa011c5728b732456269c565810b159d011e012804310ae2144061801b00aa105cc3a8155115d006e02380c90086215c00d40c98086215c5e080250086215c04a80c90b2607141458aaa8193010c42b800b10a207140648b7315c62c9c0778c068193002c021885710a2030c02a84170c5607145878ab927ea3022061c85b0085011e4288043808e21640218bb4813b3344bb44043804a0c2c005809d025a2aac0238043053e0caa04ec0430186011c00e81c50c560274870884d0192039c08c912d0bea289a064c01d109a43840e28ae518462a1ca1b8c3c813b0714ac7985b17ad010e061800b003a010c216814516bd010e023804b0086213404e8a530bea0fb4555409d95ca0eac543404b804a002c0e94043808e0094185800b08be00dc00e864121c217f402590fb104e1f0c04e8043232605ac94a80dd001d030e1a781c5018603940648345158d0326072829f0191039606181c5004a0c2c00580e5144e411c4aa88a3111e14dc56040e5803a011c06180250616002c072842d1bc62014320834f14a617d40ae907724c62bdc05981cb104e1c5425385e109e5039606180c914a617d41f640dd83c60a94c3440c98656011a061c047003a19040e2834f004a0c2c00585fd08be213401b80dd01e6030c06480330cb2209c07240c98bfa009400592672325030e2fe80c9232605ac06140f3804a002c426830b08be17f432080cd0e56039617480772932112206ec025008e002c01b830b003a17f4320834f0096209c021809d232605ac06182e5054a2c62061c0c316310276012800b0616117c066965b013a0b94bba82032fbd031e99e933f03360eca04ec0cd0e5654a41fb82e880ff18fc32c4047804a002c27f804680bf1bec0e54047808e0094185800b00be037403f809d0baa117c5d78417018e03cc5e0811d01ca2b745638a270c0e2b3a072c0e514a6057c4b68b8281e703348ab859d027a05040798f0081cb14c4543409d812a0094185800b013a30cc64b8ad919323fa490384290c6e22a44c788b711ee0a7203fc05f004a01fc5d785d510b901fe06e805f008e0094185800b10ba117c29b841700fe03945718a8518423b0459340e595ee2aac07288871d822dca07fcefb0c2a051a079c03f0442023a072cae5150e308c7608b2881bb017c02380250616002c01b885d0baa) (ReplayFast.packedGroup 6 0x2360468ae6809700dc2168641008e201402188570016012c5758daf01c217ec25388272f363f84b9e97550cca101cada8fad075e38a47da98a104e62412070c6d9018709f46de404b8c8241ec413930306ba012c0ea833d266e05da031c64108164b946f3833d104e3e348d14047803a00dc2168043032e201400585fd0c824ed487d8f791242104201bc063008e0f64031804700860c441ee8647006e0382023c01b202a011c5b08a55208e05744a988ab24962ab2031c04300c60c5cc6440638036010c0058b3100c60f5c59380c301bf61241139365205a00b415d81372306363453982c71b7d030e00d806307ae2c9c060c00b16622d84048c20f1af9018ec64842d0016018c9598037018201f201bc42d06624acc820800b00362cc4021837d06fe05543d78ff7175e058c0ba87cf006d018e00d800b164e018cc24902d0e95018e00d98c9008e2c9c0058b3116c2051c04840478086191cbfa8148808710b400d800b008e2134883806301860f7403e80df01ca09d4296804281cb01f40058b311b5e05145b040df87ba14da061c047003621340058b3110a22c9c061845d01ca367a061c00b10a20c7429b4063808e006c426800b16625624883885107be4354061812700c64fbc13a81c324ae5e6c2fe936d1e29018e00d8047109a2144ac480df024e002c59880c321aa10b41ef81972e02202c88380ef22e2531413c81a50036002c598801d0bfa120c03f85cb28a61afc0aa952b00c5049e0058733079e1ba4397868900fe01f2061c3df0016441c428884d01560c740614047885a011c1eb83312082422409391af08be1ebc3e68f31175e5b341be4127885a011c1eb833121924104005908909ca4724ae298b50aa64acc476801b166246bc22f87af1e620df40aa8ff7175e0e249ec8175063a12fc3c987950f1a14a426586bf0752343a045d8e1175d011e00d800b008e06f402388570116011c00e842d0036002c09382eb06262d840ab8daf02ca06340a241278c56071422f83bb07ba2c9c0b38d9f05de049a0b3c9ed14ba139c55d4147879a2952093c9c120ee26e2045c0470036002c0de804710ae10b41ef804703d2022a031d1511a5a32ac699806319f9022e00e804700160f7c216845f028e035c0b24047803a10b400d800b0c8e049c0238b3102ce0f7422f8b2b01163d3c13a852c81172cc4025907b104e2cc44028641094e0d741e4802b06ba170c12585b30116126c462408bad4616c40458dba82cf002c0b0cae7166e02360e28a4120ee2a62023c127085a002cc64804707760f7418e800b003a190432e81610bf60714323808d03710586320880503e2129c4138160808f0074c648de30c8220142168647024e002c22f804702ce17842fd95070a5a13cc13a80b52f36228475a88b50b62022c9d141678c8220147a784a7104e120c0ea4145a0f60d746be88090b820d448ea8dab028a227a0a4c3df0a6d049e00e81270c82002c402842d07be061c2fe8197298205240a98f79001e1044154973c82930f7c023c42d008e117a093c00b00362cc42668bbd03a218ac45d89e481cb0bbc1788a1081bf002c84d401b8036204c03e40c3885a1f54ac481430016065c7ea90d5067a2214356841103c6030c9b292a30575030e6f392e51efe4d8c0d993ab06c63b9413e401b8052006a060c1070602541a048ce3502e237d43c282651cc900de01b880f1de21cd4c054037acea5cf43778d188037006c1eb88130016025447680df06624acc01b8389020d00de409809b06fe0df43d781552332254c255401b9026025401b80910052002c00d923301c9006e00d803707ba0244014842d001603940cb97010bfa204c06093410292064a01bc01b012200a40058ae7006e45c40f89849044e59649c685cd0bfa17ec016863f168a030c18b800b044e00b40f885fd205a61248b8842d102604dc04e8cb923063634138825681871a744e940378122006c06182eb02ae002c5738127006e36ba093c5fd032e002c57392570f26049a061c09100162b9c216801b10a2066c0b3809100160f7cbd8895311563e0c061839902aa4c9459b419b8122002c573853707be10b40ab8f831afa0e641d0826504c642dc6de8cb9051e5ea2060c0c113a5064e0aa80c31156254cb67418d90ce035a048c091102602520c2c0a91fc23bc43104043a2e2015430b8042813b102c87e833d0139060e31f80cb2b5505be19189e2812310b404883dd03d2006a048c01b10a202441ef816e83031d0c0ab416f82ae18a4005816f03e2089c9c685eb005a4d54ad2863f12a6400cbb38c792d7a05fe1638d0882df055c6be82c51b7e05bc3c2959c82e3399c71a416f8c522ca4b5e89992f6a28d2048c01b012210b442881679026191cbfb40918036002c04880d70a6e0596005878d029e20b417d414f8f1a0752063cd191f5e379a048c63f003610b4409800b028e02442f085e703e2031ca81833f1f4a4d1440491d5055e4e2a048c8130036051c216800b2e0202447e1905d10124d148ea81aa8123006c409814701221b8c65c41478c7e10b400581970bfa07eca609701028e05260ec934520b9051e21681972e02495c0e3800b2d26531c81287ed075e475438d938b028b102405ac4071241006e014801b102602d208ed3792dfa474208cc37105d9042ec4a8de6820f))))) (q (q (q (ReplayFast.packedGroup 6 0x6c063882d10ae2cbc06480dd1a325ba409b40dd8016006c3f8882d01460abc33086650daa6242064c00b165e114c00d80c7105a3f8442b808300d21b6413e93a901e6028c9648e2d100a0abc32181832aa1031e00583e9062261d404080c1017a4abca688e948183002423740bd85325afc14840b589d202f4384873301ae34ca055c42f2a7d027600e827e811b0aec1728b2e80fb0b5446d4015802a36fc6cd84951b3d01de173988480e713847a4852280df435442e406d849e386a031c3c125e5010e04a90e1003900ce25984c10bd1009633390e100c601b4037802501c60d2a012c07300de0094870864100da01dc03180330fda010c0cb85fd100a061c03e83fd06421c8417385e91d323d0203ec8050fda561424b85e880e700cc012806d00c60c62037c1970fda01bc2fe84390c5d01be012806d00c600cc18c802500da018c01987ed0086065c2fe8321109217a424b806f1ef24494222406f8086065c2fe87ed006600940368063064217a424b884901f6003c06e84450086065c2fe87ed0bd2125c0078033004a01b403183210e42438432080770cbe01bc1738e99243a208405a406f8cca065cb8e8204804b01b403187ed0cce010c0cb85fd21c20f7c039806f2dc20094475407387be17f40cb87ed1f7a0eda037d29511d501b63f68667032e43841f0823b09e60ed40369295217501b6019806d032e438433383e10fda08ec1da807300fa01bc184804309d625842a1886280fb0f842fe925680e700cc1f08073050224ca039c0430cbe17f40cb843900c601b4019830901821fb477a849707c208ec1da84f30cce4384039807d12c214ec425844480fb0f843f6819704760ed4279818707fa487417340738b561cda036c03300c60c7c1f087ed032e08ec1da84f321c2460412585fd0086190403985c70e3242a418f8b470bfa2084241806c80e700cc031831f04762d1c1f086c7052e01bc3f68197076a13cc87091810496199c021816b12c2003c40296050f1a01b69c5800111a1018e01987ed0cce010c0cb85fd21c2018c1838311062a0f8411d84f3168239fc1da896123020e5c4314063832e17f43f6866721c2018c1ef90bb1f7a0ed494a83b680c743843208077006617f43f686650086018c854919300da208441390cb092e01cc03e937f001e061c046831b25ea0b9a046c641061e5cf4c42406d825e43e2031c16b21c2190403b80330cca197c0218063061e1e34046847d165e196441096750359018e0b590e10c8201dc3f6865f0086065c2fe80ab018201b49ea80cd0bd2027435585c30882018a036c0430cbe0304870864100ee1fb40cb85fd08fa1964410806d0bd20b9c24b94b081831904413872b016b11f432c40ab863600ca04ed1b5105d02363f687830f26056c007823f2ac501f606284e326fd01ce09a90f080671fb433386650086065c2fe90e100662d1c0398fbd076e0ed48bb92d90bd2260c24b807d07fa3cf203ec5fd0c824b946f3870d0cb2171c412816b212101ce0cb85fd1f7a00cc5a3807d3102010c01983e10bfa065c8bb92d90fda17a424b8073104201f402180330bfa065c3f685e9092e2d1c33286411d32003c0c382b1310d01f6021803307c217f40cb917725b21fb42f48497104e01ce5a3865f0c8242a432c816b037640f44a68ae700e6147c45a988880e7346488680c680671fb4333865f032e17f48708641006601cc76590a90cb205ac4b085e922ee3ef424b903d076a48741f0954105d101ce02185fd032e1fb42f484970066199403982e905c2028c0078187276101ce2fe81970fda17a424b8fbd25b2199c870864100ee0f841da8299010201cc03e816b12c2487440281a880fb065c2fe87ed0bd2125c8bb80430c82171c8c9850d243a05449ae4079838a151a039c5fd032e3ef41f087ed076a13cc01986670cca438417283fd1e7e0aca038c0711c9639443b08e5280e301c43b587651ca901c614a8e4c80671cac02181970bfa190401982d5104e19648bb95728067209c39581970bfa1904854865922ee00ca036c5fd032e10e48f587ed22ee17a43109193092e02b486140638cca0b9c159958910c5010e3208197298100a611d95268037010c014801b00e5012e38e8f90808f19049728de7018a209c411850f09b2468a021c0950037006c0058647085a010c023884d10a2441cac4880b1662012c1ef83dd08ba2c9c06f818100da18b49a28baf00f205ec031406d88ba002c0c087332c22503c31f80b7087e0322025c0472b12002c00d884d1662202c883885100864054216864700960c4403e923300da17842f585fb2a0e039c399807122e2027405a86230c9a254c4558b6115c62254542407d808e213403e404b808e213403e800b0036011c4269107085a02ac59380c11e3620b404e4047806e010c1ee83110a6d00de21680370016011c02583d72d6623b482090892566041c88887cb1e5e08aa025c047085a00dc005938d26ca3b2c41690fc808f00dc02383d706620df41bf81550f5e1f347fb8bae808f002c0258b370096011c1ef800b0119012e025801c80c74c941cd839d0732083c07084b11b15012e023845d07be00dc42b9015085a012c03140e1841e35e46c282591aed012e402800b0096060441380e10dde3c12025c3bb0c8e02440dc4047803a011c005804b02c1) (ReplayFast.packedGroup 6 0x1be125800b278a3dfc7d9806d9cca01b46ff403980e204a40418135025e007c125800b165e00e442986d900de6284661865f0ea63ecc6e98e771baa35046cb865b1a2101be6df80390c02216400f8071026a020c077824b08b604a4a458ef70cae186430a93d510a604bc0058b2f173e01bc69580b1023e42bc1ed80e280df00e4125801f00e2116c09a81292916020c77b885901de4f54429812f00162cbc40d806f2d663cac0ea406f973e038c08f9801177901a600e8043992a1aec62d403980162cbc038812f03aa092c038800b1986197c7d9868f1e364dc4b7d812f0cc2024422d8075229a04a40418069026a007c01c804310ba1914ba5404380163f8442680bb057a36ea01cc00b165e34ac01c884d008643f476540438086347201cc85d00de0184021803881cb3ecc6c74091825e6362038c01f0496002c04886d9010601c407b94af0b320502038c00b01ca01c41f2824b012240b45978d190146007caa182ae8123039403883e50496002c416809081df092c0a4827c812301c41f2801f0496002c597809101de02dc041889301e609f410793991bbd03ce6ff87451c7d0246072807107ca007c125800b165e4ea4048894d230604da048c24b0106024413e40ef81ca01c41ef801f00163eac05180ef00d201d48578f7902ca102456a40ef8496002c4a69183027e146c9e2986e81cb092c038800b165e03bc1ef80e481df002c597824b00e20f94077801f25ca037407980f79efe52bc36c848f0a3e146ca2640f3849601c41f2800b01de2cbc01e9399275501c60058b2f01e6092c0fd83f104561a2c17d807101e6092c00581fb07e208ac3428f1b0d1e5bec345866108be007c15684310ea61d9c00e8c9480e301c4079824b001607ec1f8822b0d0a03dc12a868b08be180442993d521ba1124080865302621644c4b808c8203002c12580f303f60fc4115868f08be214c038860121ba112434280f704aa007c331865f0fde020c034868b165e195c30a861702020e041fe82fa82033de4a56836f036a104c2f492a101761262038c0f30496002c0fd83f104561a1407b82550d16198422f801f165e10d445e8753011a04c45dd82f100e103de079824b001607ec1f8822b0d0a197cb17874a81e7117c00f824b00162cbc07980dd1a32028c15786610cca1b541308243085a042a079c01f0496002c07996110e664f544bb82612a3e090a079c82b104e208c22f801f001603cc05e83f106fe37cc22f801f0496002c59792e52a2a42c436c8261074603969fe80e481e7209c22f800b165e0d3c1ac836323024a549728c1f032a19ea00fc01f10a20f7c42d8857062e092c00580f701e6051422f83f1228a0404322822b1e561a2ca9b9675011903de00f83df062e14da079c59f003e21441ef8857062e092c005814508be0fc48a2810104561a14795865f0cc2198c345808d01ee1e5c886899b0eb5007e18b801f28b6092c1f2810100160fc4115868f1e365bec428885b10ae0d3c06fc1591769007e18b824b0016058c0b0816301be03cc1f9831700162cbc06e92e50f0e37f401e824b02061e143bc93ab129a09641298083294237946a2801f1be1059e005981282c7037c18b824b001603ba06fc3170496002c59780df062e002c59781630496002c3f88317028a002c597816702d61e140c0416b9f7e59820b3c791026225320a2c3170496002c0fd814482cb06ec41b40f3862e092c00580f3275a03ba079c3170496002c597816102161e147d480f3273200f2085c00b02162cba0b0d0df27fa1fc409f878b01b9051622f810180162cbc0b28101085a3e2c06e8d250f0a4eac134826f1bd504060b2816102ca002c0b3814701460abc33281010f220512080c00b055e1be437a813f0f2e51ec36b94790b164a6408041678f0a1e2c488826082cb002c59792e502c73464377878b2c310586041806910ae002c0988161001a058c0a382af0dea5ac20b1c785048209820b0c069215e443405180dd0f0a23bc123826082bb17942f0916682b70d3c13f4149869e13c20a3c00b2f362cba08ac115060505161218260824f00745ff41078cfa0084134849f263a19c207dc63f268a1732073d32d0c4207fc75840e396e21c143818c14806f55ac01b8af281c3038c07080e70aba159c63740e791fa038e50380e30aca15a44ff40e3940e27f42be8c6481c331fc387857318cd037617098868193185c99840bd88a6002c42b80c901ba201407080bd07d2038c07380efa6ca089c016808c81cf006c0058b2f1bce116420888f1003a3de41de8c1e81c7002c5978003044e379c972882b104e038cc3640e5848261cc3fc804930da379c28d813e817b002c59788570192038407380dd100a114c00d80c101ca02f2073c0830102612413e86d9275503960638240817b070c0058b2f017a07ec6f392e51056209cba880e38a3e196400e40e181ba2014064845308b610440f181e108ba42bc06081c30bb60072060c0690182070a06ec45301ba006c17581c5169e478cc5640dd81ba17f406484530c82002c5978f4f25ca4cdc6f381c51046011cb3a40dd803a114a064c45300163f847c280c900d201d406e80e1055503760058f851fc23de406e40c98192114c071801d22f21174c4681c281c7002c2298f851fc2038605680ddaeaa0072064c00b08a6)) (q (ReplayFast.packedGroup 6 0x4e343e68f0b282a507c1a7885710b2209c0608d2901c203bc1638d71010633ca077c00b165e34a478d844b315a38cc6b28e3b19be0e2c0d380ef1216243c19488f31c1e0f44445874a81df3904b7883e7078638fc24d86db1c79038606380af104e002c347941f165e03046948859271a50547a88d211a0232ac041c1a704da020c51a40c1815e209c005868f283e50549c687cd1e163d440638b2f08b65e5479883af017b070c65c8d591b5e364454e81a704b628ba057c00b1e3602bc345822b00620302057c00b165e02bca0f86610cbe198c05e8e2305f502f60058b2f100a07749ba82fa815f03bc046885910ae21340058f1b018200c411586610d0a3c8c15780a9015e02f420d8753279a62dc57b80e1070503be89d80ef00163c6c22d80c106de4c1c0058b2f1e565e52077c00b165e4d949c480ef275a5e52077c00b044e001c00282290cc619849b2913b100a03941a4842d284d0396402800b2851037e65694a70d6a0ae46b185b51c4d031e0058cd71e366104060d855011502ce00580b308bd02ae40280aa817f2014321882f0a563cdcc5a40bd801a005c09b817921c61eea05dc42d07ae4104b8290888167215c18e409d81964532041d0e106a501d612d93e280e3002c597806f9b7e35f41628d9e80db007c021885c80d3006ca1a83251791016e4068cee803f007c18b8bbb10b2007c18b805b0eae0c442ea8017001601a4b08940f2c9e117404e8dc100da60f49fc406d88ea0b64bd3943280d301a400f831700b61d5c18886d900da167473d406d803e0c5c02d875700162cbcb10806c80d3007c18b805b0eae002c59785a322ae21643998bbb00d201bc6468c7b28161c1448b406f8e0639e463c855b191501a600f831700b6455c42c800b165e2eec399875700de1c0c034406f80161ccc3ab8b2f00db502c0fc8dd880d33a0c39f8ba880b7007c18b83110baa016c8ab80fe80b7002c00f831710b2175402d873306222cbc36c8bbb174201a45cb86bb15ed01a63828e7c80b746443a98f7b1281007e42c801f00d2016c2ea8a7715f1016e034805b0baa2ebc0af806d00d2005c0058b2f10b61ccc0378071174602fc3828d6920ca349a038c85b177901be0058b2f05e22ef2036c069003e17545d7805b02be11642ea8a7710b6455c36c859d07762ebc00b800b165e01b403887bb00ea023c8a6803f00de04f203ac59d00162cbc06591db004e0482038d1570db2167448d8141229a01be0598d1f15be3bdc1788d6680db175453b885b22ae1b6400b800b19ae4e6c9d280b680d32f0c2ea801f175e0eec0058b2f0baa29dc00b809d07ae494c3ae870308ce263c4cc9021114a01a41788e410e6658448ab859d281e38f471f86bb0eca5f646084069960a4b0451a401f88be105c2ea8baf002e007c096810d14a5007e2ea8baf003e005c22f8417150e14c42438ae4803f17545d7863108be105c42d8859002e002c597801f16e21f8c64e87f3245626844d190032d7a4bbc53f86fb18e617c40c4853122ae18ec44d8add18ba16ec0d78485127d007e2ea8baf08be216400b801f1781016e00b8a54803f105c0058b2f0fe6539c4c790212456297c29884871581005e00f801710ae0254021c85b1769007e00f83e90622117c00b885710a2216c021842d018e526c06f4017803e0fa4188805b08be005c034806d10a60162036c081089224ac42e4069802e007c1f483111cfe547a02dc05b002f010c05e90e1002d016e00f83e901020c440058b2f00b618049ea8e7f08be054cbef8733018e29d40c8800f2b4e1644329989705f5016e00f83e90622548a021c01f07d20c4402d80431cfe547c02188510036056a02dc34f00b6031c00f405b90b2006c5da4043803e0d3c0634039a60641ec257835c803f007c57b402595f2026c544401f804a007c125800b00720fc41f28043159a5094128404380720f94012805b008601a4672826b1af501a6021805b004a09cc1348cb08087016c038845b004a00e41f281c3244660cc1f8801f0496002c5978f1b04560dbc02194590d160ebc034885927aa01b4139825d199e336466a838b01c501b61d78e1504be33ac6738ce30726038a02dc03907ca009402d88b11c35016e038845b004a00e41f281c32446092c005989d00870dbca8987f8807301c422e805b004a092c0058b2f03f600e4401820f008639941338cf08087002c12581fb003e010c13e405b80e2009400f845d0386016c911845b0016092c9c480c100de0654886867b03220ecc85882410db201a4036406f80e2007c012845d0182070c015800b04964e2459780d930f6028c2fe96e1048201bc0db806d1cd203dc481405b80164f542ea987a808700940e1801f001624b4a2c91470b323ba483d80bd16ba2f343998b3300b637e201cc01f04961b6449690f32a864594038800b2b620094597845d08b6070c749803927163e6c7f082ad055e04e48db81e3216e103c2cc954b1f0a217201cc07108ba002cad8801f20b6209c83d80bc804b01c422e8071003e092c005803905b201d401293c501c9009600f8071025e04d4041803900ea009416c824b27aa010c6c7801b27f901be0378269310501bec1f8dde804b0b64012806e80eb00e4041807104961b2a012c2d9049634c46c7800b165e4ff47d996110c8600942118b2d021d) (q (ReplayFast.packedGroup 6 0x3c42cf816b0252149c039865f0d0a04943cb8169229902063458129020101e607480ed0b3e003c88680350a4e1e342cf80ed221a03a403c800e808703a4076859f0086020400780351261020602183150b3e02043cb868501620a240038145044102c607680e9008653ec10e800f03b6061417d94fa8103010c18a80f101d203b42cf80b101a653ec10f821d0312003c04681d103e6035c3ad866b215a419c424833b01021eb206bc6c72aad034e06b874701a5035e021859f0162055430e81af01ae05642cf80b101e21d6c07480ed016a211411681a4835f03c4076859f036a149c49881af0332197c1038169908a1d6a0aac59f051a06d429140b181d203b437986f10231010e08083150b3e010c96a81a100f3009c0a040438f0a1c7c07480ed043a003c04081d103b6010c388810100f2147c7c892ed016205541ca822f0b9a213c302415582da244c30240b182d2525a03cc3150b3e571c021871f01d203b410e800f01021a2c18a859f00f209e40a0408186f60f2c8c5407981d203b400781db0bbe1774388871f00f243448c583950b9a0cec7b3866b10221d1c35940798bbe17742cf923b0c361de4359935f0e35010e38f80b101025764021804f90a201e2021c861009e010a058c0ed016203a42cf831502aa638c08c41558b3e0c54290814082334c3c007910d03d502c62cf831501620214976851f028102c62cf829f0c360c5408080b10eee063c36394e102aa467406280e9027502c6080868b0b3e0a7c0a2897b0c360c5405885e50bce467406280e902763b846fb81190ef21aca08cc1010d16187c30d86170e2255ec3cd40b182021a2c30d871f016205543bc94e08163167c14f861f0c36185c18a86671f7a046406280e90162083420188410bed0a7e30d8617005a07ae01a85248233187c30d8617028a003c0e88299023248ec0f982048233434408c918a83a30dd41b4918a82ab1c6c24c875081c319bc24f869712d1018e2a8805d00362dc40708063193e50d453f406381c2018c5ae855100ba0074870809b193903862a8850100b9018e2a8805d038a006c5b8806301c24a9c512406382aa154402e801d00362dc40058063053e07446508a83002e17f450982ff03d622ac63a89531f864f0462f41d180c60744315800b2396454c4548a812b9e005c508429f8aa2017400d8b7100c607440aa862b003a002c3208c9f2396521445485eb27a229fcaf795cf0b8e11ac00b8a0282ab154402e801b16e2055414f88af0856327a14fc55100ba006c5b88155254a07140708a2481df0ad40774055856a015214ec2b5308102fe15a80be85370ad47114295856a3e1208dc2b50235061615a8184823b0ad408e4291856a1972116c22d165d0a3e6ee8b2e851b201c597428b856a0c02005c00b165d0a1e15a88ee84ef0ad437f4273856a248a138c2b514c909be15a961083670ad40d9426d856a206a135c2b51059099e15a8e2c84c70ad443c425f856a22d212bc2b51179095615a9414849b0ad4a0f4241856a237a11fc2b50fe108ee15a8556846f0ad43164233856a1dc2118c2b523a908be15a87a084570ad439e4229856a38a2113c2b50905088e27d8b2e84431154597412b856a04aa02bc057165d086e15a8b2c84330ad4b3a4217856a6122109c2b530cd084615a899a841f0ad4c364203856a4f120ffc2b52ea107f615a937c83f70ad4c2541f9856a4a8a0fbc2b52f3907d615a973c83e70ad41ea41f1856a613a0f6c2b515a907a615a974a83cf0ad46e741e1856a3c620ecc2b520b5075e15a8f8a83a70ad41e741cd856a58920e5c2b51891072615a91fe838f0ad444e41c1856a33720dfc2b5292506f615a96e883773e5459741b9856a48420dbc2b5046d06d615a917083630ad4b2741af856a3d520d6c2b52df906ae15a8fe083530ad48d641a7856a4b420d2d6a9165d068615a8f38833f0ad4a9e419b856a3ea20cac2b5183d064e15a94b483230ad4a57418f856a505a0c6c2b51e55062e15a937883130ad478b4187856a4d920c1c2b528f505de15a8f5082eb0ad47cd4171856a3ec20b5c2b51e35059615a8f2e82c70ad479b4161856a3bc20afc2b51d2d056610c8b2e828b0ad4117413585a62cba094c2b50455048615a8226823f0ad418d410f856a0c72086c2b50555040e1878b2e82031c8c59740ff856a1cca07bc2b50e69036615a80d881af086c59740cd856a1cba05cc72b165d02d60668b2e80bb2ecc8cf815b16ba2ecc07b805d186e18040058b2f1026007cb598b7101fe02d407081d105fe063c8a988a918ea3c44a86927f190d017602e80fe813310b4820405d803e29440058b2f0172342406b9157013232e402e8c5c81ef2ecc07b810102062efc0058b2f0172613456e4103803e26d4509818b137904065d9801f141e002c59780b901c2613464f40ff803e278207bc4871766002c07b8b7107e6373c5df83f50ba103de0058b2f003e067c3fb83f30c6e2784bc488b314465d1a079c37106de037a077c61f01424df40d981c281c3038455481c5176503860008add01c2214c5c540e18c8e09fc070919f188d0386300881310be0f942438a8c818f18f44174055afd20152060c287050a09dc1f18a77056a45c46de8cb90b6636e420c890b118e252c6c840af962a272a041c00b165e031c0578f510d1e) (ReplayFast.packedGroup 6 0x13c048831102d6020c0c6826b003e02ec04980d302c6102405e8eb101ce1784c0340bd80160244188818d04d602ec069816308ba116c04980172846020c0b5804f27ae3cc46d780d5017a197c330822501c6018cab581f71b8d038e0058869001205d4188801f002e06ac22d82eb16222c6c31380e324b21ce477991b7011e04e42aa864f12ae25e4a598af481c7177c2e5864503d102f6005845d1e620244188818d04d602ec22d809301790356071822281a7117422d80910622024c005818d04d602ec79883810d1e02f612a80bc8127002c00b818d010600c406981290cc221a4056840f10160562048c00b021e0a0402780d527ae3cc422d845d01220ebc29696e10126034c6ae89b11a25034e018836f1ee9024e00580910036013c0498bb30e0a2e72049c00b10b250e402e4091809e03547988d0908b611740058a9d13dd013e00581ab1e62024442c88530376455c31d8f6d021e2194294804f094614ac1418fef043e11fc9f082050712034a048c00b03563cc422d8093062205aca1188e7031a09ac295881f01761864a1580910622116c22e80bc8127002c43280930c7e013c08281ee809f06ac0e8804e820b002c087828308b60e240868f53020904361548e0903ea0a5442e410580163cc410d80d388b611746df8dbd153a08bc6e040bf9d6260148ce40938016116c087845d031202fc069809326423ac4c0281df202a467410e827681a70a040e1922302ee496442e8643052a097c41740bf8312002c22d810f050211743cd81ad021a079c056809324460104b9840938016116c432810f05023cc422e8093021a071c0c1939d017e0ebc08240bf821a00343cd86690cca06b41a68371023a446c42e4093975e002c22d88650356024c0e8817b036a14ac32190b70fb26382049c00b021e116c10e809306de4e749cd8f79034d024e22d800b021e384c10f821d175e05bc432828103563cc40498f6d017e034c3ec84090c421444c7040d388b6002c0698104817f002c0d586190a5611fc2c080fd0209024e22d800b021e384c10e816f10ca0a040d58f3108ba2134321829528d2101c7bc81f504be0e0433280bf1df261dc08284b90125062600586f50312190c14a81f48313002c22d88651ea602b4002818b031205bc08782811e6211747b6822d27c21d4c2c0814508fe384c40f942b03860412116c00d000a0a0422d845d107e103c11681c306de4db2116c3cb175e05e4116869131c108b6005828108b60514709810588b611741758a9d020a08844d7416f8016116c432810f05020a0c798845d045a1864321863f1eda149c3488035036a11fc11d818904da062c1048ecf250605bc6dd8dbd153a1dac5b8416f82de350a11dcf6d0c2e08ec26985e3108e093e73d80628477177cb98422d835614a43778f6d104607d2111cdb51b32088c116824f031e361a11cccf119ca0974669411f8016216408f423385b2081c0e1405d8c8e214c02e422f8ebe2dc2071c609078e038a111c2231b6908b66da8d9904b63302111cd9904ba374a110d7bb02ad08566df82210cee36446e082151a7908866588d891aee36049f186751191085e3ef8d4e81c35e2cbca4021804209a4070420daf16034429080a11d32208c09542078d1600c409442058c7207ba03bc00b035e2d7c9d0866902361e6c005807701ba0c5cbc541fb8236537a0fbc703162507be0d581ad01b604320f5c26f2ad1047e8ab80fe803f047c429801f021d076e377816883a3086c00296ee838f07dc0dec19b03a906ee429801e81e3073c07840e18eca0382020c661008106be1a781ee834b08cc005415782ae36ba08ac76902290306060800a833b0a2c148409b9026026a0ccc23b0015040e3d58102830b095c005416990d2002a0adc7a50cd5056600f97f6827721cc4b3413586de067a08cc36306b205ec0a69342820710242fb410183563d4cb8440f1a29607bc1a0835881db367c11c8d0881d305441c040d7838e04d2069c0a9034e060a064c01901c1031e7bc8412817306ac31040b5850a085a058c43d04e502363c581bd027902063d5881080f3145c7e540579e921a2407b404f836a14aa014c68b0199001e0038029003e013c041885c809f00a424383110016030422f4029800e217c0148035004e013c32380791236047c10e800102b62f72027c00710c500a6003885f0c8600a477d88628053015c0038863000e013c321859d0cae4f548a685dd0bc240ac03c80810d16209c41181290052188408c946b040201ac5a4844280531a2c09481a10bc240ac2ef914d0c3a0814076800f035607449af8eb5011a510cc348029088502361ca91950885020603c859d0c86195c2f085270a460324063861d03f605dc1b88205231603b4886407981720a3a02bc0071e4e013eaf988628083199427091de800f010400382228083167c020831502d6013c02b8e0105ba20d202bc041062a05ac3c695e8809f010418a816b0b3e06740cc878d12610106003859f28fe04f409f80410b3e001c02b804f040a05ac040883480830104886404f8b3e04f4062804e80af00b4013813a809f51fcc3f4007800e18fc321863b009e2184021c01d00d9001e0218079000e0204058800b02060a340dd80b50c3613847ac808d2e3a485c1ca843d06f6015c9ed40b1808601e4003808103b6)))) (q (q (ReplayFast.packedGroup 6 0xe600181bb000a004468e801b25c100bea0882508043000c22e845b000a056400f800b104e5e6a008c003001e0494097845d08b600140ac8311003e002c05593bb0d7a00844138010804300140018317001e049422d82090c3a082c2f2939f0c3e18649dd806308ba056405581330376007c005882f035e02740ca93a1068e0172007c00b003e227c001845d08b600140ac800b003e005c0ea88230356086c0569755273a232c1ae8b5e800b000c0dd8311062e007c22d845d0016213400780052a860b340ec81d4800b36f4005800503ae06f2002c84d0622005c18b800b101600840ea821b20d203fc0048005015a033404780790271008640581ab025e04cc092873b1b76153c03395890bbe179c2f1823f0072134c02882bd04fa485c886400f8006007c005800f0266227a007c84d00060c4418b801f05d6002c017804f001e13a40a3826f0a3e560c7bf8dbd1b76055c6be8dc1004236e2027c01f01a500be00f800b113e002c22e845b003e000c18b8311024a0844426979b29ea09bcb4d8ecf019644347bf81d300c203c40e780c280230afc1288aee801f53d4bcd40038022003c00f845b08ba002cbc5826309be00bc051873b03ae0b340b081b32d0a198433280032a72040491492930a3217942f1810f0c42101c1d995590da60a5a001c1d700b64cb428c8002805f002c0078263005e54e40e2800b001e1174017809f0462098ca9c827103e6014c1758092805f002c00f800f00225e2c017979b09be1e3416d854d2d361aac7a3402f8022003c005978b09be00bc16d85210a3e013c2a6969b0bba074c41f822703fa022a027c00f00165e2c28f885108b6213413181f1003e117404f9539046202c4064804f011500be005801f2f350046007801f08b611740058011005e5e6c005845d08b6007c007801110a221340e5802f00ea5e2c13782db0a42147cac1807b108e187c0a181bf069e13a46dd8db91b5e35f40838dbc80f75e2c2f3883d1f22082c120407584c607c4bc5840b00c200acbcd826f2b0649642ef948f130250ca017c00b2f162134051873b059a12fc11880670cc200bc2ef8981175e50c499398e080bb36ec6488bd30aca2f42008c45d08b60174059824b10ae1d5c029800f003e002cbc58263039613a432180750356028c0eb82cd259212fc0d982311d961994008802f06ba04442d7933909364c9c1be83310492085203ac05d10ae018c007800b2f16014c00f845d2f36146c28f88271b7641ec03a802b30aa232c00e89e90ad22fc203ac823001e002cbc5850f0c860344050862080bb014c007801f08ba002c02e807506261e4c3ca979b00165e2c0d584bf005e05942918d8f0c7e0d4a03ac05310b90176029878d10b9014e007801f08ba002c323885b10b2214c02e807503e2072c03d80bb010e014c30085f92c5250cc13f40878396021c10b40bb8c8e028c16684bf04621984017943d286209fa043d6210fcd01ee00f845b08ba135499693bb0056525413f4075801601d4bc591570b06464439b845080eb53d41378f472321014ea7a863b0a36195a007c05300ea021c42c800b001e1bbc0d4845d003e214c07f863b029202fc1bf8b5e801f021c05d860100ea002c029885904de047c07f950d046e214c22e845b003e043c06a87ef24ea054c0f58249052e01ec0078499270203f432396ab03c609fc2f492e315a10356005860101fe18ec13781972dce0ebc44f80bf8dde040c0fa40bb80a601d4043800b10b2007c22e80bb017e034c37781a9235e04645af40d3913e002a05fc01f00ea002c0cd889e817701d40058053010e216408f81eb021e007c22e80bf052e237405d40bf84de092400480bb8436227a043c0bb00ea002c00f8087113e190c12f4087817e01d40058053021e007c22d845d046e09bc0699299010e4ae49118249052e06dc367951110b9034e03a8053017e02ec00f845d019b002c44f86ef043603340d480050d1241745d797a731c102fe005801f017e227a064c1d3035206c4a81977b21a2525205fc0bb017e18fc00580f5019d02fe03a800b0336014c05f88d900a601d4377800b035602fc0e685af043602b486280ba817f01d4005821b015a02ec0d5805310465d5421190c50b5d02ee03a800b00a603fc411882b003e0246005889f0356036c10d40758016007c0ea4067908e49640d6405b8356079cc02816101cd000e0d581830152019c05f8eb1000617942a58d3a80a7007c0a7800a803f116c22e801f10b60c4c18b88510f1a1e4c3ca805b00a60c4c57b405380a660f202dc00b012201d400594231e6205ac05d84cf0226016c11c89c68177002c135818d01763cc401380bf1b7a20ccc4d407582d6508c2938ce51cc6517c0e487dc803f01d4005801f05f5024617d800a80eb01d4048827505020a0c188824b001603246de8d091972364427493dd007636e44a58513119a36ec43f84a5290d0326345802d041902f63b280c880eb024413a82810622092c22d845d017a53f4413882b104601d4018803526aa022a03ac00b2f221a2c0dc844b03420d3c8e68d071a06329468a8d0b00ea0e3c1e940bd81220c4400f80e10015024600f845b0122002c08781bb002e007c17582fb05b2081c049c221149d0246041800b003a025487e819d0815013e47485cc803f116c22e800b0356) (q (ReplayFast.packedGroup 6 0x57c4a6180770bc2179404794df268a4f642654025b0e211648a6800e80430084012800b2f160b74188802d01b21e2cad340258016008401680d90d1602840274021a592002c01080ff2f16005c10980031056208c41381ff00950086005802110ae0a1c08d802f2f160c5c012812d001d00be377807d0cd600ac3438012804b002c42b978b062e0084109800f0f16569c22f813f02e210bc1008013292a00da010d2c908ba61c4c31800a803b002c42d885901fd006e332865f00160bec39898ad1b3636ec15c851b1a11003e001800b028e605400788270042216c3c2801d00360a1c93585210a3e011401780c5008e16fc8688379009a009411e8292809b09840269850808f008442d801d028e003c413801b24d6000cc0a800b050e148428f8045005e214406280cb0f0a074c7e185c70bba177c3598047004a24ec05b4047869e0f8cc2391f106fa4cd4a698337089100960128b1a808b05ccbe0402f803a006c01081470f16000cc0a800f104e002c143850f0e92147c93587851bfa214442d802f0132000c005826303e2068c023916b016e0112023c3e30526025c2fd8fbc808b03e417b916b099e32bc4e4855f138d00bec0a82870cce199440882411f2100760a3802110b6003c34388270f5e000c00598150faa1f440fd87a30f4a14847c8801d03fa50cc22c840b0481007600b8baf003a325c1978a7a8037000c00581470042003c4139815005e00dc3e3871b0006051c0059815001e209c010885b005e00dc0238017069e214434380f7007a006c022805114fa326c56d9767116e4be2028c00b192e1fccc5c8ad8808b105cb858d1c8037051c0078827004221440058003302a00bc01b80470d0e03dc00b87af00361bec022805100be026c5724051882e5c2c04a403d802e00f2023c00b00a25e2a01bc687268a497c7c8811a805f000c00581470042003c01b802f008d01463e3871a808f6054bc5800a806f000c005814700421e2c6fe885110b6003c34381d3104e1ebcc0a86fb006e03dca81834f002e00f40238c9719322b6431987f3102e263c8109017183a02647f48c32808f028430f861d0c32002c2b5855901b208a4baf85dd0a96315a01ecc7718e231e4567806914dd00de0108147001e002c001802f8e361f1c00a4021828e003c34388270006002cc0a80ff04de013c01780211d6e56d40d84021800660540a3800f104e00bc0dd800b01fe146c6fe8687009e028428f81a90dd609bc01081d3275600dc5d980630036540c0d8803d108e177c2e3871d06e6102a01ec00308b210c46ce94c302f900be001800b302a051c007882701fe146c6fe851f03521bac137802103a607f401781b1287a3f0c2e3885d1d6e17742ef93ab2d12211c01b84591766367404b80ae805f000c0059815104e03fc28f80212f8206c2007c003001600bc0a39815007a0084007845f008e07f430f88411046013ca9b840106fe0052027c0211e9204ac39888231f21011e1c38014803f051c01e800f0016000cc0a802110b203fc28d95ad0a3e512c0f89629003d00be00581470006605401e8021001e07c401783e5008e208c0fe804ba3460042023c00f0006605401783e50016098c1f1916b07ae051cbc5851b03e2116401e802104de091c7bf894d00221cdc8d190d110ba38240be4011b02a58a4008403d8006002c00a803d08b2051c0019815001e002cbc5852104c61e1442b885110b60f941f183d722d602dc0be82f7081600741b591a2807b051c0078003302a002cbc587110a3e148442b8851007a0e1c1bf81fd0102100422f403daf162d7c002836300fe4db41184013870e313a007c003302a051c0058013001e008400f400f8026000cc0a8147001e148400f400f8016000c0a387852756215c428802f00260e1c1eb800f269e11641c281bb302a0a1c08d820f04260d3412390fd007a468c7b58089175e094c6c54013805e06ec001800b302a051c009845906fe011c42888570f0a012c143811b009e4e841d1801b0526098458d404f885a530c121986480970314388804f0095011e017801308b20dfc00198150056002c0a38039008e013e20083ff1f21011e00b8003302a00ac00984592f4e002c0a38039005e06ec02382372c0e4e82009c003302a00ac01781bb0016051c22f94d307ae0dac2058013004200e4062871d1f22208c137817d037e4eac6cf80b704ca0964a068d768027102c001845f07ae06ec42888571922004c563809b1865012e040804a8073008407f8823043100de3b2876f1c8500be0078b5e804320ac29080fe803f60548d18011b02a002c5d78f6b294e233c15b8d8a801f000c005834f002900161a783591f1e0d8a001c00500060c4418b800f0266004439d82cd2592550c12740118006003c097845d000a06ec1888317003e002c0088147005e008401b80390406083c12282508073000c188802f000a00440dd845d08b605640108037003e003c0978147104610442058151221a1fec007851f000604940978311062e0142010c00308ba116c0028159003e0c5c188800f025e04940108147104600bc208840b02a220ac0058e5f0072147c886804f19920146a0886d902ba5292027c00306222bda01cc19103fe33241b1838715fd00be001831115ee000c007845d08b6007c01c8e5f062204bc0a3802f1991) (ReplayFast.packedGroup 6 0x1dbc05e840d2fde37042978efc8013000c005978f0016000c006800901da1a2c00e8199001e00547b6885b0f16006c31f81db01520424067401b8806149422f8035004d0056005882b04bd003e005800303360022006c00b00060024076800d0006002c07680090d16007400a800f010604a412a982b028204dc01485170b0e3d24018837708be0804a17400f8006002c004801529a6105c125801f001e000c005801507c606eca918058801f006c001800b01da002400e8015043a001ca698005109a215c4118827001e446c0a0806b018e112200dc003001603b4004801d002a087400394d3082e0f8c010882b109a215c4118827001e018c0a0813d051201ac00d8dbd006e1dbc3b290c51b510086001800b00120054a698417049609bc00fc78b0ef200f2007c01d07c6144c28b8507000a1a2c4118713104e18841c0814b07c60e0410e94d3082e155400b81792fd2177c3d6801b0cd5003600e8199001a3db4415882301b6076a006c003011900266df817f1b3d001e9ad8006800b00240058005003a003c09a85212346147c0454009805600140058135001a002c004882b10460ff40f0400d801220ac0058005003a003c0018031034200340128021175d00360058005000600740078009105600c40d084171046020c42c85131ece05441ff801f090e0794053800c803f424ca488f26801b04f408489ad141a442c4df40098056002c002802302d6007428e801f06de0da4001800d005208dc13786eb00a605441ff95f1069a0794b0383a3001206ec31a811f23de3c1a006c02b00160014011816b0496007428e801f0ef2003419c87ab03c2105c00e851300790036001800b000a0074007801f06d20dbc011803502d600ac3c28779005e144c006841700160014023816a801b0ff4006402f803a144c285851d066a0e8c1d283a70e360a6435980330bba417c91d4023800a007400f802506de002c0078003175e037c01180390015008e0018005003e0dbc005801d001e00945d780df004600341fe802b803e00141b48048801b0d3400680d6804b18fcbf34023803e0ce4017401f803a0014005800f03425e8c0cf81b5000601140e8800a801f05dc3d28371104e4b740da80fa800b000c0058005001e60545bc86ef104e007434381a902b621448de81030c7e07d2007c0050f4a000c005801f104e008c22f92c9001e10dc21795f1009e07b2011c82706da4d1a00fc00300e1004e27086610c42010431f87d080234b24037400580260074002863f009a000c0058011001e1bbc011801f08be01541fe87ab03c1008e28f80ec803f18fc2e6814d06d63e340764011803a18fc0058011004a016a008c01d0c7e60548d18f8f06d662a2002c04d003e004c00180230022117c00292c9001e015c093833b2c520e1a008c013003a008c287852100160044015800e80231164009801d0046143c290804d0006002c9908011005700ac7d584090c41015e2178433068d015622f83fd030a0d1a026c013003a01342908022809b000c005804d302a015420481ac80ab004c048804d80264b2400e851b0a3e0134007807328f25f447c888230101013600b80030016186430e81510056003cc0a80ef07be0f94bb1402b8c3e1864015401f80260074001800b10a6216431d801f2b5a146cc0a810300f200ae20381e0803f214c323827f0056073c1c3801310b2002c42d8237003a000c22f869b2be24e740ed801e80570f5c011801310b2002c42d8237003a18ec0dd88530a3607c432b834d0bc24204026801e8027002c0c0800301ba0154203840916f2028c0058013005608c40b880172f4e18fc05c40558006042a029cf6700ad01460bd80a302e218fc01596f5028602e2027c6eb102101360818f60809700b401340498006117a01cc331033500be0cd800a804303ccc0a401d8042002c00e86ef005e03dc34580238006008a012c025001500be005801d10ae4ebc010800301d90096217819a804703b4005401d8016009434580230182009c0c3816b040e0a7400e897f0115007600e878b0046009400580c1030e0f943458255003a00840178317028100be017800a804700e422f8417003a1e2c00580250d16008c010979302820954023c24b007b3704c568dbb1b3604546844039804a002c00e8021062e0c4c3c4878f05b205ac11984cf005f5e443718ca4804b00940054027801605141f1812880471ba4010801d0efa002c0b3868b10ae03da00ec01d0046002c101819501fe008400198150d16020c41588270cd606e4376802f2f2600e4018814507c600f40134031b02a002c9aa80350062011606f8bae807b002cbc99815028a011401e815102960e0201ed815001600f45d7817901bd00f601e8054808b234c8c381370532012401b403d8bba17ec2d480eb0aa500e60058021032a080cc0a868b1e9219aa013c19504066054345866b027a050401f8027028a3d2401bcf79014e4f0c07481e4805f002c00180172f250096010889e8047000c00580ff0042605404180c1315100860058021004600e4005802100460364052978b026207cc133812f10ae007442887790a9e009422f802f25aa0b741a7806d010a121c01e8dbb0ab215ac5c8402f80165e2c010812f0046099c012845f0f0a215c08d828701b204c400b8213041e003c219842f2056))) (q (ReplayFast.packedGroup 3 0x514008838107fa075a008c00b0012000c03780050146117c0b486f90dee19a49ba80130c3208aa007c00b03b605a40af806e801b001400480030016004400280090006002c964800d08b2012c05a83690cc21a4414d98b5216e4dd40e08522801b002c051845f02d219841268279031e4b2437a87671b7e36f46c8866d090e003411a8d3c801b048c01f8cf8800b0024001800b05f60074002851f0a3613a46cf94e31afa36ec6d58db905ba61c4125845f1b5e003465c828904f236f46c8866f093e1dbc34c838d02761b02006c24b1b76045c00c84a1001a364401d838d2a320192006c4a10032092c13d8dbd0cde) (q (ReplayFast.packedGroup 2 0x19a437b86f903ba0054b14814b0a1204fc0c184310085005631f816d08064e52009c00b014607e400b81bb26ea00b41ba96f502be064c0bd8f8f00a2039431f819902aa2172008c009000a000c005806f26ea00b400881a5009605ac090829d12c6022a008c00b00120014051800300de00b422f81690cc2) (ReplayFast.packedGroup 1 0x1171a000c6cf8009000a4b240068009000a028c001800b00de00b49ba81f9002e001c00881770026117c0b4800f0cca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37595 : (runProg 6 (evenMask 217) (s37595,get4 s37595 0) p37595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h60 h64 h78 h80 h87 h94 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4409 u23 23) u60 60) u87 87) u124 124)
  have u81 := (R (R (R (R Z4410 u23 23) u60 60) u87 87) u124 124)
  have u33 := (R (R (R (R Z4411 u23 23) u60 60) u87 87) u124 124)
  have u97 := (R (R (R (R Z4412 u23 23) u60 60) u87 87) u124 124)
  have u14 := (R (R (R (R (R Z5112 u23 23) u60 60) u78 78) u87 87) u124 124)
  have u41 := (R (R (R (R Z6257 u16 16) u30 30) u80 80) u94 94)
  have u105 := (R (R (R (R Z6258 u16 16) u30 30) u80 80) u94 94)
  have u47 := (R (R (R (R Z6259 u16 16) u30 30) u80 80) u94 94)
  have u111 := (R (R (R (R Z6260 u16 16) u30 30) u80 80) u94 94)
  have good : Claims4 f s37595 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u109 Z3137 109),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z764,Z4879,Z764,Z764⟩,⟨Z1505,Z5645,Z1505,Z1505⟩,⟨(R u107 Z2275 107),(R (R Z7457 u30 30) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z184,Z3359,Z184,Z184⟩,⟨Z1027,Z5052,Z1027,Z1027⟩,⟨(R Z1782 u97 97),(R (R Z5844 u60 60) u124 124),(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u113 Z2550 113),(R (R Z7789 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3616,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1223 u23 23),Z5352,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z1968,(R (R Z6908 u30 30) u94 94),Z1968,Z1968⟩,Z2748⟩,⟨⟨Z512,Z3843,Z512,Z512⟩,⟨(R Z1356 u94 94),(R (R Z5538 u23 23) u87 87),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2076,(R (R Z7300 u16 16) u80 80),Z2076,Z2076⟩,(R u128 Z2874 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3185 128),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,Z4926,Z926,Z926⟩,⟨Z1579,(R (R Z5705 u60 60) u124 124),Z1579,Z1579⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R Z7569 u30 30) u94 94),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩⟩,⟨⟨(R u65 Z225 65),Z3433,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1065 u17 17) u23 23),(R (R Z5225 u23 23) u87 87),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z1850,Z5871,Z1850,Z1850⟩,(R u113 Z2602 113)⟩,⟨⟨(R Z379 u16 16),Z3672,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1252 u87 87),(R (R Z5412 u60 60) u124 124),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z1989,(R (R Z6973 u30 30) u94 94),Z1989,Z1989⟩,Z2775⟩,⟨⟨(R u107 Z558 107),Z3882,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1395,(R (R (R (R Z5563 u23 23) u60 60) u87 87) u124 124),Z1395,Z1395⟩,⟨Z2092,(R (R Z7335 u16 16) u80 80),Z2092,Z2092⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u128 Z3241 128),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z983 u81 81) u87 87),(R (R Z4963 u60 60) u124 124),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R Z1619 u87 87),(R (R Z5765 u60 60) u124 124),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2361 109),(R (R Z7656 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z270,Z3488,Z270,Z270⟩,⟨Z1105,(R (R Z5255 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1878,(R (R Z6775 u16 16) u80 80),Z1878,Z1878⟩,Z2651⟩,⟨⟨(R Z405 u80 80),Z3724,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1296,Z5473,Z1296,Z1296⟩,⟨Z2032,(R (R Z7063 u16 16) u80 80),Z2032,Z2032⟩,Z2804⟩,⟨⟨Z611,Z4782,Z611,Z611⟩,⟨Z1416,(R (R (R (R Z5584 u23 23) u60 60) u87 87) u124 124),Z1416,Z1416⟩,⟨Z2200,(R (R (R (R Z7367 u16 16) u30 30) u80 80) u94 94),Z2200,Z2200⟩,(R Z2972 u60 60)⟩⟩,⟨⟨⟨Z161,(R u128 (R Z3313 u124 124) 128),Z161,Z161⟩,⟨Z1000,Z5001,Z1000,Z1000⟩,⟨Z1731,(R (R Z5814 u60 60) u124 124),Z1731,Z1731⟩,⟨(R u113 Z2507 113),(R (R Z7734 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z305,Z3557,Z305,Z305⟩,⟨(R Z1143 u94 94),Z5309,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1924 109),Z6824,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u49 Z2688 49)⟩,⟨⟨Z475,Z3769,Z475,Z475⟩,⟨Z1323,(R (R Z5519 u23 23) u87 87),Z1323,Z1323⟩,⟨Z2055,(R (R Z7193 u30 30) u94 94),Z2055,Z2055⟩,Z2843⟩,⟨⟨(R u109 Z663 109),(R (R Z4822 u23 23) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1447,(R (R Z5622 u60 60) u124 124),Z1447,Z1447⟩,⟨(R u107 Z2230 107),Z7405,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 Z3145 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4885,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1510,(R (R Z5651 u60 60) u124 124),Z1510,Z1510⟩,⟨(R u45 Z2300 45),Z7474,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z188,Z3382,Z188,Z188⟩,⟨Z1031,(R (R Z5194 u23 23) u87 87),Z1031,Z1031⟩,⟨(R u43 Z1793 43),(R (R Z5850 u60 60) u124 124),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2554 113),Z7803,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z357,Z3620,Z357,Z357⟩,⟨Z1240,Z5369,Z1240,Z1240⟩,⟨Z1973,(R (R (R (R Z6923 u16 16) u30 30) u80 80) u94 94),Z1973,Z1973⟩,Z2754⟩,⟨⟨(R u43 Z522 43),Z3861,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1360,(R (R Z5546 u23 23) u87 87),Z1360,Z1360⟩,⟨Z2080,(R (R Z7304 u16 16) u80 80),Z2080,Z2080⟩,Z2879⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 Z3196 128),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z931 u81 81),Z4935,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1588,(R (R Z5729 u60 60) u124 124),Z1588,Z1588⟩,⟨(R u45 Z2332 45),(R (R Z7599 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3451,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1088,(R (R Z5231 u23 23) u87 87),Z1088,Z1088⟩,⟨Z1859,Z6719,Z1859,Z1859⟩,(R u113 Z2612 113)⟩,⟨⟨Z385,Z3682,Z385,Z385⟩,⟨Z1258,(R (R Z5416 u60 60) u124 124),Z1258,Z1258⟩,⟨Z1993,(R (R Z6992 u30 30) u94 94),Z1993,Z1993⟩,Z2779⟩,⟨⟨(R Z586 u16 16),Z3886,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1400,(R (R (R (R Z5569 u23 23) u60 60) u87 87) u124 124),Z1400,Z1400⟩,⟨Z2096,(R (R Z7340 u16 16) u80 80),Z2096,Z2096⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u128 Z3292 128),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z988 u81 81) u87 87),(R (R Z4969 u23 23) u87 87),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R Z1624 u87 87),(R (R Z5786 u60 60) u124 124),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R (R Z2456 u47 47) u64 64),Z7668,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨Z285,Z3500,Z285,Z285⟩,⟨Z1114,(R (R Z5274 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1883,Z6785,Z1883,Z1883⟩,Z2664⟩,⟨⟨(R u65 Z434 65),Z3738,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1304 u81 81),(R (R Z5503 u60 60) u124 124),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2041,(R (R Z7098 u30 30) u94 94),Z2041,Z2041⟩,Z2819⟩,⟨⟨Z615,Z4792,Z615,Z615⟩,⟨Z1424,Z5590,Z1424,Z1424⟩,⟨(R Z2204 u105 105),(R (R Z7374 u16 16) u80 80),(R Z2204 u105 105),(R Z2204 u105 105)⟩,Z2989⟩⟩,⟨⟨⟨Z172,Z3318,Z172,Z172⟩,⟨Z1004,(R (R Z5026 u60 60) u124 124),Z1004,Z1004⟩,⟨(R Z1756 u33 33),(R (R Z5820 u60 60) u124 124),(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u113 Z2515 113),(R (R Z7739 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z328,Z3574,Z328,Z328⟩,⟨(R Z1147 u94 94),(R (R Z5324 u60 60) u124 124),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1943,Z6843,Z1943,Z1943⟩,(R u113 Z2708 113)⟩,⟨⟨Z488,Z3794,Z488,Z488⟩,⟨Z1335,(R (R Z5524 u23 23) u87 87),Z1335,Z1335⟩,⟨Z2059,Z7234,Z2059,Z2059⟩,Z2850⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4833,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1456,Z5628,Z1456,Z1456⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),Z7424,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3153,Z35,Z35⟩,⟨(R Z904 u17 17),Z4899,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z1516 u94 94),(R (R Z5677 u60 60) u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2311 45),Z7506,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z192,Z3392,Z192,Z192⟩,⟨Z1036,(R (R Z5205 u60 60) u124 124),Z1036,Z1036⟩,⟨(R u107 Z1819 107),(R (R Z5857 u60 60) u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2558 113)⟩,⟨⟨Z365,Z3639,Z365,Z365⟩,⟨Z1244,(R (R Z5394 u60 60) u124 124),Z1244,Z1244⟩,⟨Z1980,(R (R Z6927 u16 16) u80 80),Z1980,Z1980⟩,Z2763⟩,⟨⟨(R u107 Z542 107),Z3874,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1367,(R (R Z5552 u23 23) u87 87),Z1367,Z1367⟩,⟨Z2084,(R (R (R (R Z7311 u16 16) u30 30) u80 80) u94 94),Z2084,Z2084⟩,(R u128 Z2883 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3211,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z957 u17 17) u23 23),Z4941,(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨Z1602,(R (R Z5740 u60 60) u124 124),Z1602,Z1602⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7609,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z244,Z3456,Z244,Z244⟩,⟨(R Z1093 u81 81),Z5238,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1866,(R (R Z6764 u16 16) u80 80),Z1866,Z1866⟩,(R u113 Z2617 113)⟩,⟨⟨Z392,Z3707,Z392,Z392⟩,⟨Z1281,(R (R Z5429 u23 23) u87 87),Z1281,Z1281⟩,⟨Z2006,(R (R Z7004 u30 30) u94 94),Z2006,Z2006⟩,Z2783⟩,⟨⟨(R Z590 u16 16),Z4743,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1408,(R (R Z5576 u23 23) u87 87),Z1408,Z1408⟩,⟨Z2101,(R (R Z7356 u16 16) u80 80),Z2101,Z2101⟩,Z2952⟩⟩,⟨⟨⟨Z139,(R u128 Z3299 128),Z139,Z139⟩,⟨Z992,(R (R Z4975 u23 23) u87 87),Z992,Z992⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5793 u60 60) u124 124),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z7678,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),Z3517,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1127,Z5290,Z1127,Z1127⟩,⟨Z1887,Z6796,Z1887,Z1887⟩,Z2673⟩,⟨⟨(R u65 Z449 65),Z3758,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1309,(R (R Z5511 u23 23) u87 87),Z1309,Z1309⟩,⟨(R Z2047 u111 111),(R (R Z7173 u16 16) u80 80),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2834⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4805,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1434,Z5601,Z1434,Z1434⟩,⟨(R u43 Z2213 43),(R (R Z7385 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2993 u124 124)⟩⟩,⟨⟨⟨Z176,Z3325,Z176,Z176⟩,⟨Z1008,Z5034,Z1008,Z1008⟩,⟨Z1772,(R (R Z5829 u60 60) u124 124),Z1772,Z1772⟩,⟨(R u49 Z2526 49),(R (R Z7773 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z335,Z3582,Z335,Z335⟩,⟨Z1214,(R (R Z5333 u23 23) u87 87),Z1214,Z1214⟩,⟨Z1953,(R (R Z6851 u30 30) u94 94),Z1953,Z1953⟩,(R u113 Z2718 113)⟩,⟨⟨Z500,Z3811,Z500,Z500⟩,⟨Z1342,(R (R Z5528 u23 23) u87 87),Z1342,Z1342⟩,⟨Z2063,(R (R Z7261 u30 30) u94 94),Z2063,Z2063⟩,(R Z2861 u64 64)⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R Z4846 u60 60) u124 124),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R Z1464 u124 124),Z5633,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2246 43),Z7431,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3180 u30 30) u64 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z921,Z4921,Z921,Z921⟩,⟨Z1573,Z5691,Z1573,Z1573⟩,⟨(R u109 Z2317 109),(R (R Z7531 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3399,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1040,(R (R Z5219 u60 60) u124 124),Z1040,Z1040⟩,⟨(R Z1833 u97 97),(R (R Z5867 u60 60) u124 124),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u49 Z2579 49)⟩,⟨⟨(R Z374 u16 16),Z3654,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1248 u87 87),(R (R Z5405 u60 60) u124 124),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z1984,(R (R Z6937 u30 30) u94 94),Z1984,Z1984⟩,Z2771⟩,⟨⟨(R u107 Z551 107),Z3878,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1388,(R (R Z5559 u23 23) u87 87),Z1388,Z1388⟩,⟨Z2088,(R (R Z7316 u16 16) u80 80),Z2088,Z2088⟩,Z2893⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3236 u47 47) u64 64),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z970,Z4951,Z970,Z970⟩,⟨Z1610,Z5748,Z1610,Z1610⟩,⟨(R u109 Z2356 109),(R (R Z7652 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u14 Z261 14),Z3463,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1098,(R (R Z5244 u60 60) u124 124),Z1098,Z1098⟩,⟨Z1874,(R (R (R (R Z6770 u16 16) u30 30) u80 80) u94 94),Z1874,Z1874⟩,Z2640⟩,⟨⟨(R Z401 u80 80),Z3713,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1287,Z5441,Z1287,Z1287⟩,⟨(R Z2021 u47 47),Z7032,(R Z2021 u47 47),(R Z2021 u47 47)⟩,Z2787⟩,⟨⟨Z599,Z4749,Z599,Z599⟩,⟨Z1412,(R (R Z5580 u23 23) u87 87),Z1412,Z1412⟩,⟨(R Z2177 u41 41),(R (R (R (R Z7363 u16 16) u30 30) u80 80) u94 94),(R Z2177 u41 41),(R Z2177 u41 41)⟩,Z2965⟩⟩,⟨⟨⟨Z152,(R u128 Z3306 128),Z152,Z152⟩,⟨Z996,Z4986,Z996,Z996⟩,⟨(R u128 Z1658 128),Z5807,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u49 Z2490 49),(R (R Z7697 u30 30) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3546,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1134,(R (R Z5304 u60 60) u124 124),Z1134,Z1134⟩,⟨(R u45 Z1892 45),Z6802,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2679 u124 124)⟩,⟨⟨(R u14 Z466 14),Z3762,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1316,(R (R Z5515 u23 23) u87 87),Z1316,Z1316⟩,⟨Z2051,(R (R (R (R Z7179 u16 16) u30 30) u80 80) u94 94),Z2051,Z2051⟩,(R Z2838 u87 87)⟩,⟨⟨(R u45 Z634 45),(R (R Z4815 u23 23) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1441,Z5606,Z1441,Z1441⟩,⟨(R u43 Z2224 43),(R (R Z7392 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2997⟩⟩,⟨⟨⟨Z180,Z3339,Z180,Z180⟩,⟨Z1018,Z5047,Z1018,Z1018⟩,⟨(R Z1778 u97 97),(R (R Z5836 u60 60) u124 124),(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R u49 Z2530 49),(R (R Z7783 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z348,Z3596,Z348,Z348⟩,⟨Z1218,(R (R Z5338 u23 23) u87 87),Z1218,Z1218⟩,⟨Z1962,Z6858,Z1962,Z1962⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z507 u78 78),Z3829,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1349,(R (R Z5534 u23 23) u87 87),Z1349,Z1349⟩,⟨Z2067,(R (R Z7295 u16 16) u80 80),Z2067,Z2067⟩,(R u128 Z2868 128)⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z4873 u60 60) u124 124),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1490 u30 30),Z5637,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2269 107),Z7449,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u45 Z3117 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3139 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z767,(R (R Z4880 u60 60) u124 124),Z767,Z767⟩,⟨Z1506,(R (R Z5647 u60 60) u124 124),Z1506,Z1506⟩,⟨(R u107 Z2277 107),(R (R Z7459 u30 30) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z185,Z3372,Z185,Z185⟩,⟨Z1028,Z5053,Z1028,Z1028⟩,⟨Z1784,(R (R Z5847 u60 60) u124 124),Z1784,Z1784⟩,⟨(R u113 Z2551 113),(R (R Z7791 u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z353,Z3617,Z353,Z353⟩,⟨(R Z1224 u23 23),Z5358,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z1969,(R (R Z6918 u16 16) u80 80),Z1969,Z1969⟩,Z2749⟩,⟨⟨(R u43 Z516 43),Z3845,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1357,(R (R (R (R Z5539 u23 23) u60 60) u87 87) u124 124),Z1357,Z1357⟩,⟨Z2077,(R (R Z7301 u16 16) u80 80),Z2077,Z2077⟩,(R u128 Z2875 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z3186 128),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z927,Z4928,Z927,Z927⟩,⟨Z1582,(R (R Z5706 u60 60) u124 124),Z1582,Z1582⟩,⟨Z2329,(R (R Z7588 u30 30) u94 94),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z226 65),Z3434,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1068 u17 17) u23 23),(R (R Z5227 u23 23) u87 87),(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,⟨Z1853,(R (R Z5872 u60 60) u124 124),Z1853,Z1853⟩,(R u113 Z2603 113)⟩,⟨⟨Z380,Z3675,Z380,Z380⟩,⟨Z1253,Z5413,Z1253,Z1253⟩,⟨Z1990,Z6976,Z1990,Z1990⟩,Z2776⟩,⟨⟨Z559,Z3883,Z559,Z559⟩,⟨Z1397,(R (R Z5564 u23 23) u87 87),Z1397,Z1397⟩,⟨Z2093,(R (R Z7337 u16 16) u80 80),Z2093,Z2093⟩,(R u113 Z2924 113)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u128 Z3242 128),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z984 u81 81) u87 87),(R (R Z4966 u23 23) u87 87),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R Z1620 u87 87),(R (R Z5776 u60 60) u124 124),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2363 109),(R (R Z7657 u30 30) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z276,Z3495,Z276,Z276⟩,⟨Z1107,Z5257,Z1107,Z1107⟩,⟨Z1879,Z6779,Z1879,Z1879⟩,(R Z2653 u60 60)⟩,⟨⟨(R u1 Z414 1),Z3733,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1299,(R (R Z5478 u60 60) u124 124),Z1299,Z1299⟩,⟨Z2034,(R (R Z7064 u16 16) u80 80),Z2034,Z2034⟩,(R Z2810 u23 23)⟩,⟨⟨(R Z612 u80 80),Z4783,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1418,(R (R (R (R Z5585 u23 23) u60 60) u87 87) u124 124),Z1418,Z1418⟩,⟨Z2201,(R (R (R (R Z7368 u16 16) u30 30) u80 80) u94 94),Z2201,Z2201⟩,Z2978⟩⟩,⟨⟨⟨Z163,(R u128 (R Z3315 u124 124) 128),Z163,Z163⟩,⟨Z1001,(R (R Z5009 u60 60) u124 124),Z1001,Z1001⟩,⟨Z1742,(R (R Z5815 u60 60) u124 124),Z1742,Z1742⟩,⟨(R u113 Z2508 113),(R (R Z7735 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z309,Z3560,Z309,Z309⟩,⟨Z1144,(R (R Z5310 u60 60) u124 124),Z1144,Z1144⟩,⟨(R u109 Z1925 109),Z6829,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u49 Z2693 49)⟩,⟨⟨(R u14 Z477 14),Z3773,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1327,(R (R Z5520 u23 23) u87 87),Z1327,Z1327⟩,⟨Z2056,(R (R Z7218 u30 30) u94 94),Z2056,Z2056⟩,Z2844⟩,⟨⟨(R u109 Z664 109),(R (R (R (R Z4823 u23 23) u60 60) u87 87) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1450,Z5624,Z1450,Z1450⟩,⟨(R u107 Z2238 107),Z7406,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 Z3147 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z775 u80 80) u111 111),Z4894,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R Z1513 u94 94),Z5658,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2301 45),(R (R Z7492 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z189,Z3385,Z189,Z189⟩,⟨Z1033,Z5196,Z1033,Z1033⟩,⟨(R u43 Z1804 43),(R (R Z5851 u60 60) u124 124),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2555 113),Z7804,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z359,Z3632,Z359,Z359⟩,⟨Z1241,(R (R Z5370 u60 60) u124 124),Z1241,Z1241⟩,⟨Z1975,(R (R Z6924 u16 16) u80 80),Z1975,Z1975⟩,Z2756⟩,⟨⟨(R u43 Z525 43),Z3866,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1361,(R (R Z5547 u23 23) u87 87),Z1361,Z1361⟩,⟨Z2081,(R (R Z7305 u16 16) u80 80),Z2081,Z2081⟩,(R u128 Z2880 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 Z3198 128),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z932 u81 81),Z4936,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1591,Z5730,Z1591,Z1591⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7600 u30 30) u94 94),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3452,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1089 u81 81) u87 87),(R (R (R (R Z5232 u23 23) u60 60) u87 87) u124 124),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1862,(R (R Z6722 u30 30) u94 94),Z1862,Z1862⟩,(R u113 Z2613 113)⟩,⟨⟨Z386,Z3684,Z386,Z386⟩,⟨(R Z1276 u17 17),(R (R Z5418 u23 23) u87 87),(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z1994,(R (R Z7001 u30 30) u94 94),Z1994,Z1994⟩,Z2780⟩,⟨⟨(R Z587 u16 16),Z4734,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1403,(R (R Z5570 u23 23) u87 87),Z1403,Z1403⟩,⟨Z2098,(R (R (R (R Z7344 u16 16) u30 30) u80 80) u94 94),Z2098,Z2098⟩,(R u113 Z2937 113)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u128 Z3293 128),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z989,(R (R Z4970 u23 23) u87 87),Z989,Z989⟩,⟨Z1625,Z5789,Z1625,Z1625⟩,⟨(R (R Z2457 u16 16) u47 47),Z7673,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨Z286,Z3503,Z286,Z286⟩,⟨Z1122,(R (R Z5282 u60 60) u124 124),Z1122,Z1122⟩,⟨Z1884,Z6788,Z1884,Z1884⟩,Z2666⟩,⟨⟨(R u65 Z437 65),Z3739,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1305 u81 81),(R (R Z5507 u60 60) u124 124),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R Z2043 u111 111),(R (R Z7109 u30 30) u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2821⟩,⟨⟨(R Z616 u80 80),Z4795,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1425,Z5591,Z1425,Z1425⟩,⟨(R Z2205 u105 105),(R (R Z7377 u16 16) u80 80),(R Z2205 u105 105),(R Z2205 u105 105)⟩,Z2990⟩⟩,⟨⟨⟨Z173,Z3321,Z173,Z173⟩,⟨Z1005,Z5029,Z1005,Z1005⟩,⟨Z1768,Z5821,Z1768,Z1768⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7749,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z330,Z3575,Z330,Z330⟩,⟨Z1201,(R (R Z5327 u23 23) u87 87),Z1201,Z1201⟩,⟨Z1946,Z6844,Z1946,Z1946⟩,(R u113 Z2712 113)⟩,⟨⟨Z489,Z3799,Z489,Z489⟩,⟨Z1336,(R (R Z5525 u23 23) u87 87),Z1336,Z1336⟩,⟨Z2060,(R (R Z7248 u30 30) u94 94),Z2060,Z2060⟩,Z2852⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R (R Z4835 u60 60) u124 124),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R Z1461 u124 124),(R (R Z5629 u60 60) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2242,(R (R Z7425 u30 30) u94 94),Z2242,Z2242⟩,(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3158,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z906 u17 17),Z4900,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1517 u94 94),(R (R Z5684 u60 60) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u47 47),Z7507,(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R u45 (R Z2312 u41 41) 45) u47 47)⟩⟩,⟨⟨Z193,Z3393,Z193,Z193⟩,⟨Z1037,Z5206,Z1037,Z1037⟩,⟨(R u107 Z1827 107),(R (R Z5860 u60 60) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2574⟩,⟨⟨Z366,Z3641,Z366,Z366⟩,⟨Z1245,Z5395,Z1245,Z1245⟩,⟨Z1981,(R (R Z6928 u16 16) u80 80),Z1981,Z1981⟩,Z2768⟩,⟨⟨(R u107 Z545 107),Z3875,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1371,(R (R Z5553 u23 23) u87 87),Z1371,Z1371⟩,⟨Z2085,(R (R Z7312 u16 16) u80 80),Z2085,Z2085⟩,(R u128 Z2884 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3232 u47 47) u64 64),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z958 u17 17) u23 23),Z4947,(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨Z1604,(R (R Z5744 u60 60) u124 124),Z1604,Z1604⟩,⟨(R u45 Z2337 45),(R (R Z7634 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z247,Z3458,Z247,Z247⟩,⟨(R (R Z1094 u81 81) u87 87),Z5240,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1867,(R (R Z6765 u16 16) u80 80),Z1867,Z1867⟩,Z2626⟩,⟨⟨Z395,Z3708,Z395,Z395⟩,⟨Z1283,Z5435,Z1283,Z1283⟩,⟨(R Z2017 u47 47),(R (R Z7005 u30 30) u94 94),(R Z2017 u47 47),(R Z2017 u47 47)⟩,Z2784⟩,⟨⟨(R Z591 u16 16),Z4746,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1409,(R (R Z5577 u23 23) u87 87),Z1409,Z1409⟩,⟨Z2155,(R (R Z7357 u16 16) u80 80),Z2155,Z2155⟩,Z2953⟩⟩,⟨⟨⟨Z141,(R u128 Z3300 128),Z141,Z141⟩,⟨Z993,(R (R (R (R Z4976 u23 23) u60 60) u87 87) u124 124),Z993,Z993⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5797,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u128 Z2475 128),Z7679,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R Z295 u78 78),Z3519,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1128,(R (R Z5295 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1888,(R (R Z6797 u30 30) u94 94),Z1888,Z1888⟩,(R Z2675 u124 124)⟩,⟨⟨(R Z455 u105 105),Z3759,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1310,(R (R Z5512 u23 23) u87 87),Z1310,Z1310⟩,⟨(R Z2048 u111 111),(R (R Z7174 u16 16) u80 80),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R Z2835 u87 87)⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z4810 u60 60) u124 124),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R Z1435 u60 60),Z5603,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u43 Z2214 43),(R (R Z7388 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2994 u124 124)⟩⟩,⟨⟨⟨Z177,Z3326,Z177,Z177⟩,⟨Z1009,Z5038,Z1009,Z1009⟩,⟨Z1774,(R (R Z5832 u60 60) u124 124),Z1774,Z1774⟩,⟨(R u49 Z2527 49),(R (R Z7776 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z341,Z3585,Z341,Z341⟩,⟨Z1215,(R (R Z5335 u23 23) u87 87),Z1215,Z1215⟩,⟨Z1955,(R (R Z6852 u30 30) u94 94),Z1955,Z1955⟩,(R u113 Z2719 113)⟩,⟨⟨Z501,Z3823,Z501,Z501⟩,⟨Z1343,(R (R (R (R Z5529 u23 23) u60 60) u87 87) u124 124),Z1343,Z1343⟩,⟨Z2064,(R (R Z7263 u30 30) u94 94),Z2064,Z2064⟩,(R Z2864 u64 64)⟩,⟨⟨Z724,(R (R Z4856 u60 60) u124 124),Z724,Z724⟩,⟨Z1466,Z5634,Z1466,Z1466⟩,⟨(R u43 Z2247 43),(R (R Z7435 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z3181 u30 30) u64 64),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,Z4922,Z922,Z922⟩,⟨Z1575,(R (R Z5695 u60 60) u124 124),Z1575,Z1575⟩,⟨(R u109 Z2325 109),(R (R Z7534 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3401,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1041,(R (R Z5222 u23 23) u87 87),Z1041,Z1041⟩,⟨Z1837,Z5868,Z1837,Z1837⟩,(R u49 Z2587 49)⟩,⟨⟨(R Z375 u16 16),Z3668,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1249 u87 87),(R (R Z5409 u60 60) u124 124),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z1985,Z6947,Z1985,Z1985⟩,Z2772⟩,⟨⟨(R u107 Z554 107),Z3879,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1389,(R (R Z5560 u23 23) u87 87),Z1389,Z1389⟩,⟨Z2089,(R (R (R (R Z7323 u16 16) u30 30) u80 80) u94 94),Z2089,Z2089⟩,(R u49 Z2898 49)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3237 u47 47),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z971,(R (R Z4952 u23 23) u87 87),Z971,Z971⟩,⟨Z1611,(R (R Z5750 u60 60) u124 124),Z1611,Z1611⟩,⟨(R u109 Z2357 109),(R (R Z7653 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u14 Z262 14),Z3464,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1099,Z5245,Z1099,Z1099⟩,⟨Z1875,(R (R Z6771 u16 16) u80 80),Z1875,Z1875⟩,Z2647⟩,⟨⟨Z402,Z3715,Z402,Z402⟩,⟨Z1290,Z5442,Z1290,Z1290⟩,⟨(R Z2022 u47 47),(R (R Z7056 u16 16) u80 80),(R Z2022 u47 47),(R Z2022 u47 47)⟩,Z2789⟩,⟨⟨Z605,Z4771,Z605,Z605⟩,⟨Z1413,(R (R (R (R Z5581 u23 23) u60 60) u87 87) u124 124),Z1413,Z1413⟩,⟨(R Z2178 u41 41),(R (R (R (R Z7364 u16 16) u30 30) u80 80) u94 94),(R Z2178 u41 41),(R Z2178 u41 41)⟩,Z2966⟩⟩,⟨⟨⟨Z158,(R u128 Z3310 128),Z158,Z158⟩,⟨Z997,(R (R Z4988 u60 60) u124 124),Z997,Z997⟩,⟨(R u128 Z1660 128),(R (R Z5808 u60 60) u124 124),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u49 Z2496 49),(R (R Z7703 u30 30) u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3551,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1137,Z5306,Z1137,Z1137⟩,⟨(R u45 Z1904 45),Z6804,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R Z2680 u124 124)⟩,⟨⟨(R u14 Z470 14),Z3763,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1317,(R (R Z5516 u23 23) u87 87),Z1317,Z1317⟩,⟨Z2052,(R (R Z7182 u16 16) u80 80),Z2052,Z2052⟩,(R Z2839 u87 87)⟩,⟨⟨(R u109 Z657 109),(R (R Z4817 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1442,Z5607,Z1442,Z1442⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),Z7399,(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨Z181,Z3351,Z181,Z181⟩,⟨Z1019,(R (R Z5048 u60 60) u124 124),Z1019,Z1019⟩,⟨(R Z1779 u97 97),Z5837,(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R u49 Z2531 49),(R (R Z7784 u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3613,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1219,(R (R Z5339 u23 23) u87 87),Z1219,Z1219⟩,⟨Z1964,(R (R Z6885 u16 16) u80 80),Z1964,Z1964⟩,Z2734⟩,⟨⟨(R Z508 u78 78),Z3830,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1353,(R (R Z5535 u23 23) u87 87),Z1353,Z1353⟩,⟨Z2068,(R (R Z7297 u16 16) u80 80),Z2068,Z2068⟩,Z2869⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4874,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R Z1491 u30 30),(R (R Z5640 u60 60) u124 124),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2270 107),(R (R Z7453 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3119 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3141 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4881,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1507,Z5648,Z1507,Z1507⟩,⟨(R Z2294 u124 124),Z7463,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z186,Z3375,Z186,Z186⟩,⟨Z1029,(R (R Z5054 u60 60) u124 124),Z1029,Z1029⟩,⟨(R u43 Z1789 43),Z5848,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),(R (R Z7792 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z354,Z3618,Z354,Z354⟩,⟨Z1238,(R (R Z5360 u60 60) u124 124),Z1238,Z1238⟩,⟨Z1970,(R (R Z6920 u16 16) u80 80),Z1970,Z1970⟩,Z2750⟩,⟨⟨(R u43 Z519 43),Z3847,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1358 u94 94),(R (R Z5540 u23 23) u87 87),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2078,(R (R Z7302 u16 16) u80 80),Z2078,Z2078⟩,(R u128 Z2877 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3189,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z929,Z4933,Z929,Z929⟩,⟨Z1584,(R (R Z5714 u60 60) u124 124),Z1584,Z1584⟩,⟨(R u45 Z2330 45),(R (R Z7597 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3437,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1076,(R (R Z5228 u23 23) u87 87),Z1076,Z1076⟩,⟨Z1856,(R (R Z6715 u16 16) u80 80),Z1856,Z1856⟩,(R u113 Z2604 113)⟩,⟨⟨Z382,Z3677,Z382,Z382⟩,⟨Z1254,Z5414,Z1254,Z1254⟩,⟨Z1991,Z6977,Z1991,Z1991⟩,Z2777⟩,⟨⟨Z565,Z3884,Z565,Z565⟩,⟨Z1398,(R (R Z5565 u23 23) u87 87),Z1398,Z1398⟩,⟨Z2094,(R (R Z7338 u16 16) u80 80),Z2094,Z2094⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u128 Z3246 128),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z985 u81 81) u87 87),(R (R Z4967 u23 23) u87 87),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R Z1622 u87 87),(R (R Z5780 u60 60) u124 124),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R Z2381 u78 78),(R (R Z7658 u30 30) u94 94),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z277,Z3496,Z277,Z277⟩,⟨Z1108,Z5263,Z1108,Z1108⟩,⟨Z1880,Z6781,Z1880,Z1880⟩,(R Z2654 u60 60)⟩,⟨⟨(R u1 Z423 1),Z3735,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1301 u81 81),(R (R Z5485 u60 60) u124 124),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2035,Z7070,Z2035,Z2035⟩,Z2815⟩,⟨⟨(R Z613 u80 80),(R (R Z4785 u23 23) u87 87),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1419,(R (R Z5586 u23 23) u87 87),Z1419,Z1419⟩,⟨(R Z2202 u105 105),(R (R Z7371 u16 16) u80 80),(R Z2202 u105 105),(R Z2202 u105 105)⟩,Z2979⟩⟩,⟨⟨⟨Z164,(R u128 (R Z3316 u124 124) 128),Z164,Z164⟩,⟨Z1002,Z5015,Z1002,Z1002⟩,⟨(R Z1754 u33 33),Z5818,(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u113 Z2511 113),(R (R Z7736 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z318,Z3566,Z318,Z318⟩,⟨(R Z1145 u94 94),(R (R Z5311 u60 60) u124 124),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 Z1931 109),(R (R Z6839 u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2694 49)⟩,⟨⟨(R u14 Z478 14),Z3774,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1328 u30 30),(R (R Z5521 u23 23) u87 87),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2057,(R (R Z7229 u30 30) u94 94),Z2057,Z2057⟩,Z2846⟩,⟨⟨(R Z665 u78 78),(R (R Z4824 u23 23) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1451,Z5625,Z1451,Z1451⟩,⟨(R u107 Z2239 107),Z7411,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u109 Z3150 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z776 u111 111),(R (R Z4895 u60 60) u124 124),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1514 u94 94),(R (R Z5660 u60 60) u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2309 45),Z7502,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z190,Z3388,Z190,Z190⟩,⟨Z1034,Z5199,Z1034,Z1034⟩,⟨(R u107 Z1815 107),Z5852,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),Z7805,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z360,Z3633,Z360,Z360⟩,⟨Z1242,(R (R Z5379 u60 60) u124 124),Z1242,Z1242⟩,⟨Z1976,(R (R Z6925 u16 16) u80 80),Z1976,Z1976⟩,Z2757⟩,⟨⟨(R u43 Z530 43),Z3868,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1362,(R (R (R (R Z5548 u23 23) u60 60) u87 87) u124 124),Z1362,Z1362⟩,⟨Z2082,(R (R Z7308 u16 16) u80 80),Z2082,Z2082⟩,(R u128 Z2881 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3201,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z933 u81 81),(R (R Z4938 u23 23) u87 87),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1599,(R (R Z5735 u60 60) u124 124),Z1599,Z1599⟩,⟨(R u45 Z2334 45),(R (R Z7601 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3454,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1090 u81 81) u87 87),(R (R Z5233 u23 23) u87 87),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1863,Z6726,Z1863,Z1863⟩,(R u113 Z2614 113)⟩,⟨⟨Z389,Z3688,Z389,Z389⟩,⟨(R Z1278 u17 17),(R (R Z5421 u23 23) u87 87),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z1995,(R (R Z7002 u30 30) u94 94),Z1995,Z1995⟩,Z2781⟩,⟨⟨(R Z588 u16 16),(R (R Z4737 u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1404,(R (R Z5572 u23 23) u87 87),Z1404,Z1404⟩,⟨Z2099,(R (R Z7347 u16 16) u80 80),Z2099,Z2099⟩,(R Z2942 u105 105)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u128 Z3294 128),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z990,(R (R Z4971 u23 23) u87 87),Z990,Z990⟩,⟨Z1630,Z5791,Z1630,Z1630⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z7674,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z289,Z3505,Z289,Z289⟩,⟨Z1124,Z5288,Z1124,Z1124⟩,⟨Z1885,Z6794,Z1885,Z1885⟩,Z2667⟩,⟨⟨(R u65 Z440 65),Z3741,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1306 u81 81),(R (R Z5509 u23 23) u87 87),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R Z2044 u111 111),(R (R Z7139 u30 30) u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2827⟩,⟨⟨(R Z617 u80 80),(R (R Z4796 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1427,(R (R Z5595 u60 60) u124 124),Z1427,Z1427⟩,⟨(R Z2206 u105 105),(R (R Z7383 u16 16) u80 80),(R Z2206 u105 105),(R Z2206 u105 105)⟩,Z2991⟩⟩,⟨⟨⟨Z174,Z3322,Z174,Z174⟩,⟨Z1006,Z5032,Z1006,Z1006⟩,⟨Z1770,(R (R Z5825 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u49 Z2523 49),Z7759,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z331,Z3578,Z331,Z331⟩,⟨Z1212,(R (R Z5328 u23 23) u87 87),Z1212,Z1212⟩,⟨Z1949,(R (R Z6849 u30 30) u94 94),Z1949,Z1949⟩,(R u113 Z2713 113)⟩,⟨⟨Z495,Z3800,Z495,Z495⟩,⟨Z1337,(R (R Z5526 u23 23) u87 87),Z1337,Z1337⟩,⟨Z2061,Z7255,Z2061,Z2061⟩,Z2853⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z4836,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨(R Z1462 u124 124),Z5630,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u43 Z2243 43),Z7428,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3163,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z907 u17 17),(R (R Z4901 u60 60) u124 124),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1518,Z5685,Z1518,Z1518⟩,⟨(R u109 Z2315 109),(R (R Z7522 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3394,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1038,Z5207,Z1038,Z1038⟩,⟨(R u107 Z1828 107),(R (R Z5863 u60 60) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2575⟩,⟨⟨Z369,Z3652,Z369,Z369⟩,⟨Z1246,Z5399,Z1246,Z1246⟩,⟨Z1982,(R (R Z6929 u16 16) u80 80),Z1982,Z1982⟩,Z2769⟩,⟨⟨(R u107 Z547 107),Z3876,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1383,(R (R Z5555 u23 23) u87 87),Z1383,Z1383⟩,⟨Z2086,(R (R Z7314 u16 16) u80 80),Z2086,Z2086⟩,(R u128 Z2886 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3234 u47 47) u64 64),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z959 u17 17) u23 23),(R (R Z4949 u60 60) u124 124),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1605,Z5746,Z1605,Z1605⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7643 u30 30) u94 94),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R u14 Z249 14),Z3460,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1095,Z5242,Z1095,Z1095⟩,⟨Z1869,(R (R Z6767 u16 16) u80 80),Z1869,Z1869⟩,Z2628⟩,⟨⟨Z398,Z3710,Z398,Z398⟩,⟨Z1284,Z5439,Z1284,Z1284⟩,⟨(R Z2018 u47 47),(R (R Z7007 u30 30) u94 94),(R Z2018 u47 47),(R Z2018 u47 47)⟩,Z2785⟩,⟨⟨Z593,Z4747,Z593,Z593⟩,⟨Z1410,(R (R (R (R Z5578 u23 23) u60 60) u87 87) u124 124),Z1410,Z1410⟩,⟨Z2175,(R (R Z7358 u16 16) u80 80),Z2175,Z2175⟩,Z2963⟩⟩,⟨⟨⟨Z146,(R u128 Z3304 128),Z146,Z146⟩,⟨Z994,(R (R Z4977 u23 23) u87 87),Z994,Z994⟩,⟨(R (R Z1650 u16 16) u64 64),Z5798,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u128 Z2478 128),Z7682,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z296,Z3521,Z296,Z296⟩,⟨Z1131,(R (R Z5300 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1889,Z6798,Z1889,Z1889⟩,(R Z2676 u124 124)⟩,⟨⟨Z459,Z3760,Z459,Z459⟩,⟨Z1311,(R (R Z5513 u23 23) u87 87),Z1311,Z1311⟩,⟨Z2049,(R (R Z7176 u16 16) u80 80),Z2049,Z2049⟩,(R Z2836 u87 87)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z4813 u23 23) u87 87),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R Z1437 u60 60),Z5604,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u43 Z2222 43),(R (R Z7389 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2995 u124 124)⟩⟩,⟨⟨⟨Z178,Z3327,Z178,Z178⟩,⟨Z1016,(R (R Z5039 u60 60) u124 124),Z1016,Z1016⟩,⟨Z1775,Z5834,Z1775,Z1775⟩,⟨(R u49 Z2528 49),(R (R Z7777 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z344,Z3589,Z344,Z344⟩,⟨Z1216,(R (R Z5336 u23 23) u87 87),Z1216,Z1216⟩,⟨Z1956,(R (R Z6854 u30 30) u94 94),Z1956,Z1956⟩,(R u113 Z2720 113)⟩,⟨⟨Z505,Z3825,Z505,Z505⟩,⟨Z1347,(R (R Z5530 u23 23) u87 87),Z1347,Z1347⟩,⟨Z2065,Z7288,Z2065,Z2065⟩,(R Z2865 u64 64)⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4868,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1477,(R (R Z5635 u60 60) u124 124),Z1477,Z1477⟩,⟨(R u43 Z2249 43),(R (R Z7444 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z3182 u30 30) u64 64),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z923,(R (R Z4923 u23 23) u87 87),Z923,Z923⟩,⟨Z1576,(R (R Z5699 u60 60) u124 124),Z1576,Z1576⟩,⟨(R u109 Z2326 109),(R (R Z7537 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3418,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1042,(R (R Z5223 u23 23) u87 87),Z1042,Z1042⟩,⟨Z1841,(R (R Z5869 u60 60) u124 124),Z1841,Z1841⟩,(R u49 Z2588 49)⟩,⟨⟨(R Z377 u16 16),Z3670,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1250 u87 87),Z5410,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z1986,Z6954,Z1986,Z1986⟩,Z2773⟩,⟨⟨(R u107 Z556 107),Z3880,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1390,(R (R Z5561 u23 23) u87 87),Z1390,Z1390⟩,⟨Z2090,(R (R Z7333 u16 16) u80 80),Z2090,Z2090⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u128 Z3238 128),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z972,Z4957,Z972,Z972⟩,⟨Z1614,(R (R Z5751 u60 60) u124 124),Z1614,Z1614⟩,⟨(R u109 Z2358 109),(R (R Z7654 u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z263,Z3465,Z263,Z263⟩,⟨Z1101,Z5247,Z1101,Z1101⟩,⟨Z1876,(R (R Z6773 u16 16) u80 80),Z1876,Z1876⟩,(R Z2649 u60 60)⟩,⟨⟨(R Z403 u80 80),Z3716,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1292,(R (R Z5451 u60 60) u124 124),Z1292,Z1292⟩,⟨Z2026,(R (R (R (R Z7059 u16 16) u30 30) u80 80) u94 94),Z2026,Z2026⟩,Z2792⟩,⟨⟨Z606,Z4780,Z606,Z606⟩,⟨Z1414,(R (R Z5582 u23 23) u87 87),Z1414,Z1414⟩,⟨Z2195,(R (R (R (R Z7365 u16 16) u30 30) u80 80) u94 94),Z2195,Z2195⟩,(R Z2968 u60 60)⟩⟩,⟨⟨⟨Z159,(R u128 (R Z3311 u124 124) 128),Z159,Z159⟩,⟨Z998,Z4989,Z998,Z998⟩,⟨(R u128 Z1669 128),(R (R Z5811 u60 60) u124 124),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7709,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z300,Z3553,Z300,Z300⟩,⟨Z1140,(R (R Z5307 u60 60) u124 124),Z1140,Z1140⟩,⟨(R Z1913 u33 33),Z6819,(R Z1913 u33 33),(R Z1913 u33 33)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u14 Z471 14),Z3764,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1321,(R (R Z5517 u23 23) u87 87),Z1321,Z1321⟩,⟨Z2053,(R (R Z7184 u16 16) u80 80),Z2053,Z2053⟩,Z2840⟩,⟨⟨(R u109 Z659 109),(R (R Z4818 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1444,(R (R Z5614 u60 60) u124 124),Z1444,Z1444⟩,⟨(R u107 Z2228 107),Z7401,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2999⟩⟩,⟨⟨⟨Z182,Z3352,Z182,Z182⟩,⟨Z1021,Z5050,Z1021,Z1021⟩,⟨(R Z1780 u97 97),(R (R Z5840 u60 60) u124 124),(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u49 Z2532 49),(R (R Z7787 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3614,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1220,Z5348,Z1220,Z1220⟩,⟨Z1965,(R (R Z6892 u30 30) u94 94),Z1965,Z1965⟩,Z2736⟩,⟨⟨(R Z510 u78 78),Z3840,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1354 u94 94),(R (R Z5536 u23 23) u87 87),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2069,(R (R (R (R Z7298 u16 16) u30 30) u80 80) u94 94),Z2069,Z2069⟩,Z2870⟩,⟨⟨(R Z750 u47 47),Z4876,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1503,Z5643,Z1503,Z1503⟩,⟨(R u107 Z2272 107),(R (R Z7455 u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3143 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4884,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1509,(R (R Z5650 u60 60) u124 124),Z1509,Z1509⟩,⟨(R u45 Z2299 45),Z7465,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z187,Z3378,Z187,Z187⟩,⟨Z1030,(R (R Z5055 u60 60) u124 124),Z1030,Z1030⟩,⟨(R u43 Z1792 43),Z5849,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2553 113),Z7797,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z356,Z3619,Z356,Z356⟩,⟨Z1239,Z5362,Z1239,Z1239⟩,⟨Z1972,(R (R Z6922 u16 16) u80 80),Z1972,Z1972⟩,Z2751⟩,⟨⟨(R u43 Z521 43),Z3854,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1359 u94 94),(R (R Z5541 u23 23) u87 87),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2079,(R (R Z7303 u16 16) u80 80),Z2079,Z2079⟩,Z2878⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u128 Z3195 128),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z930 u81 81),(R (R Z4934 u60 60) u124 124),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1585,(R (R Z5722 u60 60) u124 124),Z1585,Z1585⟩,⟨(R u45 Z2331 45),(R (R Z7598 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3439,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1077,(R (R Z5230 u23 23) u87 87),Z1077,Z1077⟩,⟨Z1858,Z6717,Z1858,Z1858⟩,(R u113 Z2605 113)⟩,⟨⟨Z383,Z3680,Z383,Z383⟩,⟨Z1255,(R (R Z5415 u60 60) u124 124),Z1255,Z1255⟩,⟨Z1992,Z6978,Z1992,Z1992⟩,Z2778⟩,⟨⟨Z579,Z3885,Z579,Z579⟩,⟨Z1399,(R (R Z5568 u23 23) u87 87),Z1399,Z1399⟩,⟨Z2095,(R (R Z7339 u16 16) u80 80),Z2095,Z2095⟩,(R u113 Z2930 113)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3263 u111 111),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z986 u81 81),(R (R Z4968 u23 23) u87 87),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1623 u87 87),(R (R Z5783 u60 60) u124 124),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨Z2435,Z7664,Z2435,Z2435⟩⟩,⟨⟨Z283,Z3498,Z283,Z283⟩,⟨Z1111,(R (R Z5265 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1882,(R (R Z6784 u30 30) u94 94),Z1882,Z1882⟩,Z2661⟩,⟨⟨(R Z429 u41 41),Z3737,(R Z429 u41 41),(R Z429 u41 41)⟩,⟨(R Z1302 u81 81),(R (R Z5500 u60 60) u124 124),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2038,(R (R Z7073 u30 30) u94 94),Z2038,Z2038⟩,Z2818⟩,⟨⟨(R Z614 u80 80),Z4790,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1421,Z5587,Z1421,Z1421⟩,⟨(R Z2203 u105 105),(R (R Z7373 u16 16) u80 80),(R Z2203 u105 105),(R Z2203 u105 105)⟩,Z2982⟩⟩,⟨⟨⟨Z165,Z3317,Z165,Z165⟩,⟨Z1003,(R (R Z5018 u60 60) u124 124),Z1003,Z1003⟩,⟨(R Z1755 u33 33),Z5819,(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u113 Z2512 113),(R (R Z7737 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3572,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1146 u94 94),(R (R Z5313 u23 23) u87 87),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z1939 u97 97),Z6840,(R Z1939 u97 97),(R Z1939 u97 97)⟩,(R u49 Z2700 49)⟩,⟨⟨Z483,Z3793,Z483,Z483⟩,⟨(R Z1330 u30 30),(R (R Z5522 u23 23) u87 87),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2058,Z7233,Z2058,Z2058⟩,Z2847⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R (R Z4825 u23 23) u87 87),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1453,Z5627,Z1453,Z1453⟩,⟨(R u107 Z2240 107),(R (R Z7414 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u109 Z3151 109),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z894,(R (R Z4898 u60 60) u124 124),Z894,Z894⟩,⟨(R Z1515 u94 94),(R (R Z5669 u60 60) u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2310 45),(R (R Z7503 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z191,Z3390,Z191,Z191⟩,⟨Z1035,Z5203,Z1035,Z1035⟩,⟨(R u107 Z1818 107),(R (R Z5854 u60 60) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),Z7837,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z363,Z3637,Z363,Z363⟩,⟨Z1243,(R (R Z5387 u60 60) u124 124),Z1243,Z1243⟩,⟨Z1979,(R (R Z6926 u16 16) u80 80),Z1979,Z1979⟩,Z2762⟩,⟨⟨(R u43 Z531 43),Z3873,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1365,(R (R Z5551 u23 23) u87 87),Z1365,Z1365⟩,⟨Z2083,(R (R Z7310 u16 16) u80 80),Z2083,Z2083⟩,Z2882⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3209 u94 94),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z934 u81 81),Z4940,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1601,Z5736,Z1601,Z1601⟩,⟨(R u45 Z2335 45),(R (R Z7603 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3455,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1091 u81 81) u87 87),Z5236,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1864,(R (R Z6732 u16 16) u80 80),Z1864,Z1864⟩,(R u113 Z2616 113)⟩,⟨⟨Z391,Z3690,Z391,Z391⟩,⟨(R Z1279 u17 17),(R (R (R (R Z5428 u23 23) u60 60) u87 87) u124 124),(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨Z1996,(R (R Z7003 u30 30) u94 94),Z1996,Z1996⟩,Z2782⟩,⟨⟨Z589,Z4739,Z589,Z589⟩,⟨Z1407,(R (R (R (R Z5574 u23 23) u60 60) u87 87) u124 124),Z1407,Z1407⟩,⟨Z2100,(R (R (R (R Z7353 u16 16) u30 30) u80 80) u94 94),Z2100,Z2100⟩,Z2946⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u128 Z3298 128),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z991,(R (R Z4974 u23 23) u87 87),Z991,Z991⟩,⟨(R (R Z1647 u30 30) u64 64),Z5792,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z7675,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z292,Z3506,Z292,Z292⟩,⟨Z1125,(R (R Z5289 u60 60) u124 124),Z1125,Z1125⟩,⟨Z1886,Z6795,Z1886,Z1886⟩,Z2670⟩,⟨⟨(R u65 Z446 65),Z3756,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,(R (R Z5510 u23 23) u87 87),Z1307,Z1307⟩,⟨(R Z2046 u111 111),(R (R Z7141 u30 30) u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2830⟩,⟨⟨Z618,Z4804,Z618,Z618⟩,⟨Z1430,Z5600,Z1430,Z1430⟩,⟨(R u43 Z2212 43),(R (R Z7384 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2992⟩⟩,⟨⟨⟨Z175,Z3324,Z175,Z175⟩,⟨Z1007,(R (R Z5033 u60 60) u124 124),Z1007,Z1007⟩,⟨Z1771,Z5828,Z1771,Z1771⟩,⟨(R u49 Z2525 49),(R (R Z7772 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z333,Z3581,Z333,Z333⟩,⟨Z1213,(R (R Z5329 u23 23) u87 87),Z1213,Z1213⟩,⟨Z1950,(R (R Z6850 u30 30) u94 94),Z1950,Z1950⟩,(R u113 Z2714 113)⟩,⟨⟨Z499,Z3810,Z499,Z499⟩,⟨Z1341,(R (R Z5527 u23 23) u87 87),Z1341,Z1341⟩,⟨Z2062,(R (R Z7257 u30 30) u94 94),Z2062,Z2062⟩,Z2859⟩,⟨⟨(R (R u14 Z696 14) u30 30),Z4841,(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨(R Z1463 u124 124),Z5631,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u43 Z2244 43),Z7429,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3179 u64 64),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z920,(R (R Z4902 u60 60) u124 124),Z920,Z920⟩,⟨Z1572,(R (R Z5690 u60 60) u124 124),Z1572,Z1572⟩,⟨(R u109 Z2316 109),Z7526,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3395,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1039,Z5218,Z1039,Z1039⟩,⟨(R u107 Z1830 107),(R (R Z5866 u60 60) u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u49 Z2576 49)⟩,⟨⟨Z372,Z3653,Z372,Z372⟩,⟨Z1247,(R (R Z5400 u60 60) u124 124),Z1247,Z1247⟩,⟨Z1983,(R (R Z6930 u16 16) u80 80),Z1983,Z1983⟩,Z2770⟩,⟨⟨(R u107 Z548 107),Z3877,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1385,(R (R (R (R Z5556 u23 23) u60 60) u87 87) u124 124),Z1385,Z1385⟩,⟨Z2087,(R (R Z7315 u16 16) u80 80),Z2087,Z2087⟩,Z2889⟩⟩,⟨⟨⟨Z87,(R (R Z3235 u47 47) u64 64),Z87,Z87⟩,⟨(R Z960 u17 17),Z4950,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1608,(R (R Z5747 u60 60) u124 124),Z1608,Z1608⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7647,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R u14 Z258 14),Z3462,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1096,Z5243,Z1096,Z1096⟩,⟨Z1873,(R (R Z6769 u16 16) u80 80),Z1873,Z1873⟩,Z2634⟩,⟨⟨(R Z400 u80 80),Z3712,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1286,(R (R Z5440 u60 60) u124 124),Z1286,Z1286⟩,⟨(R Z2020 u47 47),Z7031,(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z2786⟩,⟨⟨Z594,(R (R Z4748 u60 60) u124 124),Z594,Z594⟩,⟨Z1411,(R (R Z5579 u23 23) u87 87),Z1411,Z1411⟩,⟨(R Z2176 u41 41),(R (R (R (R Z7362 u16 16) u30 30) u80 80) u94 94),(R Z2176 u41 41),(R Z2176 u41 41)⟩,Z2964⟩⟩,⟨⟨⟨Z149,(R u128 Z3305 128),Z149,Z149⟩,⟨Z995,(R (R Z4978 u23 23) u87 87),Z995,Z995⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5799 u60 60) u124 124),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z7688 u30 30) u94 94),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R Z297 u78 78),Z3524,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1133,Z5303,Z1133,Z1133⟩,⟨Z1890,Z6801,Z1890,Z1890⟩,(R Z2678 u124 124)⟩,⟨⟨(R u14 Z460 14),Z3761,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1315,(R (R Z5514 u23 23) u87 87),Z1315,Z1315⟩,⟨Z2050,(R (R Z7178 u16 16) u80 80),Z2050,Z2050⟩,(R Z2837 u87 87)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R Z4814 u23 23) u87 87),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1440,(R (R Z5605 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u43 Z2223 43),(R (R Z7390 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨Z179,Z3328,Z179,Z179⟩,⟨Z1017,(R (R Z5044 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1777,(R (R Z5835 u60 60) u124 124),Z1777,Z1777⟩,⟨(R u49 Z2529 49),(R (R Z7782 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3591,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1217,(R (R (R (R Z5337 u23 23) u60 60) u87 87) u124 124),Z1217,Z1217⟩,⟨Z1959,Z6857,Z1959,Z1959⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z506 u78 78),Z3827,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1348,(R (R Z5532 u23 23) u87 87),Z1348,Z1348⟩,⟨Z2066,(R (R Z7293 u16 16) u80 80),Z2066,Z2066⟩,Z2867⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4871,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1489 u30 30),Z5636,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2251 43),Z7448,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z3184 u30 30) u64 64),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z924,Z4925,Z924,Z924⟩,⟨Z1578,Z5701,Z1578,Z1578⟩,⟨(R u109 Z2327 109),Z7552,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3432,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1063 u17 17) u23 23),(R (R Z5224 u23 23) u87 87),(R (R Z1063 u17 17) u23 23),(R (R Z1063 u17 17) u23 23)⟩,⟨Z1849,(R (R Z5870 u60 60) u124 124),Z1849,Z1849⟩,(R u49 Z2591 49)⟩,⟨⟨(R Z378 u16 16),Z3671,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1251 u87 87),Z5411,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z1988,(R (R Z6962 u30 30) u94 94),Z1988,Z1988⟩,Z2774⟩,⟨⟨(R u107 Z557 107),Z3881,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1394,(R (R Z5562 u23 23) u87 87),Z1394,Z1394⟩,⟨Z2091,(R (R (R (R Z7334 u16 16) u30 30) u80 80) u94 94),Z2091,Z2091⟩,(R Z2916 u41 41)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u128 Z3239 128),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z982,Z4962,Z982,Z982⟩,⟨Z1617,(R (R Z5758 u60 60) u124 124),Z1617,Z1617⟩,⟨(R u109 Z2360 109),(R (R Z7655 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u14 Z267 14),Z3467,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1102,Z5253,Z1102,Z1102⟩,⟨Z1877,(R (R Z6774 u16 16) u80 80),Z1877,Z1877⟩,(R Z2650 u60 60)⟩,⟨⟨(R Z404 u80 80),Z3719,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1293,(R (R Z5461 u60 60) u124 124),Z1293,Z1293⟩,⟨Z2028,(R (R Z7062 u16 16) u80 80),Z2028,Z2028⟩,Z2795⟩,⟨⟨Z607,(R (R Z4781 u60 60) u124 124),Z607,Z607⟩,⟨Z1415,(R (R Z5583 u23 23) u87 87),Z1415,Z1415⟩,⟨Z2197,(R (R (R (R Z7366 u16 16) u30 30) u80 80) u94 94),Z2197,Z2197⟩,(R Z2970 u60 60)⟩⟩,⟨⟨⟨Z160,(R u128 (R Z3312 u124 124) 128),Z160,Z160⟩,⟨Z999,(R (R Z4999 u60 60) u124 124),Z999,Z999⟩,⟨(R (R Z1672 u80 80) u94 94),Z5813,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2506 113),(R (R Z7733 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z302,Z3555,Z302,Z302⟩,⟨(R Z1142 u94 94),Z5308,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u109 Z1918 109),(R (R Z6820 u30 30) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u49 Z2687 49)⟩,⟨⟨(R u14 Z472 14),Z3765,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1322,(R (R (R (R Z5518 u23 23) u60 60) u87 87) u124 124),Z1322,Z1322⟩,⟨Z2054,(R (R Z7186 u16 16) u80 80),Z2054,Z2054⟩,Z2841⟩,⟨⟨(R u109 Z660 109),(R (R Z4821 u23 23) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1445,Z5617,Z1445,Z1445⟩,⟨(R u107 Z2229 107),(R (R Z7402 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u43 Z3011 43)⟩⟩,⟨⟨⟨Z183,Z3357,Z183,Z183⟩,⟨Z1026,(R (R Z5051 u60 60) u124 124),Z1026,Z1026⟩,⟨(R Z1781 u97 97),Z5843,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u113 Z2549 113),(R (R Z7788 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3615,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1221,(R (R Z5349 u60 60) u124 124),Z1221,Z1221⟩,⟨Z1967,(R (R Z6901 u16 16) u80 80),Z1967,Z1967⟩,Z2742⟩,⟨⟨(R Z511 u78 78),Z3842,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1355 u94 94),(R (R Z5537 u23 23) u87 87),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2072,(R (R Z7299 u16 16) u80 80),Z2072,Z2072⟩,(R u128 Z2871 128)⟩,⟨⟨Z761,Z4878,Z761,Z761⟩,⟨Z1504,(R (R Z5644 u60 60) u124 124),Z1504,Z1504⟩,⟨(R u107 Z2273 107),(R (R Z7456 u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3134 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37595 ok37595)
