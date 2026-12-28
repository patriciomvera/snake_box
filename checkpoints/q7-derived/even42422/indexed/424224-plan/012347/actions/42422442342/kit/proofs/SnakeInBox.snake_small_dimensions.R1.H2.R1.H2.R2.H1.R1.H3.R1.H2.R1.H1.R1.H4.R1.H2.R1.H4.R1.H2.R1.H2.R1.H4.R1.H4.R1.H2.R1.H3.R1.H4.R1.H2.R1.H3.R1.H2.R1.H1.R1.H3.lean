import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s36640 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 207143) (lf 8386134664569892) (lf 3589)) (node (lf 14376787499) (lf 22560133136) (lf 14376787499) (lf 14376787499)) (node (lf 34276212399) (lf 12804402738216) (lf 34276212399) (lf 34276212399)) (node (lf 124647) (lf 17622159654948) (lf 124647) (lf 124647))) (node (node (lf 27824823943) (lf 221525) (lf 9023576803957798) (lf 27824823943)) (node (lf 6697148857535630) (lf 15420031537168) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 54365831) (lf 17484844941356) (lf 54365831) (lf 54365831)) (node (lf 65920747) (lf 15971293122640) (lf 65920747) (lf 65920747))) (node (node (lf 29173822101) (lf 51144720) (lf 16378886649904) (lf 29173822101)) (node (lf 15717386773) (lf 7049401782529048) (lf 15717386773) (lf 15717386773)) (node (lf 7825252091006094) (lf 14183076237364) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 15733664309) (lf 17610473240584) (lf 15733664309) (lf 15733664309))) (node (node (lf 5299825684776764422) (lf 28505319476) (lf 16244131530812) (lf 5299825684776764422)) (node (lf 25818386584) (lf 14177439082526) (lf 25818386584) (lf 25818386584)) (node (lf 31765077) (lf 7895481355115584) (lf 31765077) (lf 31765077)) (node (lf 34290392767) (lf 6204151675507732) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 18098693) (lf 197939) (lf 16377276037156) (lf 18098693)) (node (lf 14645746219) (lf 25786603536) (lf 14645746219) (lf 14645746219)) (node (lf 8949980942916766) (lf 12805191785516) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 62247653) (lf 14527771484202) (lf 62247653) (lf 62247653))) (node (node (lf 21258769) (lf 221537) (lf 6908804147998762) (lf 21258769)) (node (lf 8737020433) (lf 6414433812757528) (lf 8737020433) (lf 8737020433)) (node (lf 5912387943877871624) (lf 7893829671742510) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29138479) (lf 10188751906824) (lf 29138479) (lf 29138479))) (node (node (lf 79509) (lf 34124367376) (lf 8601228238968880) (lf 79509)) (node (lf 24878343847) (lf 7261744967225368) (lf 24878343847) (lf 24878343847)) (node (lf 59089615) (lf 7260786921075766) (lf 59089615) (lf 59089615)) (node (lf 66973367) (lf 5992632319232014) (lf 66973367) (lf 66973367))) (node (node (lf 5513169417) (lf 14182435036224) (lf 16799526607932) (lf 5513169417)) (node (lf 33738815147) (lf 7894102402167838) (lf 33738815147) (lf 33738815147)) (node (lf 47691) (lf 15420843147342) (lf 47691) (lf 47691)) (node (lf 33866305) (lf 13076581087252) (lf 33866305) (lf 33866305)))) (node (node (node (lf 6977933276680327) (lf 205117) (lf 8390120394250276) (lf 6977933276680327)) (node (lf 8468059687) (lf 17478134029328) (lf 8468059687) (lf 8468059687)) (node (lf 34544647865) (lf 12806265531436) (lf 34544647865) (lf 34544647865)) (node (lf 62771943) (lf 15972895346736) (lf 62771943) (lf 62771943))) (node (node (lf 9716666117399556) (lf 219505) (lf 8175853869497386) (lf 9716666117399556)) (node (lf 15450533427) (lf 11977602127896) (lf 15450533427) (lf 15450533427)) (node (lf 8177644761352328) (lf 7472854154121262) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 29153841) (lf 7329775102217224) (lf 29153841) (lf 29153841))) (node (node (lf 17055249) (lf 13424767036446) (lf 17616110385202) (lf 17055249)) (node (lf 8668436843023510) (lf 6415121812836382) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 32940337813) (lf 8951011183467574) (lf 32940337813) (lf 32940337813)) (node (lf 128755) (lf 12113702576142) (lf 128755) (lf 128755))) (node (node (lf 14105727497) (lf 28505337940) (lf 9023170124238928) (lf 14105727497)) (node (lf 97855) (lf 7895889108576286) (lf 97855) (lf 97855)) (node (lf 104091) (lf 16236078480904) (lf 104091) (lf 104091)) (node (lf 198921) (lf 7329778860313636) (lf 198921) (lf 198921)))) (node (node (node (lf 26883461766) (lf 197959) (lf 12666679619622) (lf 26883461766)) (node (lf 25682075303) (lf 17479207775248) (lf 25682075303) (lf 25682075303)) (node (lf 11427678725) (lf 14594320924716) (lf 11427678725) (lf 11427678725)) (node (lf 16267907625) (lf 31197024316) (lf 16267907625) (lf 16267907625))) (node (node (lf 48049811) (lf 210303) (lf 9023989657692202) (lf 48049811)) (node (lf 15718443571) (lf 7259958260816920) (lf 15718443571) (lf 15718443571)) (node (lf 106063) (lf 15417615608884) (lf 106063) (lf 106063)) (node (lf 33858097) (lf 8315624722817032) (lf 33858097) (lf 33858097))) (node (node (lf 5262036981152760836) (lf 26222821420) (lf 8175855748545592) (lf 5262036981152760836)) (node (lf 16257413673) (lf 15414394378270) (lf 16257413673) (lf 16257413673)) (node (lf 111303) (lf 8950599403475002) (lf 111303) (lf 111303)) (node (lf 67234028) (lf 8316587600804878) (lf 67234028) (lf 67234028))) (node (node (lf 24874666633) (lf 15413589061648) (lf 24874666633) (lf 24874666633)) (node (lf 17062196767) (lf 6767379195386920) (lf 17062196767) (lf 17062196767)) (node (lf 34553049809) (lf 14522669618212) (lf 34553049809) (lf 34553049809)) (node (lf 220441) (lf 6274934884556836) (lf 220441) (lf 220441))))) (node (node (node (node (lf 9735) (lf 197931) (lf 6697697108586532) (lf 9735)) (node (lf 5372024291182003210) (lf 12804386476048) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 34275686071) (lf 8950047231737896) (lf 34275686071) (lf 34275686071)) (node (lf 124611) (lf 29974100006) (lf 124611) (lf 124611))) (node (node (lf 27690344070) (lf 217431) (lf 6697148158074922) (lf 27690344070)) (node (lf 8386960790473870) (lf 27680349200) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 14112034373) (lf 13217510221870) (lf 14112034373) (lf 14112034373)) (node (lf 61707947) (lf 16797537462352) (lf 61707947) (lf 61707947))) (node (node (lf 14868143221908) (lf 26221245456) (lf 8316592164207664) (lf 14868143221908)) (node (lf 93751) (lf 8949357889481752) (lf 93751) (lf 93751)) (node (lf 107089) (lf 17481623703604) (lf 107089) (lf 107089)) (node (lf 13096641922902068) (lf 8316999112361992) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 24606232199) (lf 13425310200886) (lf 15970863194172) (lf 24606232199)) (node (lf 8202774059) (lf 17475986548766) (lf 8202774059) (lf 8202774059)) (node (lf 25473561) (lf 15418964099136) (lf 25473561) (lf 25473561)) (node (lf 9024755801373886) (lf 12114507882516) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 10228231) (lf 212277) (lf 8316590553594916) (lf 10228231)) (node (lf 14645746213) (lf 30089959440) (lf 14645746213) (lf 14645746213)) (node (lf 17071677) (lf 14591904996396) (lf 17071677) (lf 17071677)) (node (lf 64346853) (lf 16385210637354) (lf 64346853) (lf 64346853))) (node (node (lf 4938833749578622995) (lf 207203) (lf 8386547786739754) (lf 4938833749578622995)) (node (lf 17064489) (lf 7469964983286808) (lf 17064489) (lf 17064489)) (node (lf 28104298121) (lf 7049679613228078) (lf 28104298121) (lf 28104298121)) (node (lf 34288291503) (lf 6203737748031496) (lf 34288291503) (lf 34288291503))) (node (node (lf 16530959) (lf 13423691717656) (lf 12668290232370) (lf 16530959)) (node (lf 33201943223) (lf 8950594840072216) (lf 33201943223) (lf 33201943223)) (node (lf 43603) (lf 8949636793922614) (lf 43603) (lf 43603)) (node (lf 17345866297) (lf 6696319766251534) (lf 17345866297) (lf 17345866297))) (node (node (lf 14105727527) (lf 17480969944128) (lf 8319480261300286) (lf 14105727527)) (node (lf 17205419664554) (lf 7261196016713758) (lf 17205419664554) (lf 17205419664554)) (node (lf 63059) (lf 17484844953696) (lf 63059) (lf 63059)) (node (lf 67486401) (lf 16237689075732) (lf 67486401) (lf 67486401)))) (node (node (node (lf 9808650761) (lf 205119) (lf 9023988852385828) (lf 9808650761)) (node (lf 14914706987) (lf 26862446608) (lf 14914706987) (lf 14914706987)) (node (lf 17618139967664) (lf 15417615608876) (lf 17618139967664) (lf 17618139967664)) (node (lf 64872167) (lf 17620552187952) (lf 64872167) (lf 64872167))) (node (node (lf 55913107) (lf 207221) (lf 8598478654572586) (lf 55913107)) (node (lf 5516420955041973266) (lf 13214557427736) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 28089931) (lf 14179597589550) (lf 28089931) (lf 28089931)) (node (lf 33873489) (lf 6485625043702792) (lf 33873489) (lf 33873489))) (node (node (lf 25440785) (lf 13770109259806) (lf 9021516830253106) (lf 25440785)) (node (lf 7664855577) (lf 7470652983365662) (lf 7664855577) (lf 7664855577)) (node (lf 16796599297172) (lf 15417621921846) (lf 16796599297172) (lf 16796599297172)) (node (lf 66975467) (lf 12663458394126) (lf 66975467) (lf 66975467))) (node (node (lf 24874667685) (lf 34142485624) (lf 8601235755161704) (lf 24874667685)) (node (lf 17062723131) (lf 17475986583582) (lf 17062723131) (lf 17062723131)) (node (lf 49759) (lf 15348102881294) (lf 49759) (lf 49759)) (node (lf 197903) (lf 6204153822991396) (lf 197903) (lf 197903)))) (node (node (node (lf 11279883) (lf 213321) (lf 13491315439654) (lf 11279883)) (node (lf 32128197295) (lf 14593515615248) (lf 32128197295) (lf 32128197295)) (node (lf 55939781) (lf 14183076237356) (lf 55939781) (lf 55939781)) (node (lf 31333140680) (lf 32804497468) (lf 31333140680) (lf 31333140680))) (node (node (lf 78361) (lf 217471) (lf 8597242509288496) (lf 78361)) (node (lf 7126927893) (lf 8948808133663768) (lf 7126927893) (lf 7126927893)) (node (lf 6020685853485732878) (lf 13768878748724) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 12956659544530992) (lf 12662653087752) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 5263726381305709572) (lf 30115938348) (lf 9021517635559480) (lf 5263726381305709572)) (node (lf 5624718865320142888) (lf 6415534129699870) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 126675) (lf 8951011720338490) (lf 126675) (lf 126675)) (node (lf 17076903487) (lf 9023161265868814) (lf 17076903487) (lf 17076903487))) (node (node (lf 31321318057) (lf 21217950736) (lf 31321318057) (lf 31321318057)) (node (lf 17062190623) (lf 8948810281147432) (lf 17062190623) (lf 17062190623)) (node (lf 17622443339984) (lf 14524548673572) (lf 17622443339984) (lf 17622443339984)) (node (lf 218399) (lf 7330466055086116) (lf 218399) (lf 218399))))) (node (node (node (node (lf 75399) (lf 208171) (lf 8386546981433380) (lf 75399)) (node (lf 61430955) (lf 14591099686928) (lf 61430955) (lf 61430955)) (node (lf 25683648159) (lf 14178792283176) (lf 25683648159) (lf 25683648159)) (node (lf 30724709) (lf 15348110221354) (lf 30724709) (lf 30724709))) (node (node (lf 6581132809) (lf 218459) (lf 8315629286219818) (lf 6581132809)) (node (lf 8737021481) (lf 17483234322448) (lf 8737021481) (lf 8737021481)) (node (lf 10890807817) (lf 15416541866030) (lf 10890807817) (lf 10890807817)) (node (lf 121579) (lf 17623919951980) (lf 121579) (lf 121579))) (node (node (lf 79387) (lf 26894700560) (lf 8177091625394224) (lf 79387)) (node (lf 8470160935) (lf 7471889128649752) (lf 8470160935) (lf 8470160935)) (node (lf 25469519) (lf 17482429013044) (lf 25469519) (lf 25469519)) (node (lf 126583) (lf 8599298724896776) (lf 126583) (lf 126583))) (node (node (lf 12530342776454) (lf 13770116599866) (lf 17620136927292) (lf 12530342776454)) (node (lf 5660817894048293930) (lf 7471615056047134) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 59093717) (lf 14183087250504) (lf 59093717) (lf 59093717)) (node (lf 17347441249) (lf 6697282644239380) (lf 17347441249) (lf 17347441249)))) (node (node (node (lf 39654023) (lf 219447) (lf 8176265381054500) (lf 39654023)) (node (lf 8468586027) (lf 12530312829968) (lf 8468586027) (lf 8468586027)) (node (lf 8740172337) (lf 24441808940) (lf 8740172337) (lf 8740172337)) (node (lf 60132005) (lf 12255710962736) (lf 60132005) (lf 60132005))) (node (node (lf 47001235) (lf 200045) (lf 14316489177130) (lf 47001235)) (node (lf 25950510761) (lf 11565284741144) (lf 25950510761) (lf 25950510761)) (node (lf 31325522569) (lf 12805208044590) (lf 31325522569) (lf 31325522569)) (node (lf 17486886587566) (lf 6907425195051016) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 15277104901262) (lf 13770107686936) (lf 9019867562799154) (lf 15277104901262)) (node (lf 24608853655) (lf 14588961663000) (lf 24608853655) (lf 24608853655)) (node (lf 108227) (lf 13218598649910) (lf 108227) (lf 108227)) (node (lf 6777925770117435448) (lf 8385169639098382) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 7663276581) (lf 17481641819208) (lf 9023580025183294) (lf 7663276581)) (node (lf 8740173365) (lf 8950045889560606) (lf 8740173365) (lf 8740173365)) (node (lf 6237280849675981850) (lf 15348101308424) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 201987) (lf 9020275853130772) (lf 201987) (lf 201987)))) (node (node (node (lf 4758337233296296964) (lf 217409) (lf 8174478943081510) (lf 4758337233296296964)) (node (lf 14910508559) (lf 31483920) (lf 14910508559) (lf 14910508559)) (node (lf 35395) (lf 13768878748716) (lf 35395) (lf 35395)) (node (lf 60657319) (lf 17616110396978) (lf 60657319) (lf 60657319))) (node (node (lf 8139287) (lf 214393) (lf 8319477576945706) (lf 8139287)) (node (lf 25012299410) (lf 15413589071896) (lf 25012299410) (lf 25012299410)) (node (lf 107211) (lf 8951422426589230) (lf 107211) (lf 107211)) (node (lf 28627537) (lf 8174474916549640) (lf 28627537) (lf 28627537))) (node (node (lf 19804110994448) (lf 26213937182) (lf 13081412925496) (lf 19804110994448)) (node (lf 16257413687) (lf 11978407434270) (lf 16257413687) (lf 16257413687)) (node (lf 61017) (lf 7261199774810170) (lf 61017) (lf 61017)) (node (lf 67499765) (lf 13075775780878) (lf 67499765) (lf 67499765))) (node (node (lf 23800925833) (lf 11977602117648) (lf 23800925833) (lf 23800925833)) (node (lf 8740691487) (lf 12804386478120) (lf 8740691487) (lf 8740691487)) (node (lf 115423) (lf 15349981936654) (lf 115423) (lf 115423)) (node (lf 211217) (lf 6696735035905060) (lf 211217) (lf 211217)))) (node (node (node (lf 10611335695) (lf 210255) (lf 16377544472614) (lf 10611335695)) (node (lf 32123999911) (lf 13769684058128) (lf 32123999911) (lf 32123999911)) (node (lf 27038279) (lf 17481623703596) (lf 27038279) (lf 27038279)) (node (lf 31333126312) (lf 34418262076) (lf 31333126312) (lf 31333126312))) (node (node (lf 14955029) (lf 26212315152) (lf 8175442357940272) (lf 14955029)) (node (lf 8202250773) (lf 13764315342872) (lf 8202250773) (lf 8202250773)) (node (lf 32132931275) (lf 24995984436) (lf 32132931275) (lf 32132931275)) (node (lf 64875251) (lf 9019861925654536) (lf 64875251) (lf 64875251))) (node (node (lf 59855013) (lf 13426113413166) (lf 13494536666172) (lf 59855013)) (node (lf 25952612009) (lf 7259959066123294) (lf 25952612009) (lf 25952612009)) (node (lf 114327) (lf 15418158792762) (lf 114327) (lf 114327)) (node (lf 6886012573489609790) (lf 11289874155540) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 8175442375036068) (lf 12803044293648) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 25954186935) (lf 14178781259816) (lf 25954186935) (lf 25954186935)) (node (lf 54887) (lf 15349987703844) (lf 54887) (lf 54887)) (node (lf 202021) (lf 8597103459721252) (lf 202021) (lf 202021))))) (node (node (node (node (lf 5509637) (lf 220463) (lf 13491047004196) (lf 5509637)) (node (lf 8200149547) (lf 23365965840) (lf 8200149547) (lf 8200149547)) (node (lf 6768549873409182) (lf 8952246255009832) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 28625445) (lf 29975148586) (lf 28625445) (lf 28625445))) (node (node (lf 10884489743) (lf 215393) (lf 12254899627050) (lf 10884489743)) (node (lf 17064495) (lf 5921852599843864) (lf 17064495) (lf 17064495)) (node (lf 14114132489) (lf 6767929756511278) (lf 14114132489) (lf 14114132489)) (node (lf 29152847) (lf 9776435043336) (lf 29152847) (lf 29152847))) (node (node (lf 95899) (lf 30089971216) (lf 8319478382252080) (lf 95899)) (node (lf 5588619561984091174) (lf 7050088977301528) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 13040390673) (lf 30096277556) (lf 13040390673) (lf 13040390673)) (node (lf 33353271) (lf 8390116636153864) (lf 33353271) (lf 33353271))) (node (node (lf 15829952974470) (lf 26221277242) (lf 17623358165052) (lf 15829952974470)) (node (lf 25684698795) (lf 6768202486936606) (lf 25684698795) (lf 25684698795)) (node (lf 59093657) (lf 8952250549977160) (lf 59093657) (lf 59093657)) (node (lf 17347428929) (lf 12664263700500) (lf 17347428929) (lf 17347428929)))) (node (node (node (lf 43851399) (lf 210235) (lf 9021514951204900) (lf 43851399)) (node (lf 6589009423) (lf 14179586563088) (lf 6589009423) (lf 6589009423)) (node (lf 33849917) (lf 28476205100) (lf 33849917) (lf 33849917)) (node (lf 27577895) (lf 14525357128752) (lf 27577895) (lf 27577895))) (node (node (lf 11422411283) (lf 211313) (lf 16790399776810) (lf 11422411283)) (node (lf 50422440) (lf 7048439709847576) (lf 50422440) (lf 50422440)) (node (lf 31329718921) (lf 7894516866514990) (lf 31329718921) (lf 31329718921)) (node (lf 8953285932850350) (lf 8385168833792008) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 7824008685366414) (lf 17480959458328) (lf 15966836652082) (lf 7824008685366414)) (node (lf 8668436978558118) (lf 17475181277208) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 15725791765) (lf 13768354467894) (lf 15725791765) (lf 15725791765)) (node (lf 6777925769845846072) (lf 6485625849009166) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 14107824677) (lf 27680349251) (lf 8601230923323460) (lf 14107824677)) (node (lf 11122667829094444) (lf 13765133242398) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 108235) (lf 15352396292104) (lf 108235) (lf 108235)) (node (lf 209815) (lf 5992772710976548) (lf 209815) (lf 209815)))) (node (node (node (lf 27017941639) (lf 200005) (lf 12116923801638) (lf 27017941639)) (node (lf 23802500775) (lf 13768341875728) (lf 23802500775) (lf 23802500775)) (node (lf 102083) (lf 24995984428) (lf 102083) (lf 102083)) (node (lf 31773285) (lf 29980392508) (lf 31773285) (lf 31773285))) (node (node (lf 41759383) (lf 221561) (lf 8390121199556650) (lf 41759383)) (node (lf 16655125669522) (lf 6415533324393496) (lf 16655125669522) (lf 16655125669522)) (node (lf 107205) (lf 12806265531444) (lf 107205) (lf 107205)) (node (lf 28615217) (lf 12112897269768) (lf 28615217) (lf 28615217))) (node (node (lf 26147) (lf 15419379335208) (lf 16242520913976) (lf 26147)) (node (lf 8739121689) (lf 13215362734110) (lf 8739121689) (lf 8739121689)) (node (lf 60951) (lf 7261749530628154) (lf 60951) (lf 60951)) (node (lf 34425399532) (lf 16236883769358) (lf 34425399532) (lf 34425399532))) (node (node (lf 31317118601) (lf 13214557417488) (lf 31317118601) (lf 31317118601)) (node (lf 8471211551) (lf 15415736555560) (lf 8471211551) (lf 8471211551)) (node (lf 115297) (lf 14522665423892) (lf 115297) (lf 115297)) (node (lf 206101) (lf 8315216164049956) (lf 206101) (lf 206101)))) (node (node (node (lf 4866635141830415366) (lf 218447) (lf 8317827772620838) (lf 4866635141830415366)) (node (lf 25681546895) (lf 25801293840) (lf 25681546895) (lf 25681546895)) (node (lf 54366919) (lf 17482429013036) (lf 54366919) (lf 54366919)) (node (lf 28628523) (lf 17622166470718) (lf 28628523) (lf 28628523))) (node (node (lf 24870465173) (lf 51140624) (lf 13492657616944) (lf 24870465173)) (node (lf 15718443541) (lf 20432578584) (lf 15718443541) (lf 15718443541)) (node (lf 27836386959) (lf 14594320924724) (lf 27836386959) (lf 27836386959)) (node (lf 65922739) (lf 15961199507464) (lf 65922739) (lf 65922739))) (node (node (lf 5298136284355380230) (lf 26220194868) (lf 16380765699132) (lf 5298136284355380230)) (node (lf 25818393768) (lf 12528165349406) (lf 25818393768) (lf 25818393768)) (node (lf 8670640303869078) (lf 7472856570040384) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 34560929519) (lf 8385170444404756) (lf 34560929519) (lf 34560929519))) (node (node (lf 8175442375035016) (lf 14589757504528) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 25954184879) (lf 7260510164118568) (lf 25954184879) (lf 25954184879)) (node (lf 120549) (lf 15972892200996) (lf 120549) (lf 120549)) (node (lf 197927) (lf 6697284791723044) (lf 197927) (lf 197927)))))) (node (node (node (node (node (lf 5637) (lf 208167) (lf 8597240898675748) (lf 5637)) (node (lf 5370334616419582986) (lf 11979749609488) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 34276212383) (lf 7261197358891048) (lf 34276212383) (lf 34276212383)) (node (lf 118467) (lf 14522670142502) (lf 118467) (lf 118467))) (node (node (lf 27829018247) (lf 210263) (lf 6274935689863210) (lf 27829018247)) (node (lf 8386960926004390) (lf 26875039760) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 60657287) (lf 34124394540) (lf 60657287) (lf 60657287)) (node (lf 62772939) (lf 15972903735376) (lf 62772939) (lf 62772939))) (node (node (lf 29173822089) (lf 24445217808) (lf 16791205083184) (lf 29173822089)) (node (lf 5552520258781471764) (lf 7471614250740760) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 8389164252632206) (lf 14595394670644) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 16271059509) (lf 7331424369671176) (lf 16271059509) (lf 16271059509))) (node (node (lf 24607806119) (lf 30115938356) (lf 16381571008572) (lf 24607806119)) (node (lf 95803) (lf 14589757515806) (lf 95803) (lf 95803)) (node (lf 23374361) (lf 14182013508672) (lf 23374361) (lf 23374361)) (node (lf 9024756340350174) (lf 6274520420209684) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 18106885) (lf 199987) (lf 16789594470436) (lf 18106885)) (node (lf 8200149541) (lf 26862442512) (lf 8200149541) (lf 8200149541)) (node (lf 98881) (lf 13217510218796) (lf 98881) (lf 98881)) (node (lf 64344805) (lf 15971283161130) (lf 64344805) (lf 64344805))) (node (node (lf 9575653213215752) (lf 197987) (lf 7331016616210474) (lf 9575653213215752)) (node (lf 17064493) (lf 6555171302161432) (lf 17064493) (lf 17064493)) (node (lf 31325523653) (lf 12530330135598) (lf 31325523653) (lf 31325523653)) (node (lf 17074804303) (lf 7328538151626760) (lf 17074804303) (lf 17074804303))) (node (node (lf 78996) (lf 34142485520) (lf 9023440707180592) (lf 78996)) (node (lf 24878343831) (lf 7472851201331224) (lf 24878343831) (lf 24878343831)) (node (lf 30253883081) (lf 7471893155181622) (lf 30253883081) (lf 30253883081)) (node (lf 64868023) (lf 6203738553337870) (lf 64868023) (lf 64868023))) (node (node (lf 14103629349) (lf 14594751899712) (lf 17624163474492) (lf 14103629349)) (node (lf 25145726619) (lf 12803060560926) (lf 25145726619) (lf 25145726619)) (node (lf 63069) (lf 17482429034574) (lf 63069) (lf 63069)) (node (lf 67501793) (lf 13488899520532) (lf 67501793) (lf 67501793)))) (node (node (node (lf 70153) (lf 197951) (lf 8601226628356132) (lf 70153)) (node (lf 6319525391) (lf 24441808912) (lf 6319525391) (lf 6319525391)) (node (lf 34544647857) (lf 13768341875756) (lf 34544647857) (lf 34544647857)) (node (lf 64869095) (lf 16246162642992) (lf 64869095) (lf 64869095))) (node (node (lf 9716666118187524) (lf 212339) (lf 8316591358901290) (lf 9716666118187524)) (node (lf 5514450355327091730) (lf 20414748696) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 8177645701663880) (lf 7895066622332974) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33873513) (lf 8174200038640648) (lf 33873513) (lf 33873513))) (node (node (lf 25443857) (lf 13425303909406) (lf 8175854943239218) (lf 25443857)) (node (lf 94777) (lf 6766965536346142) (lf 94777) (lf 94777)) (node (lf 32939281045) (lf 7895892329801782) (lf 32939281045) (lf 32939281045)) (node (lf 128747) (lf 8385994272825358) (lf 128747) (lf 128747))) (node (node (lf 14107824649) (lf 17483252431956) (lf 8390126299830352) (lf 14107824649)) (node (lf 8740697655) (lf 8951420279105566) (lf 8740697655) (lf 8740697655)) (node (lf 128667) (lf 14522663851022) (lf 128667) (lf 128667)) (node (lf 200969) (lf 8174203796737060) (lf 200969) (lf 200969)))) (node (node (node (lf 26887656070) (lf 206151) (lf 8175441015762982) (lf 26887656070)) (node (lf 23802498703) (lf 13219120837648) (lf 23802498703) (lf 23802498703)) (node (lf 11406618186253316) (lf 15418957791276) (lf 11406618186253316) (lf 11406618186253316)) (node (lf 6489412817325690920) (lf 31730751548) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 41758343) (lf 211867) (lf 6486180168229936) (lf 41758343)) (node (lf 8201201189) (lf 7471064494922776) (lf 8201201189) (lf 8201201189)) (node (lf 14919441935) (lf 24459111476) (lf 14919441935) (lf 14919441935)) (node (lf 12956659814027344) (lf 12250336224264) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 5263726381306497570) (lf 26894700588) (lf 8316593237949496) (lf 5263726381306497570)) (node (lf 16257413657) (lf 21237880862) (lf 16257413657) (lf 16257413657)) (node (lf 126681) (lf 7473268081597498) (lf 126681) (lf 126681)) (node (lf 130687) (lf 8177087061991438) (lf 130687) (lf 130687))) (node (node (lf 31321313957) (lf 20432564240) (lf 31321313957) (lf 31321313957)) (node (lf 8470158879) (lf 7471066642406440) (lf 8470158879) (lf 8470158879)) (node (lf 30257295568) (lf 15347303339044) (lf 30257295568) (lf 30257295568)) (node (lf 210207) (lf 6486041118662692) (lf 210207) (lf 210207))))) (node (node (node (node (lf 34315) (lf 199979) (lf 7331015810904100) (lf 34315)) (node (lf 31590276779) (lf 13216704909328) (lf 31590276779) (lf 31590276779)) (node (lf 25684696735) (lf 7895065817026600) (lf 25684696735) (lf 25684696735)) (node (lf 16661580728514) (lf 15352404156454) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 27694538374) (lf 218455) (lf 6908254392180778) (lf 27694538374)) (node (lf 90673) (lf 17482429013008) (lf 90673) (lf 90673)) (node (lf 9816541705) (lf 13767268132910) (lf 9816541705) (lf 9816541705)) (node (lf 8812479994762410) (lf 17620560576592) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 7612489329617032) (lf 25787400208) (lf 7331842055243824) (lf 7612489329617032)) (node (lf 8470687283) (lf 6768201681630232) (lf 8470687283) (lf 8470687283)) (node (lf 13040393801) (lf 14596199980084) (lf 13040393801) (lf 13040393801)) (node (lf 64349909) (lf 8177086256685064) (lf 64349909) (lf 64349909))) (node (node (lf 31052354215) (lf 14182432414774) (lf 16245742149692) (lf 31052354215)) (node (lf 8471209515) (lf 6556821374921758) (lf 8471209515) (lf 8471209515)) (node (lf 31765065) (lf 8952249476235328) (lf 31765065) (lf 31765065)) (node (lf 8989227831901374) (lf 8315626333429780) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 10231303) (lf 210231) (lf 8386959298296868) (lf 10231303)) (node (lf 10562741395806762) (lf 31479824) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 8740696625) (lf 15416541862956) (lf 8740696625) (lf 8740696625)) (node (lf 62245541) (lf 16795916888106) (lf 62245541) (lf 62245541))) (node (node (lf 39660179) (lf 209251) (lf 9019866489057322) (lf 39660179)) (node (lf 12866065) (lf 7892177451498520) (lf 12866065) (lf 12866065)) (node (lf 31325523593) (lf 7260785847333934) (lf 31325523593) (lf 31325523593)) (node (lf 32138698415) (lf 6485212726839304) (lf 32138698415) (lf 32138698415))) (node (node (lf 5155429569463331854) (lf 26212329496) (lf 7331017689952306) (lf 5155429569463331854)) (node (lf 33200369319) (lf 14176644799512) (lf 33200369319) (lf 33200369319)) (node (lf 42563) (lf 7050093003833398) (lf 42563) (lf 42563)) (node (lf 16271069753) (lf 7329638468569102) (lf 16271069753) (lf 16271069753))) (node (node (lf 7661178377) (lf 14595423774792) (lf 8600955240108094) (lf 7661178377)) (node (lf 17205419664538) (lf 7472302250819614) (lf 17205419664538) (lf 17205419664538)) (node (lf 63051) (lf 15346490689544) (lf 63051) (lf 63051)) (node (lf 34560655552) (lf 16787446986772) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 9808654857) (lf 209815) (lf 6485629070234662) (lf 9808654857)) (node (lf 14910510607) (lf 27669325840) (lf 14910510607) (lf 14910510607)) (node (lf 34410429624) (lf 24459111468) (lf 34410429624) (lf 34410429624)) (node (lf 62770887) (lf 17622162800688) (lf 62770887) (lf 62770887))) (node (node (lf 55915157) (lf 203659) (lf 8177090820087850) (lf 55915157)) (node (lf 25146779283) (lf 13764315338776) (lf 25146779283) (lf 25146779283)) (node (lf 106187) (lf 8951010109725742) (lf 106187) (lf 106187)) (node (lf 33873457) (lf 11700580406280) (lf 33873457) (lf 33873457))) (node (node (lf 25461273) (lf 14182426123294) (lf 8600953629495346) (lf 25461273)) (node (lf 16255315509) (lf 7892865451577374) (lf 16255315509) (lf 16255315509)) (node (lf 16796195850388) (lf 8952248134058038) (lf 16796195850388) (lf 16796195850388)) (node (lf 66975419) (lf 8175437794537486) (lf 66975419) (lf 66975419))) (node (node (lf 22726658697) (lf 10878086295568) (lf 9023585662327912) (lf 22726658697)) (node (lf 8740695599) (lf 11979749611560) (lf 8740695599) (lf 8740695599)) (node (lf 48719) (lf 28357195790) (lf 48719) (lf 48719)) (node (lf 200975) (lf 6274522567693348) (lf 200975) (lf 200975)))) (node (node (node (lf 19668491) (lf 214345) (lf 14315952306214) (lf 19668491)) (node (lf 32124526223) (lf 15418152481808) (lf 32124526223) (lf 32124526223)) (node (lf 15696547384002) (lf 14595394670636) (lf 15696547384002) (lf 15696547384002)) (node (lf 31333140648) (lf 34393335356) (lf 31333140648) (lf 31333140648))) (node (node (lf 6565385) (lf 219519) (lf 9019454977500208) (lf 6565385)) (node (lf 15717393957) (lf 12527360043032) (lf 15717393957) (lf 15717393957)) (node (lf 6020685853485730830) (lf 14181197182004) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 124531) (lf 7331012052807688) (lf 124531) (lf 124531))) (node (node (lf 86181) (lf 34142485548) (lf 8319479455993912) (lf 86181)) (node (lf 5624718383880622104) (lf 6556271619103774) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 108183) (lf 7895892866672698) (lf 108183) (lf 108183)) (node (lf 6886012574028586078) (lf 6203739358644244) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 31319216777) (lf 11978407427088) (lf 31319216777) (lf 31319216777)) (node (lf 5730834862954798110) (lf 12804386482216) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 52837) (lf 15349182394404) (lf 52837) (lf 52837)) (node (lf 205089) (lf 8174890991509540) (lf 205089) (lf 205089))))) (node (node (node (node (lf 99975) (lf 215341) (lf 8597653215539236) (lf 99975)) (node (lf 61437099) (lf 15415736553488) (lf 61437099) (lf 61437099)) (node (lf 34275684015) (lf 8951009304419368) (lf 34275684015) (lf 34275684015)) (node (lf 27576901) (lf 14523744937002) (lf 27576901) (lf 27576901))) (node (node (lf 10876100105) (lf 207763) (lf 8385998030921770) (lf 10876100105)) (node (lf 6589010449) (lf 30096277520) (lf 6589010449) (lf 6589010449)) (node (lf 14116229701) (lf 23385368622) (lf 14116229701) (lf 14116229701)) (node (lf 121573) (lf 17624188387438) (lf 121573) (lf 121573))) (node (node (lf 15482395) (lf 27669333520) (lf 8317829114798128) (lf 15482395)) (node (lf 7395364375) (lf 7894101596861464) (lf 7395364375) (lf 7395364375)) (node (lf 13040393745) (lf 15421642156084) (lf 13040393745) (lf 13040393745)) (node (lf 33354359) (lf 9021511193108488) (lf 33354359) (lf 33354359))) (node (node (lf 15829952975015) (lf 14182433463354) (lf 16248963387452) (lf 15829952975015)) (node (lf 5660817894048293914) (lf 7893827524258846) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 56994505) (lf 7895894745720904) (lf 56994505) (lf 56994505)) (node (lf 17347441217) (lf 7330601346556948) (lf 17347441217) (lf 17347441217)))) (node (node (node (lf 43848327) (lf 220471) (lf 8177090014781476) (lf 43848327)) (node (lf 6589011471) (lf 12805191785488) (lf 6589011471) (lf 6589011471)) (node (lf 17070649) (lf 24979728428) (lf 17070649) (lf 17070649)) (node (lf 8601235784829092) (lf 15349185540144) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 47003283) (lf 203117) (lf 15965762910250) (lf 47003283)) (node (lf 46488744) (lf 6133646028722200) (lf 46488744) (lf 46488744)) (node (lf 31329723081) (lf 8949635720180782) (lf 31329723081) (lf 31329723081)) (node (lf 16455422287022) (lf 7329637663262728) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 15281266963606) (lf 14182424550424) (lf 13080607619122) (lf 15281266963606)) (node (lf 33199842983) (lf 8951419473799192) (lf 33199842983) (lf 33199842983)) (node (lf 124627) (lf 8950049110786102) (lf 124627) (lf 124627)) (node (lf 6777925770117427256) (lf 11426507803662) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 6587435529) (lf 14596229081166) (lf 9023992342046782) (lf 6587435529)) (node (lf 8740173357) (lf 7261745772531742) (lf 8740173357) (lf 8740173357)) (node (lf 114379) (lf 15349175054344) (lf 114379) (lf 114379)) (node (lf 203659) (lf 8177087867297812) (lf 203659) (lf 203659)))) (node (node (node (lf 4758337233298133510) (lf 220481) (lf 8596691411293222) (lf 4758337233298133510)) (node (lf 14914706959) (lf 34124359696) (lf 14914706959) (lf 14914706959)) (node (lf 36419) (lf 14181197181996) (lf 36419) (lf 36419)) (node (lf 8671741968485542) (lf 15352408875064) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 14430743) (lf 215971) (lf 8389846321647658) (lf 14430743)) (node (lf 32529542323) (lf 20432574488) (lf 32529542323) (lf 32529542323)) (node (lf 62232261) (lf 15416548180014) (lf 62232261) (lf 62232261)) (node (lf 28627505) (lf 8315212405953544) (lf 28627505) (lf 28627505))) (node (node (lf 18979) (lf 17480961031198) (lf 13493731358776) (lf 18979)) (node (lf 7664849433) (lf 21220055070) (lf 7664849433) (lf 7664849433)) (node (lf 45591) (lf 7894518477127738) (lf 45591) (lf 45591)) (node (lf 67499757) (lf 13488094214158) (lf 67499757) (lf 67499757))) (node (node (lf 31319216807) (lf 20414738448) (lf 31319216807) (lf 31319216807)) (node (lf 17062723119) (lf 13216704911400) (lf 17062723119) (lf 17062723119)) (node (lf 114383) (lf 15352397864974) (lf 114383) (lf 114383)) (node (lf 220433) (lf 6907841270010916) (lf 220433) (lf 220433)))) (node (node (node (lf 10615529999) (lf 213327) (lf 17614499772454) (lf 10615529999)) (node (lf 25681548943) (lf 14182002491408) (lf 25681548943) (lf 25681548943)) (node (lf 19172871) (lf 14596199980076) (lf 19172871) (lf 19172871)) (node (lf 31332602024) (lf 15972899016766) (lf 31332602024) (lf 31332602024))) (node (node (lf 7656974857) (lf 21223980048) (lf 8316179847344176) (lf 7656974857)) (node (lf 15719494197) (lf 14176633776152) (lf 15719494197) (lf 15719494197)) (node (lf 28105873039) (lf 17479744648244) (lf 28105873039) (lf 28105873039)) (node (lf 64349875) (lf 13074970474504) (lf 64349875) (lf 64349875))) (node (node (lf 116901) (lf 14594747181102) (lf 14319173532732) (lf 116901)) (node (lf 25952611993) (lf 7893277768440862) (lf 25952611993) (lf 25952611993)) (node (lf 126663) (lf 8952248670928954) (lf 126663) (lf 126663)) (node (lf 6885977045520137278) (lf 6696320571557908) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 8174891678910600) (lf 13215362726928) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 25954186927) (lf 15415736559656) (lf 25954186927) (lf 25954186927)) (node (lf 58987) (lf 14526159292452) (lf 58987) (lf 58987)) (node (lf 204069) (lf 9019315927932964) (lf 204069) (lf 204069))))) (node (node (node (node (lf 9703941) (lf 198961) (lf 14315683870756) (lf 9703941)) (node (lf 14642600491) (lf 13654032) (lf 14642600491) (lf 14642600491)) (node (lf 8950050334534830) (lf 17477328760872) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 30722629) (lf 14525355555882) (lf 30722629) (lf 30722629))) (node (node (lf 12853769) (lf 217441) (lf 9019454172193834) (lf 12853769)) (node (lf 12869137) (lf 10878089968664) (lf 12869137) (lf 12869137)) (node (lf 5912387943877872708) (lf 7049404735319086) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 29152815) (lf 7328125834763272) (lf 29152815) (lf 29152815))) (node (node (lf 41760403) (lf 30115938320) (lf 8389847126954032) (lf 41760403)) (node (lf 5588619561984091158) (lf 7894513913724952) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 21271057) (lf 17484844941364) (lf 21271057) (lf 21271057)) (node (lf 66973427) (lf 5780426573490190) (lf 66973427) (lf 66973427))) (node (node (lf 86569) (lf 17480968371258) (lf 16386939738172) (lf 86569)) (node (lf 25684698779) (lf 7049677465744414) (lf 25684698779) (lf 25684698779)) (node (lf 56988313) (lf 17481623728200) (lf 56988313) (lf 56988313)) (node (lf 33878625) (lf 7331013663420436) (lf 33878625) (lf 33878625)))) (node (node (node (lf 52240007) (lf 212283) (lf 8319476771639332) (lf 52240007)) (node (lf 14911036967) (lf 14591904996368) (lf 14911036967) (lf 14911036967)) (node (lf 17068593) (lf 30089963564) (lf 17068593) (lf 17068593)) (node (lf 29150759) (lf 15349990849584) (lf 29150759) (lf 29150759))) (node (node (lf 11422413333) (lf 215409) (lf 17615036643370) (lf 11422413333)) (node (lf 91699) (lf 7259545943953432) (lf 91699) (lf 91699)) (node (lf 8177645701663940) (lf 13217524908078) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 29153897) (lf 5992768952880136) (lf 29153897) (lf 29153897))) (node (node (lf 8139281) (lf 13422887981086) (lf 16241715607602) (lf 8139281)) (node (lf 8668436978558102) (lf 11566090047518) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 6128138514200037396) (lf 8950598866604086) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 128635) (lf 11701385712654) (lf 128635) (lf 128635))) (node (node (lf 14103628297) (lf 27700031566) (lf 8319482677219408) (lf 14103628297)) (node (lf 11122667829094444) (lf 8950595645378590) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 128723) (lf 15972884860936) (lf 128723) (lf 128723)) (node (lf 218023) (lf 6203878945082404) (lf 218023) (lf 218023)))) (node (node (node (lf 27022135943) (lf 202053) (lf 8174891259944998) (lf 27022135943)) (node (lf 25682075307) (lf 14592978742288) (lf 25682075307) (lf 25682075307)) (node (lf 104131) (lf 17479744648236) (lf 104131) (lf 104131)) (node (lf 31773257) (lf 28374507580) (lf 31773257) (lf 31773257))) (node (node (lf 40185479) (lf 199555) (lf 8601227433662506) (lf 40185479)) (node (lf 8202250803) (lf 6556270813797400) (lf 8202250803) (lf 8202250803)) (node (lf 121553) (lf 13218583964724) (lf 121553) (lf 121553)) (node (lf 33870417) (lf 6908249828777992) (lf 33870417) (lf 33870417))) (node (node (lf 84517) (lf 26216558632) (lf 16379960391736) (lf 84517)) (node (lf 16257413685) (lf 13765120645150) (lf 16257413685) (lf 16257413685)) (node (lf 6165082517612825622) (lf 7472855764734010) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 67237108) (lf 16374323247118) (lf 67237108) (lf 67237108))) (node (node (lf 24876765861) (lf 13764315328528) (lf 24876765861) (lf 24876765861)) (node (lf 17062196791) (lf 22580058152) (lf 17062196791) (lf 17062196791)) (node (lf 33866333) (lf 12251956012052) (lf 33866333) (lf 33866333)) (node (lf 211225) (lf 8385584908751908) (lf 211225) (lf 211225)))) (node (node (node (lf 4866635143709728266) (lf 221519) (lf 9021515219640358) (lf 4866635143709728266)) (node (lf 32128196263) (lf 17480549957648) (lf 32128196263) (lf 32128196263)) (node (lf 60658375) (lf 15421642156076) (lf 60658375) (lf 60658375)) (node (lf 29152811) (lf 15352412020804) (lf 29152811) (lf 29152811))) (node (node (lf 24870465161) (lf 23371471888) (lf 14317294483504) (lf 24870465161)) (node (lf 8201194005) (lf 17475181242392) (lf 8201194005) (lf 8201194005)) (node (lf 32132404879) (lf 15418957791284) (lf 32132404879) (lf 32132404879)) (node (lf 8813030826419378) (lf 16236078462984) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 5299825684777029154) (lf 26221245492) (lf 17617720998972) (lf 5299825684777029154)) (node (lf 25818393752) (lf 12803044304926) (lf 25818393752) (lf 25818393752)) (node (lf 111193) (lf 7895069038252096) (lf 111193) (lf 111193)) (node (lf 34560929471) (lf 8596276678510612) (lf 34560929471) (lf 34560929471))) (node (node (lf 87595) (lf 15414394371088) (lf 87595) (lf 87595)) (node (lf 25954184863) (lf 7893828866436136) (lf 25954184863) (lf 25954184863)) (node (lf 124645) (lf 16246159497252) (lf 124645) (lf 124645)) (node (lf 200999) (lf 6908391025828900) (lf 200999) (lf 200999)))))) (node (node (node (node (node (lf 9733) (lf 214313) (lf 9019453366887460) (lf 9733)) (node (lf 5372024291182269986) (lf 22562230288) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 25684700847) (lf 7894516061208616) (lf 25684700847) (lf 25684700847)) (node (lf 124651) (lf 15348109172774) (lf 124651) (lf 124651))) (node (node (lf 27829026447) (lf 213335) (lf 6486041923969066) (lf 27829026447)) (node (lf 8385998717799566) (lf 17481623703568) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 8106588688450694) (lf 12530312833070) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62772907) (lf 16385220598864) (lf 62772907) (lf 62772907))) (node (node (lf 12664958429320) (lf 26220194832) (lf 17615841949744) (lf 12664958429320)) (node (lf 5552519983500118036) (lf 7893826718952472) (lf 5552519983500118036) (lf 5552519983500118036)) (node (lf 8389164252630158) (lf 15420031537204) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 15729994293) (lf 8316586795498504) (lf 15729994293) (lf 15729994293))) (node (node (lf 23532490375) (lf 51179572) (lf 16793889441852) (lf 23532490375)) (node (lf 8471737907) (lf 15414394382366) (lf 8471737907) (lf 8471737907)) (node (lf 25473609) (lf 8951012525644864) (lf 25473609) (lf 25473609)) (node (lf 9024756340341950) (lf 6696732888421396) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 69127) (lf 202035) (lf 17614231336996) (lf 69127)) (node (lf 14642600485) (lf 27669321744) (lf 14642600485) (lf 14642600485)) (node (lf 8740698681) (lf 13767268129836) (lf 8740698681) (lf 8740698681)) (node (lf 61196997) (lf 16246161070122) (lf 61196997) (lf 61196997))) (node (node (lf 75283) (lf 200035) (lf 8175441552633898) (lf 75283)) (node (lf 12868113) (lf 6766277536267288) (lf 12868113) (lf 12868113)) (node (lf 27030030985) (lf 8949360842271790) (lf 27030030985) (lf 27030030985)) (node (lf 17074789935) (lf 5851894024521736) (lf 17074789935) (lf 17074789935))) (node (node (lf 81439) (lf 13421544225816) (lf 9023578146135088) (lf 81439)) (node (lf 33200369331) (lf 7895063669542936) (lf 33200369331) (lf 33200369331)) (node (lf 59089609) (lf 7894105623393334) (lf 59089609) (lf 59089609)) (node (lf 17487962426550) (lf 6485213532145678) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 7663276583) (lf 15419385626688) (lf 17624968783932) (lf 7663276583)) (node (lf 33737762475) (lf 8949633572697118) (lf 33737762475) (lf 33737762475)) (node (lf 47643) (lf 8952252160589908) (lf 47643) (lf 47643)) (node (lf 67501761) (lf 14313536387092) (lf 67501761) (lf 67501761)))) (node (node (node (lf 9804452357) (lf 201023) (lf 9023439096567844) (lf 9804452357)) (node (lf 14910510631) (lf 24979728400) (lf 14910510631) (lf 14910510631)) (node (lf 34544644785) (lf 14180660309036) (lf 34544644785) (lf 34544644785)) (node (lf 61198023) (lf 16247773255728) (lf 61198023) (lf 61198023))) (node (node (lf 40184467) (lf 200053) (lf 7331841249937450) (lf 40184467)) (node (lf 5516420955310679586) (lf 12527360038936) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 8177645701662856) (lf 13767280726062) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 29151825) (lf 8314937528044552) (lf 29151825) (lf 29151825))) (node (node (lf 25461279) (lf 13215363530782) (lf 9020279879662642) (lf 25461279)) (node (lf 8739122741) (lf 7048440515153950) (lf 8739122741) (lf 8739122741)) (node (lf 16796599297220) (lf 14592988194870) (lf 16796599297220) (lf 16796599297220)) (node (lf 128699) (lf 12251141530638) (lf 128699) (lf 128699))) (node (node (lf 5335924988247820296) (lf 30115950688) (lf 9023445002147920) (lf 5335924988247820296)) (node (lf 8740697647) (lf 15414400696350) (lf 8740697647) (lf 8740697647)) (node (lf 17209720673434) (lf 15347297571854) (lf 17209720673434) (lf 17209720673434)) (node (lf 206089) (lf 8314941286140964) (lf 206089) (lf 206089)))) (node (node (node (lf 13766483841670) (lf 209223) (lf 8316178505166886) (lf 13766483841670)) (node (lf 32124526247) (lf 13768878748688) (lf 32124526247) (lf 32124526247)) (node (lf 5840189336398889988) (lf 25801293868) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 31333388969) (lf 31733897276) (lf 31333388969) (lf 31333388969))) (node (node (lf 48053911) (lf 213375) (lf 12255704933424) (lf 48053911)) (node (lf 8201201173) (lf 7893276963134488) (lf 8201201173) (lf 8201201173)) (node (lf 6020685853485732934) (lf 17479207775284) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 12956659814015024) (lf 7330599735944200) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 5263725831013024772) (lf 27700010028) (lf 8317005554812984) (lf 5263725831013024772)) (node (lf 16255308313) (lf 17475986544670) (lf 16255308313) (lf 16255308313)) (node (lf 111255) (lf 7895480549809210) (lf 111255) (lf 111255)) (node (lf 17347436095) (lf 8317824551395342) (lf 17347436095) (lf 17347436095))) (node (node (lf 31317117577) (lf 17475181228048) (lf 31317117577) (lf 31317117577)) (node (lf 17062194735) (lf 7893279110618152) (lf 17062194735) (lf 17062194735)) (node (lf 34418834648) (lf 14523474927652) (lf 34418834648) (lf 34418834648)) (node (lf 215327) (lf 12116655366180) (lf 215327) (lf 215327))))) (node (node (node (node (lf 34323) (lf 203051) (lf 8175440747327524) (lf 34323)) (node (lf 48848043) (lf 13766462820368) (lf 48848043) (lf 48848043)) (node (lf 34275686063) (lf 13766475419688) (lf 34275686063) (lf 34275686063)) (node (lf 117349) (lf 15972892725286) (lf 117349) (lf 117349))) (node (node (lf 27694546063) (lf 221527) (lf 7330466860392490) (lf 27694546063)) (node (lf 8737021485) (lf 15421642156048) (lf 8737021485) (lf 8737021485)) (node (lf 14112034313) (lf 14179586566190) (lf 14112034313) (lf 14112034313)) (node (lf 121453) (lf 17622171189328) (lf 121453) (lf 121453))) (node (node (lf 14868143221896) (lf 26222821392) (lf 8176266991667248) (lf 14868143221896)) (node (lf 7664854567) (lf 7049676660438040) (lf 7664854567) (lf 7664854567)) (node (lf 21274185) (lf 15420836846644) (lf 21274185) (lf 21274185)) (node (lf 64342741) (lf 8317823746088968) (lf 64342741) (lf 64342741))) (node (node (lf 24607805063) (lf 15419383005238) (lf 16383181627452) (lf 24607805063)) (node (lf 16525325867) (lf 6767927609027614) (lf 16525325867) (lf 16525325867)) (node (lf 23368217) (lf 17480549986368) (lf 23368217) (lf 23368217)) (node (lf 131713) (lf 6486176410133524) (lf 131713) (lf 131713)))) (node (node (node (lf 18632199) (lf 213303) (lf 9020278000614436) (lf 18632199)) (node (lf 89647) (lf 34124355600) (lf 89647) (lf 89647)) (node (lf 17071673) (lf 23385365548) (lf 17071673) (lf 17071673)) (node (lf 64342725) (lf 17620550615082) (lf 64342725) (lf 64342725))) (node (node (lf 40708755) (lf 199017) (lf 13079533877290) (lf 40708755)) (node (lf 17064465) (lf 10878109891608) (lf 17064465) (lf 17064465)) (node (lf 28104297097) (lf 7471892081439790) (lf 28104297097) (lf 28104297097)) (node (lf 34288279215) (lf 11288263542792) (lf 34288279215) (lf 34288279215))) (node (node (lf 25677346447) (lf 13425302336536) (lf 8386548860481586) (lf 25677346447)) (node (lf 25683650215) (lf 8951007156935704) (lf 25683650215) (lf 25683650215)) (node (lf 58963) (lf 7261199237939254) (lf 58963) (lf 58963)) (node (lf 17345860153) (lf 8174063404992526) (lf 17345860153) (lf 17345860153))) (node (node (lf 14107824679) (lf 15420057501768) (lf 9023167708319806) (lf 14107824679)) (node (lf 17205419660442) (lf 7894514719031326) (lf 17205419660442) (lf 17205419660442)) (node (lf 38427) (lf 15346759126024) (lf 38427) (lf 38427)) (node (lf 197891) (lf 17612083853332) (lf 197891) (lf 197891)))) (node (node (node (lf 4757210232804084740) (lf 211265) (lf 11704606938150) (lf 4757210232804084740)) (node (lf 8468057615) (lf 28476205072) (lf 8468057615) (lf 8468057615)) (node (lf 34410429616) (lf 17479207775276) (lf 34410429616) (lf 34410429616)) (node (lf 62770855) (lf 28366633010) (lf 62770855) (lf 62770855))) (node (node (lf 28494080658) (lf 211321) (lf 8317828309491754) (lf 28494080658)) (node (lf 32664022707) (lf 14176633772056) (lf 32664022707) (lf 32664022707)) (node (lf 120523) (lf 7895891256059950) (lf 120523) (lf 120523)) (node (lf 29139505) (lf 6696731277808648) (lf 29139505) (lf 29139505))) (node (node (lf 25461265) (lf 14594742986782) (lf 8601365946358834) (lf 25461265)) (node (lf 8739122729) (lf 11566109970462) (lf 8739122729) (lf 8739122729)) (node (lf 48729) (lf 17479207809078) (lf 48729) (lf 48729)) (node (lf 65922747) (lf 8316175283941390) (lf 65922747) (lf 65922747))) (node (node (lf 31317118629) (lf 11565283684368) (lf 31317118629) (lf 31317118629)) (node (lf 8740695583) (lf 22562232360) (lf 8740695583) (lf 8740695583)) (node (lf 65119) (lf 29967808526) (lf 65119) (lf 65119)) (node (lf 203023) (lf 6485628801799204) (lf 203023) (lf 203023)))) (node (node (node (lf 73231) (lf 216393) (lf 15965226039334) (lf 73231)) (node (lf 25681548967) (lf 24995984400) (lf 25681548967) (lf 25681548967)) (node (lf 101959) (lf 15420031537196) (lf 101959) (lf 101959)) (node (lf 16042568028328) (lf 34415116348) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 14955031) (lf 221567) (lf 12668021796912) (lf 14955031)) (node (lf 15717393941) (lf 12802238998552) (lf 15717393941) (lf 15717393941)) (node (lf 6020685853350202382) (lf 14593515615284) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 30729779) (lf 8175436989231112) (lf 30729779) (lf 30729779))) (node (node (lf 59855013) (lf 26218096686) (lf 8390123078604856) (lf 59855013)) (node (lf 5624718865320136728) (lf 6767377853209630) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 114375) (lf 14593525065786) (lf 114375) (lf 114375)) (node (lf 6886012574028577854) (lf 6274108103346196) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 31321313929) (lf 21220047888) (lf 31321313929) (lf 31321313929)) (node (lf 5733016363415923758) (lf 13216704915496) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 54885) (lf 28362962980) (lf 54885) (lf 54885)) (node (lf 198949) (lf 8315628480913444) (lf 198949) (lf 198949))))) (node (node (node (node (lf 99987) (lf 210223) (lf 9019865683750948) (lf 99987)) (node (lf 31455796395) (lf 22580056080) (lf 31455796395) (lf 31455796395)) (node (lf 34275683999) (lf 14591109146664) (lf 34275683999) (lf 34275683999)) (node (lf 27576869) (lf 14524550246442) (lf 27576869) (lf 27576869))) (node (node (lf 12853775) (lf 211297) (lf 8597104265027626) (lf 12853775)) (node (lf 12869161) (lf 17484844941328) (lf 12869161) (lf 12869161)) (node (lf 11964549641) (lf 17478134032430) (lf 11964549641) (lf 11964549641)) (node (lf 122479) (lf 5780013451320328) (lf 122479) (lf 122479))) (node (node (lf 81563) (lf 27700010000) (lf 8388197859500080) (lf 81563)) (node (lf 8470154775) (lf 12802255254552) (lf 8470154775) (lf 8470154775)) (node (lf 21274129) (lf 28485658676) (lf 21274129) (lf 21274129)) (node (lf 31780407) (lf 8319473013542920) (lf 31780407) (lf 31780407))) (node (node (lf 15828877659782) (lf 14594750326842) (lf 16386402865212) (lf 15828877659782)) (node (lf 5660817894048289818) (lf 12528182651934) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 56994457) (lf 8951425916250184) (lf 56994457) (lf 56994457)) (node (lf 33881697) (lf 8597238751192084) (lf 33881697) (lf 33881697)))) (node (node (node (lf 52236935) (lf 201017) (lf 8317827504185380) (lf 52236935)) (node (lf 14911036971) (lf 13217510218768) (lf 14911036971) (lf 14911036971)) (node (lf 17331157561) (lf 25786607660) (lf 17331157561) (lf 17331157561)) (node (lf 118375) (lf 28366108720) (lf 118375) (lf 118375))) (node (node (lf 7400970914441363) (lf 209261) (lf 16240641865770) (lf 7400970914441363)) (node (lf 50422446) (lf 11565286838296) (lf 50422446) (lf 50422446)) (node (lf 29180138121) (lf 7050091930091566) (lf 29180138121) (lf 29180138121)) (node (lf 17486886575278) (lf 8174062599686152) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 15281266963598) (lf 15419375140888) (lf 13492926052402) (lf 15281266963598)) (node (lf 25683644055) (lf 15413595389976) (lf 25683644055) (lf 25683644055)) (node (lf 108179) (lf 7472855227863094) (lf 108179) (lf 108179)) (node (lf 6777679273082794040) (lf 8314938333350926) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 14105727525) (lf 15420862808142) (lf 8177094309748804) (lf 14105727525)) (node (lf 8202775085) (lf 7472852006637598) (lf 8202775085) (lf 8202775085)) (node (lf 128735) (lf 28355622920) (lf 128735) (lf 128735)) (node (lf 206083) (lf 9023162071175188) (lf 206083) (lf 206083)))) (node (node (node (lf 4758337233298133508) (lf 222127) (lf 9018903879504934) (lf 4758337233298133508)) (node (lf 5444222897855681550) (lf 12806265531408) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 38467) (lf 14593515615276) (lf 38467) (lf 38467)) (node (lf 119401) (lf 15972897443896) (lf 119401) (lf 119401))) (node (node (lf 14433815) (lf 217465) (lf 8600952555753514) (lf 14433815)) (node (lf 32528492178) (lf 17475181238296) (lf 32528492178) (lf 32528492178)) (node (lf 104133) (lf 8952247060316206) (lf 104133) (lf 104133)) (node (lf 33872465) (lf 8385581150655496) (lf 33872465) (lf 33872465))) (node (node (lf 20003) (lf 22566168616) (lf 14318368225336) (lf 20003)) (node (lf 16255315497) (lf 12528165345310) (lf 16255315497) (lf 16255315497)) (node (lf 60999) (lf 13219135520826) (lf 60999) (lf 60999)) (node (lf 65923821) (lf 14312731080718) (lf 65923821) (lf 65923821))) (node (node (lf 24874667657) (lf 12527360028688) (lf 24874667657) (lf 24874667657)) (node (lf 17062723103) (lf 13766462822440) (lf 17062723103) (lf 17062723103)) (node (lf 130783) (lf 16385203297294) (lf 130783) (lf 130783)) (node (lf 212243) (lf 7330053738222628) (lf 212243) (lf 212243)))) (node (node (node (lf 10615537167) (lf 215375) (lf 8316590822030374) (lf 10615537167)) (node (lf 32128196267) (lf 14594320924688) (lf 32128196267) (lf 32128196267)) (node (lf 20745735) (lf 15420836846636) (lf 20745735) (lf 20745735)) (node (lf 120427) (lf 16383605267518) (lf 120427) (lf 120427))) (node (node (lf 14955017) (lf 26213891088) (lf 8597654826151984) (lf 14955017)) (node (lf 7664323093) (lf 14588952209432) (lf 7664323093) (lf 7664323093)) (node (lf 28105870991) (lf 13769684058164) (lf 28105870991) (lf 28105870991)) (node (lf 65924851) (lf 13487288907784) (lf 65924851) (lf 65924851))) (node (node (lf 85543) (lf 15419380908078) (lf 15968447265852) (lf 85543)) (node (lf 24878338713) (lf 11978426833950) (lf 24878338713) (lf 24878338713)) (node (lf 102039) (lf 17479744679994) (lf 102039) (lf 102039)) (node (lf 34560931575) (lf 7329639273875476) (lf 34560931575) (lf 34560931575))) (node (node (lf 8175441434724488) (lf 13765120637968) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 25954186911) (lf 22580062248) (lf 25954186911) (lf 25954186911)) (node (lf 6381115388755739682) (lf 14527769911332) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 207141) (lf 6486178557617188) (lf 207141) (lf 207141))))) (node (node (node (node (lf 18092549) (lf 201009) (lf 15964957603876) (lf 18092549)) (node (lf 8199099941) (lf 24441804816) (lf 8199099941) (lf 8199099941)) (node (lf 8950050334534814) (lf 23367539756) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 30722597) (lf 15349989276714) (lf 30722597) (lf 30722597))) (node (node (lf 21242377) (lf 218465) (lf 12667216490538) (lf 21242377)) (node (lf 6588486161) (lf 6132958833949720) (lf 6588486161) (lf 6588486161)) (node (lf 5911824443228325896) (lf 7260510969424942) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 33349199) (lf 8172550771186696) (lf 33349199) (lf 33349199))) (node (node (lf 49102491) (lf 31491600) (lf 9023165829271600) (lf 49102491)) (node (lf 5588619561984085014) (lf 13214572118040) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 25469457) (lf 34124394548) (lf 25469457) (lf 25469457)) (node (lf 64874167) (lf 10189557213198) (lf 64874167) (lf 64874167))) (node (node (lf 6587436581) (lf 13770118172736) (lf 16799258171452) (lf 6587436581)) (node (lf 33738815155) (lf 7260783699850270) (lf 33738815155) (lf 33738815155)) (node (lf 15422343712920) (lf 14596209420366) (lf 15422343712920) (lf 15422343712920)) (node (lf 33878593) (lf 8597651068055572) (lf 33878593) (lf 33878593)))) (node (node (node (lf 43855495) (lf 198973) (lf 8389845516341284) (lf 43855495)) (node (lf 8468585999) (lf 15416541862928) (lf 8468585999) (lf 8468585999)) (node (lf 5769115597764849712) (lf 31483948) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 31247911) (lf 14527773057072) (lf 31247911) (lf 31247911))) (node (node (lf 9714463336047620) (lf 216433) (lf 6909216464862250) (lf 9714463336047620)) (node (lf 7933291059) (lf 7892864646271000) (lf 7933291059) (lf 7933291059)) (node (lf 7614145052117128) (lf 8950048037044270) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 33873517) (lf 6203875186985992) (lf 33873517) (lf 33873517))) (node (node (lf 17055257) (lf 13423693290526) (lf 16379155085362) (lf 17055257)) (node (lf 8668024526163094) (lf 6133646834028574) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 6128983214411523092) (lf 7473267544726582) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33355323) (lf 8174475721856014) (lf 33355323) (lf 33355323))) (node (node (lf 7663276553) (lf 17482447125582) (lf 8389851421921360) (lf 7663276553)) (node (lf 21723557161004) (lf 14177450105886) (lf 21723557161004) (lf 21723557161004)) (node (lf 108187) (lf 16236078474760) (lf 108187) (lf 108187)) (node (lf 220075) (lf 6485353923890212) (lf 220075) (lf 220075)))) (node (node (node (lf 27022144137) (lf 206149) (lf 12254362756134) (lf 27022144137)) (node (lf 23802500751) (lf 15417615608848) (lf 23802500751) (lf 23802500751)) (node (lf 100933) (lf 13769684058156) (lf 100933) (lf 100933)) (node (lf 31773225) (lf 29985120316) (lf 31773225) (lf 31773225))) (node (node (lf 48050839) (lf 201607) (lf 9023439901874218) (lf 48050839)) (node (lf 7664330277) (lf 6767377047903256) (lf 7664330277) (lf 7664330277)) (node (lf 121541) (lf 13768341875764) (lf 121541) (lf 121541)) (node (lf 33870385) (lf 7330462296989704) (lf 33870385) (lf 33870385))) (node (node (lf 7125357093) (lf 51144748) (lf 16792278825016) (lf 7125357093)) (node (lf 16255314473) (lf 14177439078430) (lf 16255314473) (lf 16255314473)) (node (lf 111315) (lf 7895068232945722) (lf 111315) (lf 111315)) (node (lf 67237100) (lf 16786641680398) (lf 67237100) (lf 67237100))) (node (node (lf 23800924809) (lf 14176633761808) (lf 23800924809) (lf 23800924809)) (node (lf 8471207455) (lf 17477328721960) (lf 8471207455) (lf 8471207455)) (node (lf 33866321) (lf 14522132745252) (lf 33866321) (lf 33866321)) (node (lf 214297) (lf 8596691142857764) (lf 214297) (lf 214297)))) (node (node (node (lf 4866635143709728262) (lf 211285) (lf 8319477040074790) (lf 4866635143709728262)) (node (lf 32123997839) (lf 14183076237328) (lf 32123997839) (lf 32123997839)) (node (lf 52792967) (lf 17483234322476) (lf 52792967) (lf 52792967)) (node (lf 62773995) (lf 16797534316612) (lf 62773995) (lf 62773995))) (node (node (lf 24870464137) (lf 26218093584) (lf 15966568216624) (lf 24870464137)) (node (lf 15719492133) (lf 6556820569615384) (lf 15719492133) (lf 15719492133)) (node (lf 32132402831) (lf 25801293876) (lf 32132402831) (lf 32132402831)) (node (lf 125557) (lf 16373517940744) (lf 125557) (lf 125557))) (node (node (lf 5299825134215644166) (lf 26222821428) (lf 14319978842172) (lf 5299825134215644166)) (node (lf 24878076056) (lf 13215362738206) (lf 24878076056) (lf 24878076056)) (node (lf 25473621) (lf 13769696645184) (lf 25473621) (lf 25473621)) (node (lf 34560925375) (lf 9018489146722324) (lf 34560925375) (lf 34560925375))) (node (node (lf 7931189803) (lf 21237873680) (lf 7931189803) (lf 7931189803)) (node (lf 34276212407) (lf 12529524829224) (lf 34276212407) (lf 34276212407)) (node (lf 117443) (lf 16247770109988) (lf 117443) (lf 117443)) (node (lf 202023) (lf 7330603494040612) (lf 202023) (lf 202023)))))) (node (node (node (node (node (lf 5639) (lf 216361) (lf 12666411184164) (lf 5639)) (node (lf 5372023466279846922) (lf 12529507520528) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 25684700831) (lf 13216719601704) (lf 25684700831) (lf 25684700831)) (node (lf 120515) (lf 15349182918694) (lf 120515) (lf 120515))) (node (node (lf 23395376774) (lf 214359) (lf 12117460672554) (lf 23395376774)) (node (lf 8386960926002318) (lf 14596199980048) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 102985) (lf 12805191788590) (lf 102985) (lf 102985)) (node (lf 65918635) (lf 16795926849616) (lf 65918635) (lf 65918635))) (node (node (lf 14863981684872) (lf 24982090768) (lf 8175854674803760) (lf 14863981684872)) (node (lf 5552520258781464596) (lf 12527377345560) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 8389164117101710) (lf 26875039796) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 13096848487663668) (lf 7331836686534664) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 31050257063) (lf 34142485556) (lf 17618526308412) (lf 31050257063)) (node (lf 8471737899) (lf 21237884958) (lf 8471737899) (lf 8471737899)) (node (lf 31769177) (lf 7895893671979072) (lf 31769177) (lf 31769177)) (node (lf 9024756338244798) (lf 6274932737073172) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 3936775) (lf 205107) (lf 8175853064191012) (lf 3936775)) (node (lf 14645748269) (lf 28476200976) (lf 14645748269) (lf 14645748269)) (node (lf 8740698673) (lf 14179586563116) (lf 8740698673) (lf 8740698673)) (node (lf 61196965) (lf 16383600024618) (lf 61196965) (lf 61196965))) (node (node (lf 13380115) (lf 202083) (lf 8316179042037802) (lf 13380115)) (node (lf 8737018385) (lf 7047752515075096) (lf 8737018385) (lf 8737018385)) (node (lf 31327621831) (lf 6768204634420270) (lf 31327621831) (lf 31327621831)) (node (lf 34288293551) (lf 5992631513925640) (lf 34288293551) (lf 34288293551))) (node (node (lf 16530967) (lf 26212325400) (lf 9023990462998576) (lf 16530967)) (node (lf 25684176551) (lf 13764327936024) (lf 25684176551) (lf 25684176551)) (node (lf 30119664840) (lf 12806281786422) (lf 30119664840) (lf 30119664840)) (node (lf 17345866345) (lf 11289068849166) (lf 17345866345) (lf 17345866345))) (node (node (lf 6587436553) (lf 26222850112) (lf 8317006360119358) (lf 6587436553)) (node (lf 13081846043802) (lf 7050089782607902) (lf 13081846043802) (lf 13081846043802)) (node (lf 42571) (lf 17483234340948) (lf 42571) (lf 42571)) (node (lf 34560918209) (lf 15962810120212) (lf 34560918209) (lf 34560918209)))) (node (node (node (lf 9804456457) (lf 203071) (lf 8601364067310628) (lf 9804456457)) (node (lf 8468059663) (lf 25786607632) (lf 8468059663) (lf 8468059663)) (node (lf 25953923248) (lf 14592978742316) (lf 25953923248) (lf 25953923248)) (node (lf 61197991) (lf 16383601597488) (lf 61197991) (lf 61197991))) (node (node (lf 28628560531) (lf 205173) (lf 8176266186360874) (lf 28628560531)) (node (lf 5516420680164066322) (lf 12802238994456) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 104011) (lf 8950597792862254) (lf 104011) (lf 104011)) (node (lf 29151793) (lf 6204150064894984) (lf 29151793) (lf 29151793))) (node (node (lf 17052177) (lf 13426109218846) (lf 8177091893829682) (lf 17052177)) (node (lf 7664855593) (lf 7259546749259806) (lf 7664855593) (lf 7664855593)) (node (lf 14872050501780) (lf 8951423500331062) (lf 14872050501780) (lf 14872050501780)) (node (lf 66975475) (lf 8386131711779854) (lf 66975475) (lf 66975475))) (node (node (lf 23800925861) (lf 17484863044704) (lf 8390129521055848) (lf 23800925861)) (node (lf 8740697631) (lf 8952244912832542) (lf 8740697631) (lf 8740697631)) (node (lf 25475669) (lf 14523469160462) (lf 25475669) (lf 25475669)) (node (lf 208137) (lf 8385310030842916) (lf 208137) (lf 208137)))) (node (node (node (lf 26887663753) (lf 211273) (lf 13078997006374) (lf 26887663753)) (node (lf 25682075279) (lf 14181197181968) (lf 25682075279) (lf 25682075279)) (node (lf 11406619796866052) (lf 17480549957676) (lf 11406619796866052) (lf 11406619796866052)) (node (lf 31332864681) (lf 31999188028) (lf 31332864681) (lf 31332864681))) (node (node (lf 48049799) (lf 215423) (lf 7330605104653360) (lf 48049799)) (node (lf 15719492147) (lf 11977621527576) (lf 15719492147) (lf 15719492147)) (node (lf 6020121941324106766) (lf 13219120837684) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 12956659812966448) (lf 8175024672367624) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 5263726380768838660) (lf 28505319468) (lf 8317830188539960) (lf 5263726380768838660)) (node (lf 5622748059043647512) (lf 11978409008158) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 108231) (lf 14181208202298) (lf 108231) (lf 108231)) (node (lf 17077952063) (lf 8389842563551246) (lf 17077952063) (lf 17077952063))) (node (node (lf 24876765833) (lf 11566088993808) (lf 24876765833) (lf 24876765833)) (node (lf 17062194719) (lf 11979769011240) (lf 17062194719) (lf 17062194719)) (node (lf 34418834640) (lf 15348108648484) (lf 34418834640) (lf 34418834640)) (node (lf 217375) (lf 6697147352768548) (lf 217375) (lf 217375))))) (node (node (node (node (lf 4650039322884967428) (lf 204075) (lf 8316178236731428) (lf 4650039322884967428)) (node (lf 31455796395) (lf 14178781253648) (lf 31455796395) (lf 31455796395)) (node (lf 34275686047) (lf 7895478133890088) (lf 34275686047) (lf 34275686047)) (node (lf 28627557) (lf 14523476500522) (lf 28627557) (lf 28627557))) (node (node (lf 4464137) (lf 212315) (lf 8174891796815914) (lf 4464137)) (node (lf 12869165) (lf 28485658640) (lf 12869165) (lf 12869165)) (node (lf 14114132549) (lf 14591904999470) (lf 14114132549) (lf 14114132549)) (node (lf 25028547102764) (lf 16799286225004) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 14868143220872) (lf 26862454288) (lf 8317004481071152) (lf 14868143220872)) (node (lf 8470687271) (lf 7260782894543896) (lf 8470687271) (lf 8470687271)) (node (lf 10892382737) (lf 27680349236) (lf 10892382737) (lf 10892382737)) (node (lf 32946899156) (lf 8388192490790920) (lf 32946899156) (lf 32946899156))) (node (node (lf 31052357287) (lf 13426116558906) (lf 16795500060732) (lf 31052357287)) (node (lf 5658706694147429402) (lf 7049402587835422) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 31765017) (lf 7895482428857416) (lf 31765017) (lf 31765017)) (node (lf 33881721) (lf 12251946837012) (lf 33881721) (lf 33881721)))) (node (node (node (lf 37556871) (lf 214327) (lf 7331840444631076) (lf 37556871)) (node (lf 6589011495) (lf 23367539728) (lf 6589011495) (lf 6589011495)) (node (lf 17071665) (lf 17478134029356) (lf 17071665) (lf 17071665)) (node (lf 64342693) (lf 17622161227818) (lf 64342693) (lf 64342693))) (node (node (lf 47000211) (lf 207209) (lf 13491852310570) (lf 47000211)) (node (lf 5478632320136138768) (lf 8947708622027800) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 31329718981) (lf 7894104549651502) (lf 31329718981) (lf 31329718981)) (node (lf 17486886587598) (lf 6696318960945160) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 25677344399) (lf 13426107645976) (lf 8597655094587442) (lf 25677344399)) (node (lf 33201942195) (lf 7895888303269912) (lf 33201942195) (lf 33201942195)) (node (lf 109267) (lf 7894517940256822) (lf 109267) (lf 109267)) (node (lf 6777925770117435480) (lf 8314800894396430) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 14103629321) (lf 26894725192) (lf 8390123883911230) (lf 14103629321)) (node (lf 17205014647962) (lf 13215377424414) (lf 17205014647962) (lf 17205014647962)) (node (lf 63003) (lf 14522662278152) (lf 63003) (lf 63003)) (node (lf 199939) (lf 8316588406111252) (lf 199939) (lf 199939)))) (node (node (node (lf 4758337232222555140) (lf 215361) (lf 6907841538446374) (lf 4758337232222555140)) (node (lf 14914706983) (lf 30089963536) (lf 14914706983) (lf 14914706983)) (node (lf 34410426544) (lf 13219120837676) (lf 34410426544) (lf 34410426544)) (node (lf 64868007) (lf 15971285258290) (lf 64868007) (lf 64868007))) (node (node (lf 77335) (lf 213369) (lf 9021515756511274) (lf 77335)) (node (lf 32664020627) (lf 14588952205336) (lf 32664020627) (lf 32664020627)) (node (lf 62235339) (lf 14591914453038) (lf 62235339) (lf 62235339)) (node (lf 33872489) (lf 7330049980126216) (lf 33872489) (lf 33872489))) (node (node (lf 19804110994456) (lf 15419376713758) (lf 9023990731434034) (lf 19804110994456)) (node (lf 8739122713) (lf 8948396622106654) (lf 8739122713) (lf 8739122713)) (node (lf 45639) (lf 7050093540704314) (lf 45639) (lf 45639)) (node (lf 65918651) (lf 8386544028643342) (lf 65918651) (lf 65918651))) (node (node (lf 24876765863) (lf 20412641296) (lf 24876765863) (lf 24876765863)) (node (lf 17062723127) (lf 12529507522600) (lf 17062723127) (lf 17062723127)) (node (lf 48671) (lf 14525348215822) (lf 48671) (lf 48671)) (node (lf 206095) (lf 11704338502692) (lf 206095) (lf 206095)))) (node (node (node (lf 6316368399) (lf 218441) (lf 16240104994854) (lf 6316368399)) (node (lf 23533014671) (lf 17479744648208) (lf 23533014671) (lf 23533014671)) (node (lf 20746823) (lf 26875039788) (lf 20746823) (lf 20746823)) (node (lf 16042568028328) (lf 34393341500) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 6564361) (lf 20418670608) (lf 6697698719199280) (lf 6564361)) (node (lf 8202250789) (lf 13214557431832) (lf 8202250789) (lf 8202250789)) (node (lf 28105873095) (lf 15418152481844) (lf 28105873095) (lf 28105873095)) (node (lf 6669628066400871474) (lf 8316174478635016) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 59855013) (lf 13217511014446) (lf 8601229312710712) (lf 59855013)) (node (lf 5624718865319612440) (lf 7048852832017438) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 126687) (lf 8951424037201978) (lf 126687) (lf 126687)) (node (lf 6886012574026480702) (lf 6485214337452052) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 6486041818646664) (lf 12528165338128) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 5733016363414871070) (lf 13766462826536) (lf 5733016363414871070) (lf 5733016363414871070)) (node (lf 58981) (lf 29973575716) (lf 58981) (lf 58981)) (node (lf 199973) (lf 8385997225615396) (lf 199973) (lf 199973))))) (node (node (node (node (lf 50930822) (lf 216367) (lf 13078728570916) (lf 50930822)) (node (lf 6588487205) (lf 17477328719888) (lf 6588487205) (lf 6588487205)) (node (lf 34275679903) (lf 15415742873640) (lf 34275679903) (lf 34275679903)) (node (lf 28625477) (lf 28364535850) (lf 28625477) (lf 28625477))) (node (node (lf 21242383) (lf 213345) (lf 9019316733239338) (lf 21242383)) (node (lf 8737021457) (lf 34124394512) (lf 8737021457) (lf 8737021457)) (node (lf 14112033289) (lf 6556823522405422) (lf 14112033289) (lf 14112033289)) (node (lf 33349227) (lf 5991119685426184) (lf 33349227) (lf 33349227))) (node (node (lf 79507) (lf 28505319440) (lf 9021516561817648) (lf 79507)) (node (lf 5586648824694721558) (lf 8949632767390744) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 25469513) (lf 17483234322484) (lf 25469513) (lf 25469513)) (node (lf 33353331) (lf 9023160460562440) (lf 33353331) (lf 33353331))) (node (node (lf 15829951401606) (lf 15419384053818) (lf 16798721298492) (lf 15829951401606)) (node (lf 5660817893911712794) (lf 8949358694788126) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 59093705) (lf 15420037840968) (lf 59093705) (lf 59093705)) (node (lf 33881665) (lf 9019451219403796) (lf 33881665) (lf 33881665)))) (node (node (node (lf 39657095) (lf 205113) (lf 8599302482993188) (lf 39657095)) (node (lf 8468586023) (lf 13767268129808) (lf 8468586023) (lf 8468586023)) (node (lf 17070641) (lf 26862446636) (lf 17070641) (lf 17070641)) (node (lf 29151847) (lf 29976721456) (lf 29151847) (lf 29151847))) (node (node (lf 76309) (lf 205711) (lf 16378081343530) (lf 76309)) (node (lf 25816292520) (lf 6766964731039768) (lf 25816292520) (lf 25816292520)) (node (lf 31327621769) (lf 7261198164197422) (lf 31327621769) (lf 31327621769)) (node (lf 17486885526702) (lf 8314800089090056) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 15281266961550) (lf 26212364312) (lf 14317562918962) (lf 15281266961550)) (node (lf 6697699689188502) (lf 8952244107526168) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 109141) (lf 7895067696074806) (lf 109141) (lf 109141)) (node (lf 6777925770114281528) (lf 8385307078052878) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 7661177353) (lf 27680349219) (lf 8317831799152708) (lf 7661177353)) (node (lf 8740170285) (lf 7895064474849310) (lf 8740170285) (lf 8740170285)) (node (lf 114331) (lf 14527762571272) (lf 114331) (lf 114331)) (node (lf 207763) (lf 8390118246766612) (lf 207763) (lf 207763)))) (node (node (node (lf 22722974343) (lf 198981) (lf 6486041387098150) (lf 22722974343)) (node (lf 5444222897855679502) (lf 13218583964688) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 101059) (lf 15418152481836) (lf 101059) (lf 101059)) (node (lf 31773287) (lf 16385214307384) (lf 31773287) (lf 31773287))) (node (node (lf 40185491) (lf 219513) (lf 9023165023965226) (lf 40185491)) (node (lf 32529540754) (lf 11977603701784) (lf 32529540754) (lf 32529540754)) (node (lf 121547) (lf 17478134067246) (lf 121547) (lf 121547)) (node (lf 33872433) (lf 8596687384761352) (lf 33872433) (lf 33872433))) (node (node (lf 22051) (lf 14182428744744) (lf 15967641958456) (lf 22051)) (node (lf 16255315481) (lf 12803044300830) (lf 16255315481) (lf 16255315481)) (node (lf 36375) (lf 8950049647657018) (lf 36375) (lf 36375)) (node (lf 67496685) (lf 15962004813838) (lf 67496685) (lf 67496685))) (node (node (lf 31321313959) (lf 12802238984208) (lf 31321313959) (lf 31321313959)) (node (lf 8471211567) (lf 14591099689000) (lf 8471211567) (lf 8471211567)) (node (lf 114335) (lf 17622153887758) (lf 114335) (lf 114335)) (node (lf 205077) (lf 8174478674646052) (lf 205077) (lf 205077)))) (node (node (node (lf 4865508142411944966) (lf 216399) (lf 8317003138893862) (lf 4865508142411944966)) (node (lf 32123999887) (lf 15418957791248) (lf 32123999887) (lf 32123999887)) (node (lf 5876288089845695494) (lf 27680349228) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 28628555) (lf 16385215880254) (lf 28628555) (lf 28628555))) (node (node (lf 5047131659050690568) (lf 26216517648) (lf 13080339183664) (lf 5047131659050690568)) (node (lf 15718443557) (lf 15413589075992) (lf 15718443557) (lf 15718443557)) (node (lf 32132931215) (lf 14182002491444) (lf 32132931215) (lf 32132931215)) (node (lf 64874163) (lf 14311925774344) (lf 64874163) (lf 64874163))) (node (node (lf 7394316839) (lf 17480965225518) (lf 16243326221372) (lf 7394316839)) (node (lf 25952604825) (lf 8948808938970142) (lf 25952604825) (lf 25952604825)) (node (lf 126615) (lf 7261750335934528) (lf 126615) (lf 126615)) (node (lf 34560931567) (lf 8314801699702804) (lf 34560931567) (lf 34560931567))) (node (node (lf 8175442375036040) (lf 14177439071248) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 34276212411) (lf 17477328726056) (lf 34276212411) (lf 34276212411)) (node (lf 118501) (lf 15352403632164) (lf 118501) (lf 118501)) (node (lf 208165) (lf 12254094320676) (lf 208165) (lf 208165))))) (node (node (node (node (lf 9710085) (lf 203057) (lf 16239836559396) (lf 9710085)) (node (lf 14641550885) (lf 24979724304) (lf 14641550885) (lf 14641550885)) (node (lf 8950050334530718) (lf 12530312829996) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 26511909) (lf 14526160865322) (lf 26511909) (lf 26511909))) (node (node (lf 10884489737) (lf 220075) (lf 6697697913892906) (lf 10884489737)) (node (lf 12868137) (lf 10878092065816) (lf 12868137) (lf 12868137)) (node (lf 5912387943877872648) (lf 7471617203530798) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 33349167) (lf 8313288260590600) (lf 33349167) (lf 33349167))) (node (node (lf 49100435) (lf 51179536) (lf 8390122004863024) (lf 49100435)) (node (lf 25684176563) (lf 8950045084254232) (lf 25684176563) (lf 25684176563)) (node (lf 54894281) (lf 6768205708162102) (lf 54894281) (lf 54894281)) (node (lf 66973415) (lf 8313701382760462) (lf 66973415) (lf 66973415))) (node (node (lf 7661178405) (lf 14182002492992) (lf 17623895038012) (lf 7661178405)) (node (lf 25684694683) (lf 7471889933956126) (lf 25684694683) (lf 25684694683)) (node (lf 48733) (lf 8951426721556558) (lf 48733) (lf 48733)) (node (lf 17345856065) (lf 9019863536267284) (lf 17345856065) (lf 17345856065)))) (node (node (node (lf 52252295) (lf 203069) (lf 9023164218658852) (lf 52252295)) (node (lf 14911036943) (lf 23385365520) (lf 14911036943) (lf 14911036943)) (node (lf 25954185905) (lf 34124359724) (lf 25954185905) (lf 25954185905)) (node (lf 27037223) (lf 15352406777904) (lf 27037223) (lf 27037223))) (node (node (lf 4974933052512019460) (lf 218023) (lf 7331428933073962) (lf 4974933052512019460)) (node (lf 7933290003) (lf 11565304664088) (lf 7933290003) (lf 7933290003)) (node (lf 8177095005538440) (lf 7261747920015406) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 29153873) (lf 11425702497288) (lf 29153873) (lf 29153873))) (node (node (lf 25443865) (lf 26213902366) (lf 16791473518642) (lf 25443865)) (node (lf 8668436978551958) (lf 11566092144670) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 6128982939130169364) (lf 14180671331382) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 130811) (lf 8315213211259918) (lf 130811) (lf 130811))) (node (node (lf 14107828777) (lf 15421668114516) (lf 8600957656027216) (lf 14107828777)) (node (lf 21723960600620) (lf 8951007962242078) (lf 21723960600620) (lf 21723960600620)) (node (lf 128715) (lf 16246152157192) (lf 128715) (lf 128715)) (node (lf 222127) (lf 11429460593700) (lf 222127) (lf 222127)))) (node (node (node (lf 22588494470) (lf 209221) (lf 9019453635322918) (lf 22588494470)) (node (lf 32124526251) (lf 24459111440) (lf 32124526251) (lf 32124526251)) (node (lf 13578310213) (lf 14182002491436) (lf 13578310213) (lf 13578310213)) (node (lf 27562537) (lf 31193878588) (lf 27562537) (lf 27562537))) (node (node (lf 41758355) (lf 213919) (lf 9023577340828714) (lf 41758355)) (node (lf 7664330261) (lf 7048852026711064) (lf 7664330261) (lf 7664330261)) (node (lf 31730013380) (lf 14180660309044) (lf 31730013380) (lf 31730013380)) (node (lf 27566641) (lf 8174887233413128) (lf 27566641) (lf 27566641))) (node (node (lf 13569905189) (lf 26221245484) (lf 17616915691576) (lf 13569905189)) (node (lf 16255314457) (lf 14589757511710) (lf 16255314457) (lf 16255314457)) (node (lf 114393) (lf 13768891338810) (lf 114393) (lf 114393)) (node (lf 65661164) (lf 17611278546958) (lf 65661164) (lf 65661164))) (node (node (lf 31319216805) (lf 14588952195088) (lf 31319216805) (lf 31319216805)) (node (lf 17062196783) (lf 11979751185448) (lf 17062196783) (lf 17062196783)) (node (lf 6345578553394901072) (lf 15346766466084) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 218393) (lf 9018903611069476) (lf 218393) (lf 218393)))) (node (node (node (lf 23529856647) (lf 212309) (lf 9023164487094310) (lf 23529856647)) (node (lf 32128196239) (lf 14595394670608) (lf 32128196239) (lf 32128196239)) (node (lf 60661447) (lf 30096277548) (lf 60661447) (lf 60661447)) (node (lf 62248619) (lf 17618526316100) (lf 62248619) (lf 62248619))) (node (node (lf 29165431433) (lf 17590288) (lf 16241447172144) (lf 29165431433)) (node (lf 15719492117) (lf 6767926803721240) (lf 15719492117) (lf 15719492117)) (node (lf 8389164252632262) (lf 17480549957684) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 16271074901) (lf 16785836374024) (lf 16271074901) (lf 16271074901))) (node (node (lf 5299825683971458054) (lf 27700010036) (lf 15969252575292) (lf 5299825683971458054)) (node (lf 13219017609368) (lf 13765120649246) (lf 13219017609368) (lf 13219017609368)) (node (lf 23374409) (lf 8950600208781376) (lf 23374409) (lf 23374409)) (node (lf 34291441343) (lf 8314939138657300) (lf 34291441343) (lf 34291441343))) (node (node (lf 14376786475) (lf 17475986537488) (lf 14376786475) (lf 14376786475)) (node (lf 25954180767) (lf 7894103744345128) (lf 25954180767) (lf 25954180767)) (node (lf 120551) (lf 17620549042212) (lf 120551) (lf 120551)) (node (lf 204071) (lf 8175028430464036) (lf 204071) (lf 204071)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2699e22379a59e7868c320b182ca91680467838c5a2a18e1d967cde6967987a75982a66db9b72314a5a60b082ca9168c3e30aa39e7839e1619288ae2a1894623565a761e9d66011a515269c2a630e85fa0b141637609dba05890864048ff261e9d660a98612969863e0bc8c6a2f88c76781800e0159e1e74d81821039d9e34284ee10a870677b884e1f68ec6358418361ea5b275941637609dba61e9d6605885a216a8de6788a5b261e9d6630e87060a9818276787327819dee21385fa95e82c5060d0123fc840a1018be200382f9058d01276e987a75982a605281660579d4600f816296b85a63028df23799e2230e86020b38fe23f9919645b91663eba5b661e9d6630e81823479e19060d87a759860200f9b6e6dc818229c89a678365b761e9d6610b842676765af61e9d6696ba5b31119ded96bc70661e9d66751803e0a9840a76787327819dee916884e95e82c1058d87a759815e751803e4048ff27609dba0a98bda2f882f60be800e0159d36058870633a9d9e1cc9e0677ba45a111884e0b3a57b3f897d7465967f41f877133ac2a610b8405058ccea61e9d660579d46058816676e9b721698bf63008dee3799e22180a57a0f997be5f584267678cf678784fe78187b2099967d96ac42a767657b61e9d661808cea6db9b7295e842a7678cf67878d6627e8af233489462c99e0e29c991d95ed87a75982a633a84267678cf610b9e1e10184fe95e9e05969d87a75982a61848642760833a0bd65a300885a1967c64605885a9966c9462bc8c8a33765972c98af1964c336335658f01f832d962d87a7599dee91685c617e9dca7888642961cde68e7658337985a508fc23e00b657f32680728f6657b1c39ded95dc2ae3fc90120bea573003840d95be54e0fb656b78784fe74d653f94f9e15959d1c646665634068f6691a655f3a2875d956ccf678765573028d613d6cf5a007655313780721088bfe0cc654f31382e5952c4e294f6547320a50194ac45a9498056781a52a0be4f5f3d7801d950cde6788653f3639e1d94ecd0a13b842194dd19641f6533097810d94bc2aa11682f60be86220159e061399d3594acc7613a9e1d949c45a0aa861e0bd82f231d805678784ee74d65233438b89947c12a74d651b29ca51726e9e0d944c8a230d8a7223349a72698b89943d1b64104fc31c387713dfcf7e3f0519338481823dbcf6e464650b13d9e05941cc8e33565033be8d6193fcc8233664fb45b918d93dc0720ca64f346e903993bddee17885e67519e2245ac15e9264f733dc916993ad1b63fc64e731582d9938cc5e0b864773208cd53d9cf663fe51572fa8f724554fd745b8fd561ed87a76e82e63138c5691d9e15937ccf210264db37c8ebd40dcff246d9035935c8b62e264d3073867d933d1ba40564cb0e384b20b78bf210864c712c841d91fc48291f9d9d930c2321d5647f116849e91f64bf0efa4b592ecefa3d54fb333f84253dbcf6e3ec64b731382d992cd1b6404587b61e9e1a92bcc560b964ab3fd91ba411587b9249dd60b98c4e3179e16788a4aa767987a1799ded61ede223959dee110987992ac2e63139e168e9842212fa4a735d9e1d928caca19f649f2cd898542dd19642d649b37985ad925c4b610664930ed82d5318cc620b7473f1cf8b89923d1963f8648b3448425921cc5e0b9648305785ad91fde1e91ecd0a10864773699e1991cc5a62fd82e591bcb222f1646b0ab805612182f93f1d1c63f164673128cd1918cde6387645f18f86f5916dd6677b85f6751645708b823216b64530148c720be644f04e93b6538827a4fa644b5ed8cbe63757734f193a638193bd436dafa59386b26834f7b46891a64274ce7339968a32e97713ddd1aa46b8f763de90da3ef893e2ab81ed911d1aa910d17e436643f7609dba1179d9d339ccbe32d9699338cce62fb8ce190ecba22978b222bc64370d4833a75a64332e88a422658a0190bc22a09863fb2e9a3f990ac2aa0a982ae7dc494725789462bc64271cc85b23028429908cd0e1084e9b9058d5d37acaf22e28dea3058e92392498b3a78e9a305497f2628ac225f641f31882e5906cef63d564173418d022e242172cd8215904c22e00b640f2cd8219902d12e43fd1be43f64073de90f1900daba20599858ffcba623c899628f8a018fec8f228263f73a58f0d8fcce8a3af63ef26589bd8facbaa3908e963c584ee1d64d6f342842935acd6e2ff8d698f9cfd244f91d58f8ce4630547531068422087c2323438d122e2420b0878aca082474f1d48b861d363df06f823609c63db13e83318f5cc4633463d33488d2630563cf08e82658f2c57a18d63c7069817607b63c32c786ae39963bf3628d7e8c94b3f2cfa3ba5e2828254963bb0a2829a4fe4b3f5d79b120a194f12a6ca522a68b3e29e63b708a82658ece3b68ec9a621a499f98edd63a583868a57c63b31ac869e67163af75181e277563ab7879e1a3609db98e9cbf20b963a30ab84921c384098e7c15e16a639b0a982c9) (ReplayFast.packedGroup 6 0x2a08e1d984c5de77b660b043806e2bc66079619e21420d16e42065fb05785a197acc82358659b034848610365770589dd6219987a75985de1dc651b1228c7695d645b01f8329464c2a60cf849e0bd477b61e9d6612c84b67609e060cfa525058e45a6dca51a18f919219181621dea3ce2229e261b9884677b86427609e06184870691fa59a767a5ea983901646e908a1f587da0948eca74d84d678765eb56096a209f8bce615659b9468642760863e781a47e9169b724648646058877a8f3888a789864a1d28f0a97a825274d84ba975985e342a59997ad6a25b284be966ceca787645b77b919261e9d666db9b72114843a786a60676763db3148eb51deddee9468642760863e7819192166864a1918612058987a7599b6e6dca5ea9669d9e1d1874a1de845296a9e191ded87a9169dee1c1877a61e9d66751803e91682a66db9b728f6659b61e9d66751803e9169dee0a99b6e6dc843a94f91b63f6a3db0b4a59a30e9e168f69e2197ae5ea945a5ea77ba51a1909d8218f9e06464859a184987a75982a622e8c3e011a60a767843a97e8fda46da53f3fc901294f65fb77b987a75982a60b482ca96685fa0cd9e167888c4297e660f61e9d6610e82a68e8840678780d21359d35982e5ea4649b6e6dca6071d1a6031d2a5a997ae5ea78665ff2f8830197ece1e3358ce22a08c8a25e65eb946919218f864697a9ded97dc2323a2875997ad87a75984527819b728f3885251096b209d828656498c60808bc5973c2521f563db311a3d9946d87a759a5ea786a51a950c45277b651b97aa5ce97b987a759a51a00f9d46936a39d946e5ce946a54277b651b61e9d66973a5ee7888c3a46487060a982d23f8919641fa51a767873277b9e062148775946cfda46d901297a9e1a61e9d66464870605882a6937845a9469e0621f856997ce4b23f665eb464a5ea08ca5e197bcde616a651b12384829469d3601c9d8197ae5ce979cdf216a65e36db9b7296a65db44990b9975c4ba108654361e9d6617ea54216a65c793a8fd9966d87a7598c2a0a982d20b2a58a96665ab26b8b891decfe2465907e1de659b0d19d81946c45a1209d820e783218f6c3d29665193970816261e9d6696a884677ba3da78583d24648646192a5c678885fa94665c7379a49a915a5c9946d87a75982a66db9b7230e877e41f91963f882d20118ce22519e0d464d87a75985a61688dd6379814a059815e7889d469168c3a00fa51a46463db058a5aa2229e26970987a97185a61688de60579e22751a45a393a3d9971d87a7598c2a058a5aa77b887e781a5c218486427608c720d1a5d63f691b697165d761e9d660a982c697582c9971d87a75982a63fc90120bda53e116a5e196ae5c261e9d660a9a5c6184863e1909e06760a5aa975a5da7858c2a31c83460b28fda46d8ff20bd845a120a5e31279d9e977cd6e78765db971864a19181626db9b720f4a5da7888de69268c46057a59b38787022caa59a2a365db96a987a75985fa77b65d761e9d6600f9d46057a49a77b85fa78865ab9718642760863e7818612970816261e9d660a99b6e6dca5ce16ba49a37c9e2230ea5aa0b4804600f9e0e7518242974c9aa2e265ab302987a75982a63f691b63fca5d27858c720d182f6116848296a65d33008bf60f48cd5973c166972c15e09165c7970987a75982a616985a2379814a0579e227518c3a00f86020b48fe645b8fae05e81d21bd65c361e9d669689d9e96fc43a77b65a377b987a759845296865af10e8452767a5a33ec9e19967c0560c0653f120870e10284062f8800e0c0651b6db9b72948a51a7676523109a48a948651b61e9d660a98c3a00f82d23f89196459987a7598c3a9469e1a942ccf2347650723e802d8f6cdd661e9d660a98c3a00f82d23f9916e4638e0d058ddba61e9d66058833a7608336190836a7858c8e0cb807a01f80226db9b7216a8bf637b8af21be8b36337416376e8162190a50a1c1a53e116a506767a59e8f6987a7598c023268c8e7879e1630aa5bd967c70601ca59e74d650776e8162942a53e1389e1e8ea8d8e7858c420eba50594fc642968a5ae0c883320eb8c9a94f65bf61e9d660a9842e11a8cf6102901a4658fe20b2803e8e79d4596bc64200885a933ac0d233a65a31c186426dc8c020cc807a01c9d369679d9e1cc87469629e0609c847a09496cd967d87a75982a6119842e034840640691963f8a5ad942c162190a50a9678c029688331967c642169654b2ff8c0a0cc802216c650b0588642952a5a2942654b058864230085a5942ddba058864296e832e0eba54a767a3db77b987a759842e190a59e3f691b6404a50a0349d368f684f27879e068e8ccf68e8654b7859dba9528161942d87a75984460a9840e33a8cf61c3a50a78765bb116a5ba0cc802201c85b274d8c0a119a5a996ec45a2ff8c9a10a9e1e11a9d9d058ddba7608162116a43e11d846e7879e0696dcd0a1cc8429058ddba05891b63f6a5af77ba59f61e9d660a98446)) (q (ReplayFast.packedGroup 6 0x772987a75985c610e8406767987a759a61a97c8fda74d91b613fa51a78744070059dca61e9d6612d84ea76e9e1e31da52e3fc91b63f6a5b20059dca61e9d66060e61a058c5c677b401761e9d660a98162775840676e836259fa4ee06097ee3f691b63fc8016760865a1989e061999d9e139a52a74d46671989e061968016760967e93b81825fb8fda46d8162775987a759840676e8362946a5f295a4663196845a0059d8259fa4ee06097ee3f691b64048ff20589dd661e9d661019dba0d882a6187a5260bd82f27678be295c465b0589dd661e9d661019dba0d880160f79d4690f967e93b97bd005d67e93b81825fb8fe645b918e3f691b6404840676e8162775987a75982a60059e06196a5ba199a54a198842a74d9d9e034a6221039e1e2f68be632683320c980220fc85b29518de67898e5278846670059e0659fa4ee06097ee3f691b6404987a75982a613684f613ca626767466301c989e0fc8321005c162775987a759840676e836259f8016184a5ba215818293b97ee3f791ba40e855e19897be0fc989e9474183101818276e46631019dba59f8016184a5ba0589dd6215a4ee61e9d660d897ee3f68fde46d91ba404903a1578666767908674d84fa1985087101812a76e466759f84064214017101967e005866676790871388fb28ea4667005845a0589dd61019dba215967e93b987a759836210b97ee3f68fde46d91ba404903a157866213ea51d198ddba61e9d6610b8661005c40676e967e93b987a7599d46767842e5fb8fda46d90120058663787a3a277b40170589dd661e9d661019dba7519d9e118885610b967e93b97ee3fa912642e8fda46d908640482a66db9b72326a3ae7868c323698cf2785840e00180160349d3601c989e0438662199824a1f78ec63588bf2334890e25188c678363af326840676e9d4676784620589dd6215987a759842e0d8967e93b97ee3f791ba40e906a15786ce3f691b64218cfa3588ec609d87dd751d67e1018d6e10a8cfe8ea57e393c8fdd59fc162775987a759840676e870659f9e062159dee177844695e97e1464c61e31d9191627cc8e98f57ef0589dd661e9d661019dba0d8a6195f8c162775987a759840676e8362177a61959fc7061cc8162775987a7599dee177840676e9d9e10b88620d8a57a98652ab3268d61459c4b61cdccfe1074407101a5c21cd9ded3f0c4d29568fc141fcdf23798eb53f0d87a75982a611684ce10380d274d47370588fc2101a4ee9868fe2465907e77588661df44073f084060589dd661e9d661cc9d9e77b85de10ea61a3f8919645987367868c32942473710187361cea5e13f0c4060589dd661e9d660cf8372760a62a785477333f8421101c4061dc987a7599b6e6dc823277b845210e9e1a9809d9d1dcc162775987a759a6121dc4d47211a5cd1dec45a12ca60e76747731018d461de88461c19e060589dd661e9d666dc823277b877241f91963f8a61a0cf83727609e16198a61e74d827209496a5351c77a1018fc20cd8d45422e5363f84d472118706351a61a3f8919659f9ded351c162775987a3519d653f0cfc20589dd661e9d6635197993f0c162775987a759833e0dc9d827858c8e0cb802216a8bf63354d4717a85ee9819d451ded87a7599e060589dd6216a61261a4407781840677ba4ee0cda5ae9868fe2465907e0589dd6212987a1de83ea4229e1a3518fc2767508b93b833696ba61a3f8919641f908a767870e95d508b058987a1de83ea785a4c6342a4a5351ccfe931477b0cd83a67609dee91f8162775861e93b987a75982a696ba61a3f691b63fca53e0bd9d9e31da52697744076279e060589dd661e9d660a9877a0cf837298c9d827859d9e9879d3612380d277b884a96b870e56384061a9901646e908a973477b781877a7679dee96b870e5e8477b0589dd61dea48a627a4ee058987a7598ff646e914a55aa3ae057916a16b9e223028dd637c8dee30e841e4aa987a75982a66dc84b212e84be7609e1e2818c765f88f162fa8d465fb589f93b9e0677ba5ae627a62e767a64298cc162775987a98c9d6598be5ae0589dd6212987a75982a61c397a20cf83727609e169879d3612380d2101901646e908a98b8612973662f5e898821aa98b1627d89e77ba5ae0589dd6781884a074a4ee0cd85629868fda3f791b646e8ff2404906a1b3a62e184861e7679d821c3a3a26109e1e1238c9a74da63f01c8331627ddee96b81627759e06212a4ee627870e767a63e0cda6439868fda46d8ff298b663f0589dd6212a5ae627870e767987a75997a698cc33e98c9d8196bd87a96b9d6598ecc4298dcc8e0e98cd598cc4b2106662f0589dd61dec77a10664ef058a4ee775662b1968c8e0e984c20c94e533948e0d946ccf694666277879d36988ccf612580d2103661f1318c8e0e9a4f5986d87a75982a698665f301584860a9a61e0be8bd62f882c697ca599987c2a63fc8ff646d91ba3f690160b18bda966661b0b182c230ca5a67866617) (ReplayFast.packedGroup 6 0x3d18bc98a2cb16788ccb639b4ffb2628ff9787c7e22235e1708a9045783cb0a28b8bbd781ca662e24ffb20287561d6859a3fe5dd73238cd9772ce823ad5d832eb87ea8f35d47203a3cd74dc5fa8025b7318d9b6f469905d3eed1a63ee57ef3a28eb55f8d1c641586352f9cbe647057d72ea88063c28b8609957bf2ea88068ed567f3a48e8e3054df72998e8e37d518f125a201453cbaa3a5881e3c54a932978a912a2c8d22a2513b2978a8942ed13e44e50873208c42336507b3538d52305506739f8f09413c69218d504b086805e3f850472eb87f60728265410d0aa419503f44a903747191c1407cb9a38c879e3b650170658245404cb9a38c87ce3b64ffb1058c153fcc7ae8a24fe3062802d3f4c8f2261460715e86053f0c80e072a3cd3efc1b20844e533208f05351d13e3f44ceb44e913e46b4be747190992f7c1b28f34bdb2e8a46d0b2c0460b24bd72c98a8d215c8d22a3465b138a479164cff246d8f81162cca23278af1101ce960afce423c2418397b8de600a8c15058cca2963401b2bc8ca29164017302816616b40130198329002d87a759801a76ea5b20069dba0af816216481827819dee213801276084061168016772987a75982a6196800a1dd907a46d90121028589002c2a62f68be6002465b0069dba05881827819dee21384065f59049164c1620609e060069dba77b884e101a579162dd9e137a51d161d13e3ef41630059dca61e816275942bf0069dba0609e0621782bd004c01a76e987a759833a0059dca0609e06188840611682a69868fda46d8ff241082f200485850afc4060069dba0609e061168016772987a75982a61629d360af9d8213e84de7879d9e33d840a40591ba40e855e0cd836a21542bf188833a157903e46582be196458b0069dba0609e061168016772987a75982a61629d82188833a015855e40d82f1162c5927758bd6465a58a1624bd7101801a76e845a61e9d66406903e33a855e76783360da84e2215de168ea866732386633108cd5162c4060069dba0059dca61e9d660a98fe2412a61a0da9e16323858a98683361de45930069dba1168016772987a75985ba0d8855e5f8a619162de2230e8dda002c2d20028591101c01677281823949e05006c182781845a0059dca61e9d660a9840678885d630e8dda00687061c59d9e12e84b212f9d367609e1e015862231d83023fc8ff646d91ba3f69046163800a96882d1006c01677284067888dda61e9d6630e85d611682a61999d9e1629d8213284c62159e1e74d80d2104901a4658fe2412914e164800a00682d22fa843e31b9e1a98e9e15162c666767801677284067888dda61e9d661758182781845a0a98622162904e45b8ffe4078bd674d84d67878cf631d86612f5c0d2015a5fe10446670059dca1019e22376987a75985d60609e0611682a612e84b212f9d367609e1e188805631d858a92a8301101d87a7598d4610186650afcbde2f582a63fe904a0bd82be1624d470609e061168016772987a75982a62f8885676086223519e1e12f84d67679d361c580560c08ff646e90169839ded351c01677281827818e52116987a75982a62159d822f880167728182781862233d9d9e12e9d3601583023fd91ba4118be60588589215c4b2132a55a76746670609e060059dca1998c6a21586221859d8277584ca0e79e1e31b877a785485731a8182781845a0059dca61e9d660a9885678784be13284d67679d8274d871631c80560349e161048c4640691963fea5920bc485731a8c7631b9d8278583a61decc4633546671de9e1a215866678748570609e061168016772987a75982a612f84ca1359d9e7609d362158622015901a3d98301199c77a7868182781845a0059dca61e9d6619991ba3f7901641188567678d46394c70a77b4d4761e9d669508016772818278184b2760862261e9d6605882a6161800a0b448570a9871610fa4dd199cff60609e0661e9d662159e163118666775919298d9d81199cc461de9e1a0609e061168016772987a75982a60f48cd63239d821888302000805674d84ba767843e1999ded215c77a35d9e191dee5a60609e061168016772987a75982a677b870a171866610e9d9e12e84b274d9d8201586220c08ff23fe91b64658fda42382ce351833615c46670059dca61e9d661718182781870a11682a60b48fda46d8ff2404840a1de9d9e76084ba188a59e74d46630c0800e104418361e9d660609d9e96f8661060c18261e9d6612d84da76e833a7604663060987a75982a619891964068fc276e833a76084f613ca625198c1820cd845a61e9d660a98ffa19884c213384d27609d36787833e0158c76775830221f86121bc46631988fe2060987a7599dba0d8833a7759d8213da3aa61e9d660a9a5a696282d1198d87a759840730c9e1a30fa515060c016772987a75982a61019d8213084da13d84f276e9d9e7879d3610ba62240691963f88181101c40677b465b0a98fe23fe82ca00082f1101c4067678016))) (q (q (ReplayFast.packedGroup 6 0x465cd3e1f28ee1462c30619b518734e89c945fc1ce45bc06a2bc5163070802d454cf1e94b4f772c68f75452cb068f1514717fa5f10b2cc3e0b2513f0aaa599449c34e90d51230d7a4510bcc2aa0bc458f0ac858d0bec2aa0be43030aa83010bdc2aa0bd440f0ab840d102c2ae10244130ab8411231c8a223148cb22888c9233c8a22334a7f2948a7d0b1c2a60b142d30a982d1273cb962734a7b2948a792efcb922ef4edb2e68ed9095cb9e0954edf2e68edd3b5cb9a3b54ee72e68ee5276cb9627649d72e589d5272cb9627249d32e589d10b3c2a60b342c30a982c12d8d13e2d850c744f90c5437d13e437401f465801d444d1ba4444f5f46e8f5d447d1ba46250b346e90b13f7d1ba3f7511b46e9161403d17e40350cb46990c9402d1a6402510f46991a1377d1be377509746f910d054d1be054505346f905141cd1c641c502b47190293d8d0963d850bf42590bd3ead1263ea4f9f4498f9d3e2d1263e2509345b909141bd16e41b4faf45b8fad2fad1b62fa48ef46d88ed3d6d1b63d64f9346d8f91377d1863774beb4518be9445d1522fa51134528be92d8d1222d8510f4478b612add1122ad510b4468ab5432d10e2ad50c74458ab5430d10a2ad48ef43088ed3ead0c623b4f6343288ed054cfaa054401f3d8801d995cc720bfc2aa0bf5e0f2e49e0d2a2cb262a2665308aa64f06c82653b8cb9a3b863c338aa3c1394cbaa3944bd72978bd58e8cbaa8e863af2e8a3ad944c04294466230aba62190bcbae90b63f72eaa3f5235c8ae235416b29a81692f3cba22f34bc72e88bc52a5ca5e2a54a8f2978a8d280cba62804bd32e88bd1242c8b22424a072e98a0527fcba627f4a0b2e98a09283cba62834f172ea8f153c1cbaa3c14f0f2ea8f0d759d87a759426f2eb826d098cbae09842672eb82653c2cbaa3c24f132ea8f11978cb2e978643f203a43d5e9c7fa5e94df738d8df58f7cbae8f7664b00b8fe206b820d2f2cba22cb8bc9991ce6e3898f46633664308aa63f072882209ccbae09c63b72eba3b523dc8f62bc6637008819998cc23a205826b2eb826998be4ee39966272eaa62598acc023356627072882a8ed661b0698639394ce3e394661339f82bd983ce0661a66072bb821197fcba623c8af197cc5f2180a00d978cba2978655b1558dcd435e55a43565e32928bc5977c996973ca4226f65c33de887996fca2e37365bb2f9887996cce863a08c1596bcb863af65a746990d5968ce6e46691c34718b9a4708ed9967c57a872659339e8b9a1ed8e323b6658f1aaa58b38a8e6d0afcbae20a82bd95ed0e24334a772948a7542acbae42a65772e88bc995cccfa931656b237893d959d1a2956d1a645d4f6b00791263da44072ea8405952c20a08381ba1bc65432ba820d94fce6e34ea51b94691a994dcba242acb322f24fa742a8fa5438d1c6438652f2e68e2634f8dce3b8a52b40d9171949caa62a886392a2ca5e2a248572978855947ccc22c580922378a1e24f651b373917b45f91798faccba39b63cf390a3ea4534bdf2078baa2f750f32eba3cd40cd0aa40c505f2e69062417913e46990f247389d22d58ee5945d1d240bd17e40b63eb3a5881208ea43e1d6a3ea91e64f35e88e6591bcdfa3ad643f2eb81ca08e8271751ccb624f57bb2ba8ae619d57b72658b895ecccb624d57af063802d19ccdca3468ebd19bc66e2bb86715e9ce42419579b065967706e8b2a08450672ea8f4a4194fc32eb8fc1101c812101556327b8119500d40259d95625e697b22e88b325eba3ae5e957af500a43d5e8d0fe467579b94594035009e165e9a46e2eb9402072822a099878220a97ba2e697b63899e165e98f2675197a239e8eda47091c646690165eb8b025e6a4df1ada4ab3818e6591fc726416907746f9075415d1c6415504b08a8bae06c8b328eda42e2f2888241282455e5cd4e93154035e594022ea8f4a39fa47e59da4aa5eca3ae2cc9563937956192ad7965008f4a39fa47e94557ab399979f9599055500d7965008f5293c97b1500e4f25ec979e5ed8ba25e5a3ae2cc95621ab8b2e5eaa4aa50080ce02386fa77864f35eea4f2945d6760a1940193cd7b62c3a4f2558829250064f35e5822a2eb8b9a92a97b65e78e2a06c90168ed9d825eb979a1e097a21a58e0639e8e663b6a4ef40d9199441d1c64418ab5931ce3638f8c1592ae4aa5ec8ba23c68bca2cc95629319676937c27650064c792a97b22e88f1a2f28aca5e597b65ef8f1e5ee64ab3cd97b591fcbaa5ef88062bb8f09429d0aa429645b05b82455e5d7a65e5a43f59d8282500579790f97a691697b291f94020a3979655864a747490ef45f90ed5e5c1b22eba3b62cc8bc65e797b608a8e2a3d197ba5e591c2471a4a62c090165eb57972e687823b68ee239e8d3e5e888165e564a75e797b61a88e2a4668e6e32d8a4a5ea647f91697b22eb97a62f28b3291bd5620a39401916d7a60a6940190fd7b63ce97a58f2ce2a1a5a3c98ebcf522f263ab2eb881e8f363a3) (ReplayFast.packedGroup 6 0x9f58e7e21088822df8156098a80e92ba3d204588fe39d878205b8686a018b8e2bea81226d89fe3ca8d2a3268c823b783e647291ce475808643f8fba42e8a7a2ef8a3a5dc914a52f681738c91c34708bbda04d6720a4952da03cec23878bee3178c4631681160cc83e626fa6bf28fa6bd9fbc6ee066822e29a86e29f5a7ee220a80b96a8eb9a01d6620a4951da00d60a5c9827652e67ff5d0962609d94d59fecf363c79a359fdd49e5c2827657b57079fc8e2a9f895ea09f97059fcd5d609f96f19fbcbae2ea88419face2638a94c19f9e7b2399919a40da7e2599a59258167e32e3a4f19f7d65e6a1a7db069a3c99eac2765e067a79eaa7a59f5c6ee08c819a057a7d622087e69e4679b57ca79a5c367d71bb819a05782329f4ce8a1d567cf09f96659f2ce2a9ec827653067c7158a42198be62e3b667c3581827e5c867bf3898e2a6a367bb09f972d9edccea2ef67b33898e2a58467af3898e2a6a567ab9ea955a0a196699eac29209d97899e9d3c64fe827e54967a337ba39d9e7c756908874d9e4ce8a9e4679b09d94a19e5d6725e4827654b67931d787723ae678f171a29d9e2c26606f81999e1d04247667831eda3c99dfcb86091677b8f0a77793ba5916dce59238c87b66dc91cd9dce62e964676f02e86ea06ea40d632c23263251c347091299dad6b2275676732383319d8c7f2224675f42c90699d6cd3e3b8675714d8d3e37367533108ec19d3c9960428a0d9aee6ba275674b39e87be3b6674716f87259d0c06602f673f9c68f4a39f8eba3148baa08c87ee8fd906633e8ad2935a4c59cec08625f67372448e699cccaee09c66ab1efa6a99cbcf1e640672b1c484a99c9ce2639967233328cce305671f0c283dd95ce71a39f8f4a3ae8c52419a5723c3671b3d28e7e3ad669f3148e1d633c56222458cb3a58755630c4ca35958bb1058759250d0be3fb41db25098ba3c6a53607658bf38a869639a58bb07698ba06581da25098ba2cc8bda26c8a8d62ed8c229481da2508b329788bc662e8a122908afe62f8b96237a3a263298ce32d8e2634ea70643a91ce9a76707443a5a64328e6e24f819e1a1a7059c5d0c646b671338c90ca473670f06d80c59c2c69639951a73a58f15250c1da469819625067070218219631cc8a8f5586b23c89fd4b0c1ba086494307691a661a8b2a63192c22a38a9263288ba37ea70662e8942510a54b02b81b6083494332d8a2e3cd8b0e500a70246aa4422508086952670746981da2ca88559c0ccba1ae8e719bfcac62bb820d235cc5a23566fb09ca67303f802d983ccc296354439048245469d44262e98c66308a2e6328f3699c98c6630944262e98ca4698b8e3cd9e0e44ca5a64438cb628b8afa076820a021893e2aaa60e39751a72e38f3678391324438afa1a1a60e46966f7275812237366f32658a0d9bac1b290b66db2bb82195acd0ee44d54430768b3663198c22e38afa5108a3a6328f362efa67244c910e5ac820e08480ba1a1940232e986a3818e715acc1da06c82865ac664b06da64999ccafa05ba40a61a664701983e1984c8ba37e913995ecf46984499f2b98a0d076c99e07664472978b8a26a8a8d564cb7e3af499f5648b1e63241db9ba81da2c895922f698ca61a86be267584743b91d23b8499f95d8f1a632a6da51095929788a4262e98be0238cb6237a646911893d076e6ea632a6da510959297898ba0238cb609d96b20768f1a3c7a5762f398ce2b18aca2908e7e3c1a42e62f8d2a03688de61141db9b698c29baa5e262e9592510808e6328cb609d96b2294899e6338b9a38981da2b2a42e036a6be99c8a4262f88de34e984724fa57a27541db564944202398ca2f1a57629098be237893e433a44244191aa076a645267c22a2e88f468e88e7e6118aba2b18b8a2908f0a3c1899a267882e3598eb22fba6ef3008e1d93ce4f229e66eb51095920a498c59b9cd2a3b566e3069869207b66df2e681a638c90c64758ed59a3e68e47466db284944228e8a36631a6ce62e66d7272a4a63b566d3040a42d9b3cb2e2f166cb072a42d9b1ce4220a8f159b0c08626066bf01780c19aed0ee3f366b796c8b899acccaa3338cca397a5b291b66af2c4817690266ab34f8edd9a9cab239966a323589bd9a7c9ca9a6cb563b558475108f4639f8bd22b18b2e3c298ba20b8a3661166972ada44224f66932c88bd19a3d0ee274668b1d28b899a1d01293ba3c19a0c23a09c667f3df91d999ece7a3898f223b6658b1aba58999dc8f2280622f23789cd611d442611856a14da22d99cd442002984615a853676e51630739161902cb8e381a40999bc2ea0f9666b275a4a63b74b632d891d5999e40646066632379d45997c1be00b665b43291ce3b965f326589fd966c232091640b2efa40a29e652f9058d65934ce7e3c35e2343f8a75445cf367884f6b3da9115914ce7a3b651bb3d191b990dce423c263c73d18405471c30619f51bf0c4a4d146ece4246dce7e3c251a732d8f3639c51a339f8f05)) (q (ReplayFast.packedGroup 6 0x870cd3a18da7863b94b3b05b86869eb8b3a37e896699b8b468708e6693c919a6b590569f7666f259965e870e1c23c7a2975e39ae606aa3ca41690521819901597e7ae399919a41590363b6978e6b99a9606aa3c9259cb022c7965d253c9662538af12cee5fa05b86863ada80e066802a0558b3aa02a2952cece863a08b6a2dd99e69c8a5b22ce97073228c862bc501327884021ff880221f88821e086ee9f5816e1b886865c18dfa3b08eb639da80e066802aa0ea81e6869a325c29a3668999c257b8d3a9fea7ae06a90122948b029b791ce237910e6db9a0a9aca66e18e681f1bb840222086e205ba7d620087fe1a1970637e8ec23ad8e76a07571357d827e5c4683b1bb86e205b878220087fe1a1808699fa81fa079ff599fda325c29a3668999c257ba7fa9eb81aa2c08eda99f81eda02e7a6381a78d8a5d70674da29ea00a29615ea7fd8a5e29636ea1d15dce80a28057075dc970668d8e7a67768372e38a79181c76a18168333cda7e1278c9e21bb819a0088402030a82323c89968ff8a3ea02c4fe27f49e31bb8882066822e29a8ba6a0286ee220819aa03887e10089e213c83e667984fe00a8b7e3a0a5b238788fe3b089b627f56ff52495e209d96fd841e79aa08a82e09da105a0bcf1e57d68233c79711a03e4ae3ae8ec23a0a08f3178e1d278c40221f89e282383e613da7ef2658a05823c9e21bb8882066822e29a802a2e98402679a08ea0267cb5e88a79823cb7e96c8d5628149e31bb819a08b8a6a00a8ba6100887e220a08e35589e213d8b8a0f999e696c608f823a6f19eace7a9a1678f597a7aa5465dcf3c79b2aa0195225998cb60239dcd9d4c27652f650f2d1a4f18d0ce269f2972d823ca121bb819a08b8a6a00a8ba610087fe200887e22086e29f5a5fa05b8ac223f88f2277a5762e28e7696c99e60f982ea26da08d8a7cf363caa24f5e4827e59c608f21f88821e086863b08dfa5dca08e8938b0e8a7a3423cda4098d0cb0e3cd8e2a399919a415903618c8edaa01629f2c38f36902a7c1893e24e8a6d72a09f960d893e29a8939ada6ba8b8e2be8e323ca91c1893c57a1daa24d8a6d6c609f95a5893e2828728dba89c608f8239ae26a4a24e63f608f823a1d6870624f1da857a7fba1ca112a275875cf1e6b99b32640857a32d876a89c61c33c79a95823e7ae8239a4a69b989232d876a8cc608f7ff919a415903618c863a3b6857a06a97497ffce668f08b0259757735c1970a68d9a32670977257b57077e99ff62c397057fdd5f209f970d7e9e7fa3ca9a39422e1ba7efa1761149089679cc469d457733c7a68531ac57a52e48ef3c8a7e1163c28609f93a5100c87e22086ee1b8a7d697e816e2118336066802200a814a08b81569fb8b7e3a08e8639f842a210824a098a80e3aaa4ae8f48c6a04589c25dca08e16388ee26e99e61009fa67fd9f927ff94a2841cf1e5295fff0509faa27b8d967ed5ff730d833601182ce3f98fd693e9ff684ca10e0a88dda04d8e0e7658e4e0f6a1657fdd08a111a10626d8dda2f3a7fa3835fa77e9a15e8458c3a1119089100c3361009ff630e9fba89aa1f2376842e0b18fe63f5a4fa0a88e0e04d8e4e77a83da8bf5ff780c87127fd440330d84021c49ffe7eec43a422440330d8c6a7eea1ca7f28dda01184020b35fbb31a9fba8248dba365a03a320a041824c2ae10b82c97eecfe63f5840237682a2050a26e27ba825100cfe693e8fda30d88a20ab8bea38384023c79929679c3368a682b26798712881a0468c2842e0b28fe63f582a20508d968d059e785ca12a7eea1921118c3e42248ef6788f1e679458f21f88821bb8846163a1c28d2a24e9e3a29d163c6860cda092376a1d67379cd6882a176812842e30e82c63f68fe69438fd693e858e0a8829e3848e0e38a81a604d8b0607b9e023ed83aa0309106839890e229805a23b61d78759fe67efa78f1c4990e14d9489875cc3a422a13710e844684b6093875a28284da00a10c8c3a422c2c61dfd08a1df608f8239d37824a78e74da2819e3c5ce175a049824e0929e3a349823e8228a6a08e88185c67f8608f3708d968d085c682389ee81b63438c789ee8d0629b8748dba365a296320a299a08e82217385fa7ffdfc236e8d967ff8c828006823a08a1ca36ea272320a827365a279a08c5d67f2a8223c7a82652fa82b15e94d9a09c14280d89ee365a041a08e80638199ae14d952da01da8e15e9add5dcc6ee066822e1b8888221f80229fb8b7e3a0a7d639f88420558262a038d1a39d816ea01a81e3cd8b0e1e086865dca8220a495225308e0638aa7e1a08cb0e599a7b2381a7e15dccb0e3898eda47391d24439b6e45e8e66381a8225dc95c628e8d3e14d8dc9a08c29252d94d2069a781a07cb0e2ec87821a1a7faa048e263b691ce4438fba3998e6e32aa81a5dc948644581a626d89ba524a73b9ce81eda06c29257a8b8e28e91c1a04d4a60a495f5a01c6eea0194a20a495f1a01c6e21bb887e066802200a822e9fb8e82) (ReplayFast.packedGroup 6 0x918bce2a6cb8626d8eb9259c7b28f248e710b844a111a169100c43a10fa1fd022c6ee1b8a7d61a188460cd840225988e63d4a3ae226903e2b08ac62bd8b2e0f383d20ed839e1588089278c9e21f487be5c549e35b487c264b472f1cb87b61f396d5181ccb6454408b1068bce259a5fa05b819a008802a043a43226d8d6a3ae8ec23298e7637ea5b2306860602289e26939a9a1ef9945278c72e65887b25ba472f1f187ae1f29749181cb3a181a1062788a9a3df872e15e8f1e32d96ee1eba2853dfcf1e3df4a9b2a68f1e6944a9b3fc8a9a7734ff33c797492a6cb9e06a8e0a56d87c640449e32788a9a1cb8f1e6b04a9b3c79a75278cf1e5dd472f1ec81aa8f2901209d872d181c60642289e232d96fd278e3327eea07d181ce66467905246690362788e6646790fe4148f7e181962e6b79ac20698a993dfda8e6a09611181c60615e8ff261749e33b58d3e34e993a6558606613496708aa789239c6861b886ee05ba7d62788402222903e9e983b60f483ce97e89663cd88e5259c9663dfa8029fd91b237e95ea39e87b63c7965d57ad66e5e3827654a51b33b089b626e897e8759d353dfdae63c78f7d40fe71a39f90663ae8de29a749e310086ee9f586e21a1889a3c68f4a278903e7fda29a46c937358a827e5d151b389387b66d0503f68c9a926b89b5215ea29e6dc49e31bb84022268f4a3c6a7d605b86e21a188e63df936e46c93729fd8e066669b4a1eba5929e195e9239c6e29f5816e1bb86862c3965a595903e278a7e69ee8b0e389827e23949e36948e26278503f2c38e2a9f8903e587565b5c4a7f259695da09f96f5596ce262c38e7a1eda81a16393d9595cb0e1a18e069ef961e40fa832239503f595903e588565796487b6473a81e6db955206aa781587e7ce5e151b305b936e46c9b4a3819a3546cd37205b8f7e9eb896639e91b247391d64439b6e3518e6e32a87b657a970a99f81aa089808618e82560ba80da14083e6581e3a610955eb381a7dd4dcda8638199c14dbcf7e9eb8966399919a40d936e39e91b14dbda9668da2961ec978d46cceda96487c22394f7f9eb896669296266b599de5d09ae6381a50e9a14f6b2c38965382ca522a690fa44090fe4418f7e46781ee2468e692c1dae609f9749239d6f25c99722239972d278d9b26929a4669488e738188ed1cbd05a41481a61cb88e618196fe9ea9499239d4d29ea94c91cbd44e9ea9445100c4021ff880221f88821e086ee1b8a7d605b86862788b068eb8af62cb91b2022c08a1cb9672238ce32583472f022872e38ca7951cbe7525ca408b581808a69f9a726939a9a5ca9a8a2e588de39e8d3a0688a52996408b8a7808a5e49a3a6ba9b4e6d19b362e7857a29495e9022c8e20229a2a6ce872e6b648e36839abe6c8872f15e8e7a870408b2948b9a02299e26878e7a34e8153237a659022ca522e6961e5de9ace4dc936e089857a39e863641690626dba7aa41d81521618d4643191ce3828e021cba6e209588e22398ee633d80d20228f69587cb9a237910a3df90429b88636023a829581d66257c9672583962a595964e2948b9a8a7857a57ac8de587863546ccb3a46c901357a90126909611404ca5258195f6594955e5968e0632d8b9e06a88de404560758195e25868e06599cf1e9dc561f4109109581cf1e32d8e6e46690369648ee234e961d57ad5ea5819666554964606a9ac546ccbce2ce8a1297e91b26769a7a6a39a6a34e8f1e32d9a073b8a4ee39b59db0699b2a6769a066ad8f1ea02a3c9676db3e6768f1e32d9c639dd8e6d6cfc1a66b1cf1e32d8e6e466905640da3ca3b88d3a6b15b2b68b9ade6caa8065e19b3e8f28b9e237906290190c62d39ca27188d9627251b305b8bce2cea342069a66e9ac91b237e89b63b051b30698a9a43f919e32d8e692a6ca522a68a7ea0e81ee3ed8f7e44191b29cd683b245892e40467ab294905a41890fe1618a9a29f81ee24590c59acda126b08e068f2905a4148606638666f0698bce284816e3c7a66e9ac8d3a3b891ce4438fba6dba58a07b863a32a80860baa80e0f966b36809ab25d98e069ea666f3c78b9a2948cb639b8f76466919e40d910643f8eda2458b4629d63436a09a433c7a34246690363b68ee239e8d3a69063433998e6e3818cb666e5a8329499ca69d9a825cb8e062378cb62e581a2404d1064668e692cece2a8d04b0727884021ff880221f88821e086ee9f5816e1b886864048b3a2c18f3699b8e2a9efa7b23899a82288a6ad99be6b299ba7c1a0cc27e581666f9ac8f3699ba81e599955296481aa4739b6e8f2681f069827e8f29786a02db6e473a59199be6b26b7a66e58866b32c38e06a0c666f3cd8b0e99b91ce3b68e763ad827e37ea8325cf666f2c3910e3998e0640fc27e5cf4b078a69b426b39ada58a9aea34e8a223ca8b062e38e323b8903e2ef5b438a7857a8938e3239e9b4218d629f06a81a65565b436db91ce8a78ed92cec6862ce9a926b89b5259a9b4215e8e7a38c81a6)))) (q (q (q (ReplayFast.packedGroup 6 0x86050672908bd12c1e7fe2c1829209f93e140fcf4a39f8eba40f90662b48ac62ea89ba96a82422a35ab76798cd56a6c08a1be5a931ec87ae5b35a873cd93196a0e7b639b573f64883fa677462382d8622883567f02b802d58ac35e7dd560b0ee82d5182d70e1829729576da326b8857a6a44e2308989661ec8e21495d2561ab869656b525756c86be642505b416925680185f27b6525717b85ea7ca505b8979f1a1809fe9388d05a41d871d2a1cb2295d48e33b1a7b2238491b6a0973e1bb891a57c8b0e6a1953e1b895d602286862a187ea20195da57d962a5998cb637e8a8a5784a871bb891a6a1953e495961d246da866a0973e2468a863cd970d2a1c91a6a0973e2a18f364c24a872a19a82388973d2a1da825cf891a1bb8f222a18806a044a872469a825cfa5727e9491b6a0973e6a18586246808a22b8f7e0648a8626e8ec200b888259f491b6a0973e0a489192c4ce26914491b6a1808a1b8891a2a3913a0648dfa52194a24f692028f0919a40d960a5ef9d82529a592522491b52886e20229a862b294862c99a825cf8b122e486864f694928ed822a5ef9d822208246529948a05ba5924738e2a069910e3eea58a07b892e2469cfe4325a8f040802d6a2cc063038d656a1da825cf86ee1634fcf2d389c93f2cfce43b8fca2e780e223790ca2d389cd6a0c08a69fcb228eb5a7b2d589c969cc26e2e08aea2835a4b399a4ee3b548572c988555e5cbfe334573f1bb86e26709a32022973e5e55a4796c8eb95cfd5ee0698e2a2c7868652782765c2973e1fa87fe08a878220199de648824668d816e0648e7a692813607b8fb641590366918639692da3657b949e09d970a5cf87820698e2a4c1802e39e81c690b80da0409a1a3528ee647391d26db902e9ca86355e5c6ee57b86e267081a668c8e2a2c7930602286865e58782220887e52782765c288061fa87fe08a9a3667799220918e7a05b819200b81c690b81026868d4a3b991ce3ee81ee04da7fa88257971bb95ee5cf970a09d949d5cfd306587567f071a3b558bd626582826d588e4c63c4561f8ed96265824e230a494a12ced67e0bacf0a5e58f0d022c6ee2ce82ea38895ee0228f7e163953d584ce7a4704e230ba8b3a02286ee3888f7e9fd55539df8eb5551cb7e26f55431fa823a1d551af08e8269418caca2ba8981388c2ea022827e0a48f7e4f645870a493d90bad1ae16195521a1906238181760a486e202286ee2ce8f6a0ba8e223c6827e23b903e3df93fd388ce062e3817629e90fe46788ee8f0a7e2388827e419961d46bc5865548b8e4188e061bb8b3a3da808a1b8868669295463c68f4a9ec8e6646b90ba2ef962269c973e5848f7e1f09541588ca3a4eb554769282ea16195524188e061bb8b3a3da808a1b8868640f8f7e22685623cd8b0669c973e27896112c1d5460a193ad0bada4a21f88821e08586554906238186ee2ce8f6a02286e21a18b06588a7b25cf8f363999a72466962e3f1905640d8ee23b68d2a2d78e763df8eba21095463ec81aa095863a03682ea1425a739ec8e06399919a4159036259a5923df955d5cfe7b258495fa3c88e7a98b56231a186e20228b3a16190621bb8f6a5548b06201962255082864ea57233028e1d588cb8e38186865888e2a3cd8e6646b90ba2ef8a3a4e556231a182864eb8e2a3818966415919a3cd8e652c1c78209f8b06201829209f93de3818b8e05d8a7a43f919e3cda3c12c1ce0605d88ee2e38a7a43e905658781a68f28f7e2c1561f3df972d23bce2623b55531bb8b3a418858602286e25c88f6a587880658895520a493f1588c27e0a193bd587d6223df961d588e7be3c888821a1a59a3df82462e18eb637e8e669f0919a5cf905655489665885723418858602286ee1b8a59a3df97229f0961e3c8973e554962206a98bd5cfcf2209f81a65cf98bf964a7869e057233d2903d589c23606f8265582c1c600b536f38c8635418c6ee0228f7e2cea7a5182c57a5d145872ce808a1bb85863dfa7a5161c08a3df8b3a16186ee9e34587022a59a381960a05d96261b88b3a1bb8f6a69c808a0918b8608b85a21828eba3eca80205d857a1619f05182c6863c68f4a4db45871a18e2a05d8e06069857a6ed8e0a7c783361c3a3ca5c8905a41890567c3905243f8586466860a29fa6e262f8c2a00da09269dc9422315a731bb8b3a9ff56270228f7d582c6ee2ce93c21bb8b3a3819a4a58986e25828e2a02286863df95562599a6a41580de46695ca7ff8f1a59b880240f5a6b1ec81aa25982264188d460955a4b022a599691c4763b9566f3c7966d690cf1e54a59db2df8f0d5f5dd825ddc1c6997572715e87b291f89655c8c3b621f9ee67d097131719f21591cb022c596455b4cf4e5b4566738a96655b4e5762b18aca5f556639c58e6d597c7fe09b565b2e588de9a5565724da4422ad562b38a95f6a0b9c6157accb668451b30428269259c1aa259508b3d48bcd404e6ba0954ff308b82453dfc22a0914b3b0228f52) (ReplayFast.packedGroup 6 0x9eec08614588b630388b23018026031935a6b68562435810e358a7b9761cc0e30180260928ac62b28b3603183a2158867e0438d62761684722ba84694d9cfea12685348f922248a8cb6435684f0ee82dda12cc0e304802a3018bfa38797ee16ba80e6a29d364c182864806847304802a2fea8422a18e1e0669551a10e84248d827649a5ecf34e80e27b3684309f8286478683f2e18eb99efc64e449625b49b8cb64985d874ba938a4c693064e3a7be1a58d3e7a7562b2e391c1449d62a89691267e18366761683b22b88b22cd8981a0cdc1a226682f3a28eb99f9ce429f9682b22d8a62a07c232a06ce8a2e25cff2ca9cfd9ffce7e2eaa7f322d8a629f7c22a2e2625b58a9dbe7f5834282d5a8b8968f2a3d08c166a18f1a4d3a7de9fc8f7e22b88b622c802640f8e7e9c688023ae810e9ff9a8aa01c9b628067ff3c18e1e2b18a8d9fccf7e4a9828649167df3058f2a9f793919f9c1ba2bc67df22d8a622ea8e7e9f5c2422e267cf0a192199f0c75689edc1a1d7625b3059a864e26003800a25a80885c68ad625b16e85b68106003800a25a177a2796a1cf363c7938e3ce934a40f88024ba88064a79a8603792356a1cf363ce934a3c7938e40f87ee4cb88064a797a66a19a6a4c167bf22d88b203680ea9eeca0e4da50d7286a56a4358dd12d7cafa2ef47230c1880a19f471f1c88b5e1c767b73208d0230567b32cca3a19ebcba62e8a7ae9ec98ea28798d99ecca2628c98d19ebcba62e894525128a16511677709f9cab0a1939d722c2924f45c332c7a7769625bcf1f387c26205bc76f39c8a70c84466f15c8b10c9ca96f3dc6e6f3843a7085c1b1dc87e63ec5bfb7069bfa11184527225bfb6f3844e6fe67ab0a193b19e5cae22af8219725dc0273884467255cb36f89cb21119c759cae72a6fb678f20f830619e5c5f717843a738678b34e96b99e0c28609f93c99dcc28650f5d2374689b6748665f9978f2a3c799a59d7d97265e8f2265d5cef1259ced6c1cd4a6c151230aa91219d4c30a020673797182cd6d8cae22af820d6d5db566d8672b71f844672e5d1f1098c0e00b5cab10b9bdd706dcca71b844a6f75c0f2ea8ba23d55bf37039caa6fc833e7065cab0d683726ef5c0f7039caa0d19bd573ecc3e30e8c3273e89ba7476717193a6bb32383259accc4e0f282dd99fc3b299f66ab3e28fe96ddc3d615c5b576d59b760d99bf16d5c36a6d5669f0198c9a0cb5c8325b80c56d8dbce6d883767206697019805e14266874ff878e53764439109761719c7c268f5c0b9a19c666f3833e70266879a19bbe0d89c0d9a1c34a0ce9bd599fcc8e019832d103ccf210357332eb9c1299f87d21ef973199fcbaa2eb97621ee9aad6d5c3826d5666f3268325997d9ae3cd99a98d0c0720c85c138d09c116d6db5a7029b620d09bcd6d6db5a0ce834e6d55b5b6d683666ef5c535bb96e334e96e1704cbaa2eb9c1265987aa5b55c132ea8bae1e387925bb5b676f79c6e0ce9c1118cc6327149b66719833e0dba65d714c6320cd9bce6f5834a0de9bbe7149b556d9c3360ce83620d99c0e7149b65997c33618c9c0a7149b61996c0660c85c530198c8e0ca5bab6ea9c526ef836a7065c530d4833a6fc5bab6f39c820d19c096e2dbaa6e284a67145bab124848e6ea662f9d786dd95ce5c68a54e0f30e8dda383650f1ea879e1e4971591fc7ce1ed9731914cbaa2eb994e5b687c265e644b014a1d5910c7b26ab640732683298d0cbaa2eb87a61e8878a5d2629f01482fd8a6cba62eb95798a5c056128a1d58a1c48a87562573208ba62ea8cfa357624f07a8099875cc760be61c30158c720be557b017811154cd57a5a595320a493cd55ed57a09f82864e6557b55e827650961af326a4f518cc63272a9c660da9bd52acc5e217aa04518cc63272083726f346330d8837e6fc462f18c8ab218b61071378421824c0368e65fff01f80722805ffb33fa5d57fdc09e7f3d0be3e35f1b7f39f1a17d9fe97f3c5ca1719edd7eecd4a3b749cf2378a162735f373508a222745f273898f1e3b5466b2bb8f063c28c9a13d866a0cc5eeb7ba9f3680585d28955eeb7ba9f2617a9ff97bac5ba16f9ee97e9cb0a2858bbd056c15a00b5f9739ea6a97c8c1ca1fd826d7c3d1d247590ee42e89ca2a78bbd7c1cb0a28b91c1773ccba32d98151a9c6a61a3869255f46a757c86a65fa5a4b3899a4975ec4be1085cff0658a8d728dca28069f860d59d69728dca20cf836e7615ca377683428315c6345e91356edc90e3345b7332d97dd58ad62a0da83520e09d4958ad62a0dd834675e562b58a9d516d3db4e859a03a10ba1f96d3db4e10c84467eb5b4f7f5843a8475b4b3498eb96d1d40232ea4496d0ca023595b3f05785b16cedff21c39f956cde0da7e1843a8285b2b86b843a81f5b230d183527f25adf39f8eb96b6d38a32d93596b5c0269315acf6b39ad6814844e80b5ad7111844a8bb5acf7f3a212114a1ed6b1d35a28693696afdabe1c5870a8595abf8ba8712)) (q (ReplayFast.packedGroup 6 0x17da0257c6df1a803a2521749f31a68c58a0cb699f81da2d60cfa0f9a66cc063048e4aa2e69972fe8c0633469935c18cd1a63c3de62783f1a62cb7a06ea8ba45f8fe1a12cc0622c8c0e22da84993ccb0293c6987017810da60c67e19b8e3a16b697f09da50da5ed0363b869773d4889da5cce2639e87c2968696f3949ab5a5ae59aa4f9a99a59cbf22ff8cd5a4fce8a08c87e2a4fa8c5a58c96e338695f22ba82a2af9139a56ce86109694732da9458b0e33a89084468215e978b082527a569573a2875e1d59c1a2208eb9965c8fa9656953111a089a53d036a0e694b3d29add8e0ccb68e0694714d9151a50e4ee8a25b7332e9b71a4fc15e1d5693b158888da4dc2323a58759a4cc9e62e269072b28ac6a418679a4bc8fa02d8981a4ac05e02f41c319b867e07085ada49c31a19f69233908f11a47cabe2e2691b2c08b166c9691723e89853f1cfc60956913a4487c21f4995da44dae61ee99a9a43e17684b84467ef690b2408a0da41c31200b6903041802d9cec8ba29ca739a3fc3fa84b664799183f1928cac6928664799180c1a2fe8be86868fb1f08b11a3de47e8ed670b38aa709a3cc88e19fa8ef0e8a8eb01980c55eac6965ea68e737e8a932ca8a91a38ce0629e68df200903d428c5321e28d4221e8dce45e90a1a36e64a08668d71ad86c6578650f32d8cba5065a531e6878e694572f943972e5d268d3154854650068cf064802da32c82646e51b73d191b5a31c19a09161237f6840284868c37ac9e5e10e9e7da2fe14e395a1b5a2ec8b22988af1a2dc4ca1308f15992caca99268b312d84b219f537f4df828a4a6416b06b8169a2bcaba2b58211981cac698168ab06d80819d4c8fa9d468a72b48a6616b8679a28e1f28818a727c465432b0a541a27e89e219885a21da1eda27e89e877886e8a8689f2178852876689b23e80815cbc78e5cb6897689829a526689301780c594fcb36083821202e86f18a4e19e8a487128c8578394f82820a6978194fd3f20a2951992acb0292a570b94f82820a6970994fd49e0a293d9256cb3673f8196256820d398e85239e876215e80ab47290761c940a7389a53d000c0a600080a92a8ce622a88e719c0d19a40da851946ce062c0855232ea51a9c057ab38a97aa25951c72098e4206e86ea47152834a0802da23c78e1e694a9a22c1b602c820d2a4c1962a4688395d8ac6a20688720590f1a20ce7e20b8f095c8cbf25c8687f3898e7a34ea6d5a1ec7661518879a1dcb2e2918bc5a1ccaca2f1686f2b08bc5914e452537879e52a686b07288228ed68674e7828254d4543150876621e658b2e690364418b52a0e647f071815600b64531e18792530557332e8cb655c572f1e187925cb555755582820a293c1555d5560a6939523bcb0e23b4e2315e8e215c9c2265c951172c29115902cb0e90257331e7a47d465d7329144ab338c919506fc1be09849e317c8ab1100c42e100472f2788ec61cb4ddf2c7a589296ca5a3774f632298f613eac8a63ea514b1a49149a14cf26a144b5f2e38b5d9d0c3a29d057331169731a18cc82198466b01e866975ecd0a75e56472c796450b2c2a60b2685f06c9d81a16cb222a368572cca3ada14ce7a1e4a839a11cd3a69e8edda0ece263b64dd37838a2e44d917a3746597297a595a06ca1623789c99eec23a2eba8199e5c23a09865cf3038c123018bfa6a262df8b7a5ce17985fa80765cf8aca33a17ba03d8b7e2de82185de8ce63573018bfa3355d8722b88b697352d72c891394acd2ca34e92d5188e8463d4a842a118f4a3d48f1a22b8c122fe9cfe18892b20a1922e48f92462c08b8e389a3562d7912a40da79639d9d859e5d1c23b587c234e921248aa37b2e9a8298d5c8ae22d8a1226f52b322b9cfe4e3938a4df8b023898c122fe8e1e4c18ebe3818e763a2932e1f08eda473910e397a70232a9ada4ac80baa0e5d873878ebd47be3768888d828de505b3899611188d05aa118f527618eae22b9cfe3d28c062fe86ee1b9888233586220a1922e48f924648091ee4828e0632e87ce8d546230098c060cb8c1200a85aa48d938a4df93064ac931a3818cba1558622874505ba118f523ab8ea622b9cfe3d28f1a304a4ae9e5816e091a4569ee828648b923e41692019eec16e4e2937e4c1905b381905a2ac85ca8ae679792b88b63048a6200aa796a0a8b8a16b8242a14938a4df9306381905a9ee9f39a14c28648b923e49192022c08b8e3818e26416a4f29eec5ba7bd67972e989b69e5828648b923e480922a2c08a2290267972e992364e2937e4c1936a3818a2a7445d87a118ea622d8a622229d8608282429e58b89761c086a118886222851634688ae73f8f4a3d48f1a22d8c0e22c8c06009824a761828648b923e2c0a7ba031a852158810ea12cd6228367bb2e3923e22b88b23018bfa2cd80ba33591ee25d8cba2848dd27188b5d761c51622b88b23018bfa092938a4e3937e3898b02761a7ba02e8cd64ac897632e8a1237491764438e6e1ae9305) (ReplayFast.packedGroup 4 0x6b06a3b8e88ac646d6a370d3a44955dc55232ea9e9559d56603a9575a8cccba1548dcda8bce16a826667350a665404ca1a23780ea4046a2b2c786ae38a96616acca2e2889ab1a89d1ce4438e5da7fc6baa7f50131ee8d424046a2335084a9a87c05e00b660f2c5a60da86c4961046a1700d82cda84c90290c678f9e38675a83c0720436a0b41ea9bda81c55a14c93a1a80c23240569ff3308aa1a7ec8d273f69f798d80c1a7ccace2e269ef94d86f5a7ae5c22a8686f290a86e97c69e72908bc5a78cb322f169df3818aa1999cdce99989d59a9e6a628a8a3659066a74ed8a1a4ee4aa72a9a6a524dccb62c5910e24d8aaa8a269db05ba53d575c6a21ad86c65755c671f39c65a75d48e1a594ad23dce4623d69d31aea9c1a73ce4220491a5a1ee8522f9cbe6a1e55c303795c1945e51612a55c303895c1425c98e42569cb38982261f08e7aa5ca83a47291ce41d910e39785e61708725a71c3060f969c332e8aa1984ccb637748f32cb88f22918979941c8b29414f631af86ae66d4e733d8900524dd10e9698e729848935a6fce422098f15a6ec42e81269b738a86a239969b33108cd15f8d19a15d97e1a6bc30a0f969ab1db9c69959caa29598dc5a69e2ba))) (q (ReplayFast.packedGroup 3 0xa9ccaae275586b2658a3e61a6a6f20682e9633c7f21b898cd781cc162629e05a9ac3fa12a6a673818b5e33aa9fda98ccb6374472b1ca91c9a97c1b600b69d323f8af18f9e3e609567cb2c38b8e381a7caa746a5b06582099b6ce7a968658f2b1a6d95f6ccba963472b41d872955bd7da55b86ba57757db1af86ca5f66a5700d8c320b34e533948eb3a6ca3d63ac6a5314c915196fccb696f6a4f381a9e9968ce269686a4b8f48ebd55ac6b61b086c655a694f4668b46a536a471a886b666e6a4393ba4a95eacb0238197a9a8fc4d6a6f5a531ea9a51718dc623735ac31e387aa) (ReplayFast.packedGroup 1 0x29f3265a9f22836a830c2a8a95edcba65ed6a7f96a8ebda9ec9b626b89fda9dcae60205ff77fd88c5))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(2,14317174956040),(4,15828877659785),(5,31590016667),(6,2272956331814239162006),(7,7154040715702963204),(34,28504847017),(41,605636461463447560548400),(42,6903811391202550810),(84,157513921144741622433232223254),(86,26078947974),(88,26757124263),(90,12252776573075),(96,8636282449259699),(111,21381064334),(112,4440069733091471014),(118,50364460),(130,24736245896),(133,7084723748284552),(135,16178928514731),(143,26087339654),(149,10066995192540174),(152,21381065870),(153,25543128214),(154,25543128206),(155,25543126158),(156,13078081645710),(175,17626477194911),(176,10277415978813956),(177,10280715588489253),(178,20075359784997),(179,10280715587439108),(180,10280715588487684),(186,4620675243831819439),(188,10347922430381574),(189,10351222040580135),(190,10351220965264902),(191,10351222039006726),(192,10351222040579590),(256,16241430648357),(257,34426681015),(258,10492234943715371),(259,10492439491008010),(260,10492234943714826),(336,2953787186055468833297),(353,10870710090777),(354,8142874722520726),(355,20426549279),(356,151305),(385,2292091427099271215),(386,6556821391173150),(392,51216927),(395,10911423485731878),(396,7858783027546153),(406,62740135),(408,31870799016),(409,31870767271),(410,17626477186711),(411,13081444705446),(412,6638111529272647728),(425,11565304672823),(455,11052161512006698),(456,4438134179904705174),(458,6903811391202546714),(459,6556823548657215),(461,31858449579),(463,4511425016226477739),(467,25550480554),(468,29851475115),(476,62217387),(478,32944540840),(479,20143412635692),(533,55939732),(561,22278551144964),(562,11406619797654020),(563,22278554290692),(565,32939020485),(568,12527379213848),(569,16240626391589),(571,2292093904227692564),(572,15489718126728),(573,4169151857939541654),(578,15833181032070),(582,25952604724),(589,3886938240677518021176),(592,166693),(593,4439755275991616150),(595,4439755275993715350),(598,14665352819350),(601,10915478337514015),(607,15970888681608),(610,17279518606523),(615,17005708940430),(617,10281885027553317),(626,11759150178276422),(627,11758256689549838),(628,11759150178276366),(629,11759150178274318),(630,11759150042745870),(632,16789579000341),(639,16383207118022),(640,14321487285390),(641,16383207117966),(642,16383207115918),(643,16383071587470),(662,14680282805364274),(669,11969020535539732),(670,11970670340647444),(671,11970669802981396),(673,67224277),(674,64072393),(675,29046966420),(676,64072345),(677,32805062804),(678,67216027),(680,13238136269230136),(681,13238136269205527),(684,26268053302831),(685,7642263195390348310),(705,15418168782906),(708,13449243308358715),(718,4620673869442284719),(719,30115183736),(727,24206461151824),(728,6903813594526815258),(751,12393708111573072),(753,59093200),(754,67224265),(755,67224272),(756,34418831568),(757,28641167508),(758,59091664),(759,34274623129),(761,6904022703861952557),(762,7011619336587609122),(792,51728549),(794,4041635426846664208),(824,61182120),(825,13766485398046),(826,193377),(849,219935),(858,34154060974),(859,32126885035),(884,2309650081268142640),(887,13238136266059289),(890,285278529570779435715029185686),(893,34289608370),(898,150076599910057312855724928020),(899,13096848471385637),(904,2181857343817667615),(916,17626477220552),(920,1173550282152930470426),(924,10386409640726022),(934,4584082121668795546),(940,17625801673928),(949,13449243308649582),(950,13449243308649534),(951,13449243308645438),(952,13449243307596862),(953,13449173917031486),(961,17626477227246),(962,17626477227198),(963,17626477223102),(964,17626476174526),(965,17557085609150),(982,7009925527627107332),(983,7081983121665035268),(984,6767922642973209),(985,203559),(986,15421656855129),(987,191253),(988,208749),(989,3479087575113048270856),(990,193345),(991,81556),(994,207625),(996,199439),(999,207631),(1001,221969),(1002,14256690570497542),(1003,204565),(1004,62223531),(1006,215833),(1007,14868144796308),(1008,49114783),(1009,14535410447821838),(1010,1356409126571194286091281),(1011,11759150581194310),(1012,8177645703238280),(1013,204577),(1015,201509),(1016,26078423686),(1020,75923),(1022,4151347050742374042),(1026,215849),(1027,217897),(1028,1425710002177061910),(1029,55915673),(1031,13449243308622391),(1034,211759),(1035,217903),(1036,221999),(1037,211839),(1039,66945726),(1040,222007),(1041,25952075418),(1042,15487971180185),(1043,2861373215666866762262),(1044,213813),(1045,211767),(1046,605636461217432907840571),(1047,2870760691398346570766),(1048,15969947823752),(1049,34418831567),(1051,204601),(1052,211771),(1053,213819),(1054,8988677133927599),(1055,67233459),(1056,204605),(1057,16455825723560),(1058,59089089),(1060,204607),(1061,7519155002404807706),(1064,605423584435068472160303),(1065,222017),(1066,34418802329),(1068,201541),(1069,203589),(1070,220001),(1071,208709),(1072,7498148007314492438),(1073,7732335187937758230),(1074,7588219999861902358),(1077,1182540840989068910600),(1078,7050088989888569),(1079,219977),(1080,211791),(1083,217935),(1084,25550470806),(1087,213845),(1089,7444104811786046486),(1090,7786378383466204182),(1091,215929),(1092,7083676930625537058),(1093,13237654825243192),(1094,201581),(1095,201589),(1096,20217631100425),(1097,8174891275718697),(1102,32805857988),(1103,10492233063878159),(1105,12666426124821),(1106,9857472736277000),(1107,17556546614943),(1108,2292093077306236975),(1109,7335878509758284834),(1112,50949783),(1113,16312200422059),(1114,32932193941),(1115,4439367835568378503),(1118,217969),(1119,4439367835577029255),(1121,11760318409380934),(1122,6697699689193129),(1123,4293623424367744527),(1124,10351841726713381),(1125,7859334125486143),(1128,34426711278),(1129,17556546616507),(1131,25550470798),(1132,14250479009434),(1133,34290123454),(1134,34284600503),(1135,8668436978553479),(1136,605636479971047367548990),(1137,17548074373785),(1147,4295746327951757392),(1173,6415533341962798),(1184,6414433028434974),(1194,17486886558887),(1196,17482447117868),(1200,14868151087752),(1205,32808217284),(1243,5588936221332890646),(1244,6555171318448698),(1247,7895894090885185),(1280,44062760),(1296,50931846),(1356,15415752863784),(1360,17205822317727),(1361,33750622404),(1364,67233940),(1365,15414409069080),(1368,16452052139151),(1369,1903155066357981917199),(1370,11565304939065),(1371,6766964745994297),(1372,7048439722725912),(1373,1182775448799324172329),(1374,27690344073),(1380,64084171),(1392,3717098623224259087),(1397,12527377613369),(1398,7894105629704243),(1402,8950591349117492),(1409,48846501),(1410,46484105),(1412,605636407174237379394619),(1415,50953375),(1416,4620674420012319934),(1417,49888915),(1418,605636479971046829891646),(1419,26088128142),(1425,14595412521561),(1429,285798488128400087401924630),(1430,558200063828146558086152),(1431,13286388870286),(1432,310057506400483478959845398),(1433,2292093903012917303),(1435,4583548983462641688),(1437,14661992657556),(1439,13354301465737),(1452,181071),(1460,34284602015),(1464,3717099048448842782),(1471,13765141631028),(1473,8213862748890262),(1474,30106223156),(1476,1755652461492973095444),(1480,64345812),(1481,2202018058281445919),(1483,4582214042785185310),(1484,6768202503454263),(1487,4041781529419995691),(1500,7332601490144943),(1501,50937495),(1504,15421658409025),(1509,31602362568),(1510,28636704409),(1511,193335),(1512,193365),(1513,66945719),(1514,2310106167325256223),(1515,14663326968454),(1516,5912986078203382852),(1517,33609588378),(1518,13700725567154),(1519,34276195990),(1525,26088928927),(1526,13238136261865001),(1528,6797734357913071126),(1531,67233979),(1553,11795577819421758),(1562,62496457),(1566,14315832778760),(1575,16036111404687),(1582,8812267649719962),(1583,2310319747458951702),(1584,8425176210956967),(1585,32944525511),(1586,34275423922),(1587,17618138128041),(1654,17626474059454),(1657,67228389),(1665,605636461957543821868088),(1680,8952241019207696),(1681,17623921838274),(1682,1182883750152165175352),(1684,8949636777934367),(1690,4261370867760654),(1692,8388131031955086),(1693,20148247366148),(1694,11760047558270534),(1695,59091649),(1696,605581067188650991722552),(1697,30115955321),(1698,8530729333014657),(1699,14251011679375),(1700,6132946891992628),(1702,14594481679512),(1708,7261749535613498),(1709,34420935848),(1711,8175853869495859),(1712,4582706887329611295),(1713,7895482454818897),(1715,8316592178887725),(1717,17556679805063),(1718,15420057506400),(1719,67239660),(1729,3717730235903148079),(1736,6203733590430247),(1738,2365368574519478876717),(1741,4185333226927053350),(1742,1755653242558547256356),(1743,16655125669525),(1744,2208609392785905769614),(1745,26887639596),(1746,67237093),(1747,8174891812573229),(1749,8178122433302569),(1750,7858231926919209),(1752,29970737288),(1753,7858231926880297),(1755,215863),(1756,13766475698740),(1757,31323153033),(1762,8389227854724655),(1770,8178122433841193),(1773,31333140553),(1777,15348110280749),(1779,6556817215477791),(1788,8178123507583017),(1790,16247773284397),(1794,7858783025449001),(1795,67485376),(1796,15349453455935),(1798,31860293291),(1804,2310319753499799065),(1812,4582917180483197982),(1815,9022546548644389),(1816,12428894231633968),(1817,3465321331036290591),(1824,16039733695110),(1826,10870707993625),(1829,9022547363430445),(1832,4185825808144715817),(1834,10458391133720),(1836,7859195341732909),(1851,4295286025266943503),(1854,32807635493),(1855,55937177),(1863,25009398918),(1864,17622150207568),(1869,9023990740877365),(1873,5912986078203382792),(1881,14311925762056),(1886,62743211),(1888,25953123990),(1889,31734472387),(1906,67234035),(1907,7895065823597152),(1909,16042292236455),(1921,2162420405600921417370),(1923,24206461155401),(1925,50687647),(1927,13288006053552),(1928,14678217186379796),(1957,4186038148366626847),(1971,2199346890147825991185),(1978,3753481068554002485),(1985,1182883749943451882046),(1987,3534861210083680886346),(1990,6486178581737525),(1992,25952075406),(1993,26267917808238),(1997,11758256689536526),(2021,26268053304879),(2025,12393708111568457),(2030,6886012574018337839),(2035,166665),(2045,923636670850763328516),(2046,31856088719),(2047,14321487269511),(2048,8386548874665013),(2083,32946890917),(2084,10280714513697289),(2113,31451860623),(2120,4257602202076471341),(2125,4617890167421950501),(2155,16447352950415),(2160,10351427123695119),(2165,10351839440555526),(2187,11757088458445326),(2195,4757809466641222660),(2197,32140284639),(2198,13770107703832),(2206,4511951612099257498),(2209,10351839037902342),(2210,13238136269738552),(2212,4619016622739333179),(2213,20218434833935),(2214,58531465),(2215,10351222039006729),(2224,4403828864796645421),(2231,8601229325293621),(2256,12530342776463),(2261,61179560),(2270,54363835),(2272,4619863103614787657),(2278,10280714513697284),(2279,32528492181),(2280,66962136),(2281,120485),(2282,34274623126),(2283,59093185),(2284,13218607067193),(2285,49888918),(2286,21237908033),(2287,16248964162108),(2288,13238136269205017),(2289,34284598967),(2290,5588725115503012374),(2291,34274635423),(2292,32542936258),(2293,32944540872),(2294,34425395941),(2295,25543124622),(2296,8707201486128311),(2297,13479879285156878),(2298,6777925770110070825),(2299,31730015940),(2300,64084155),(2301,17626474052795),(2302,16383207117454),(2303,54366862),(2304,2069644947111735751726),(2305,16447352950406),(2306,2310106995455191572),(2307,13837351070856),(2308,50935430),(2309,16455554409626),(2310,17694116118719),(2311,101029),(2312,65887403),(2313,6732746084406930),(2314,22860613667),(2315,41757838),(2316,30253354126),(2317,17626477198519),(2318,16935246204054),(2319,25146769038),(2320,2346201817042747686455),(2321,8811377792988308),(2322,10351839440555529),(2323,3609645979437142025),(2324,8949636777934352),(2325,63530651),(2326,78869),(2327,13219823707800),(2328,32943220915),(2329,31333126341),(2330,10351220562611727),(2331,67236981),(2332,25012299429),(2333,32139233448),(2334,62741675),(2335,26079997589),(2336,32529540757),(2337,125605),(2338,53310635),(2339,203557),(2340,48587429),(2341,25684435627),(2342,32932193938),(2343,8177095005516424),(2344,14937676148390),(2345,196431),(2346,6777925770109284405),(2347,121509),(2348,199467),(2349,61165733),(2350,17693042376895),(2351,61170341),(2352,33604335282),(2353,17556679805122),(2354,23801450149),(2355,201515),(2356,34426707134),(2357,17209720669850),(2358,32812947635),(2359,3470297994296363876917),(2360,64311461),(2361,62214309),(2362,199463),(2363,196473),(2364,1182775522676794748948),(2365,15828877659791),(2366,204661),(2367,16455287541928),(2368,9058839049109166),(2369,52792978),(2370,25028545501227),(2371,13766475698704),(2372,43517250069),(2373,6903389177123722254),(2374,1182775239069898402345),(2375,11548799724179985),(2376,15283958404762),(2377,10913279717174822),(2378,196465),(2379,4313548933310274714),(2380,13148813598342),(2381,67224217),(2382,62740111),(2383,7085277397200020),(2384,26749511816),(2385,9058839049895598),(2386,14866129954951),(2387,119461),(2388,24472538767),(2389,17487424769198),(2390,6633809824238817809),(2391,25145463962),(2392,10527142423055887),(2393,1182775451897886187576),(2394,5912387943879447048),(2395,6486041818647176),(2396,20149715357199),(2397,67224280),(2398,34284596895),(2399,32125832847),(2400,32932195507),(2401,32931145365),(2402,1951520241139921339317270),(2403,33200091784),(2404,26268053304887),(2405,8670639898832007),(2406,95892),(2407,3212759515277322800),(2408,1182883750150548782136),(2409,215881),(2410,17211737089178),(2411,64084123),(2412,33749059778),(2413,16449637538987),(2414,6904022703862214704),(2415,6633810580962841136),(2416,6795936312805322800),(2417,151333),(2418,47002771),(2419,58820225),(2420,17209720670874),(2421,31453435535),(2422,207685),(2423,31734472388),(2424,115401),(2425,33736451730),(2426,17486886589102),(2427,32931145362),(2428,31998451398),(2429,49903274),(2430,25012299413),(2431,8670227180917398),(2432,4277237833586792090),(2433,33200091796),(2434,2272956331817461955727),(2435,13238136257932841),(2436,13238136257932825),(2437,16868812370581),(2438,5588619561984085017),(2439,31319215759),(2440,20493313791503),(2441,66940575),(2442,32676104360),(2443,5858906045942878232),(2444,25144671886),(2445,28494080647),(2446,31870771879),(2447,12599194104974),(2448,24607800974),(2449,4186389996668012696),(2450,26078424712),(2451,25543128217),(2452,49888921),(2453,10351428197436934),(2454,12530342776457),(2455,17484857541166),(2456,5912986078204957192),(2457,1182467938350411046414),(2458,605636479688402410175502),(2459,16448428265639),(2460,13355108344975),(2461,14321487286926),(2462,13449173777284155),(2463,31320526473),(2464,13081841052814),(2465,4582212389222776336),(2466,4006599093723682458),(2467,13483184410629134),(2468,34418830032),(2469,8385998717784711),(2470,13449243307596875),(2471,16448426692233),(2472,8319208362448072),(2473,14183095640600),(2474,150281),(2475,2310106995455191577),(2476,61164169),(2477,4151348977979720858),(2478,16036111405223),(2479,14390193626761),(2480,8177644761352201),(2481,17557083483807),(2482,48053902),(2483,59089097),(2484,27824827527),(2485,605636479971939107771462),(2486,1182883713795791287864),(2487,605636479688952568639001),(2488,5047131594090096648),(2489,13456871306097782),(2490,41759374),(2491,32944015572),(2492,31998184590),(2493,891347856218514770416378377),(2494,3501490388825877650),(2495,33191962760),(2496,25924320133691),(2497,136759407069905817814735867137266246),(2498,6777925769841634869),(2499,13766484110985),(2500,3534842632115397881366),(2501,8211108992733351),(2502,66971841),(2503,3320853823866605703),(2504,8530729728574633),(2505,6777926182836940856),(2506,7860432292323373),(2507,8952241019207724),(2508,16999253881998),(2509,10386268703705604),(2510,347185136688444667903617282582),(2511,66945723),(2512,23800393865),(2513,1483949446017396906406933),(2514,13449243307570735),(2515,16383070527135),(2516,3627062999282946183),(2517,6633810992469925393),(2518,13449243307572271),(2519,4583551738283589678),(2520,9020486857875631),(2521,16036111404678),(2522,12427653247962126),(2523,27025822361),(2524,12794857019423),(2525,20426545183),(2526,2310319755110411801),(2527,128660),(2528,17475181265439),(2529,196407),(2530,7258855402395678),(2531,615297792763613276417637526),(2532,17617331510426),(2533,25140472974),(2534,21246308404),(2535,13081846045850),(2536,33199580821),(2537,30106267768),(2538,6765857837432344),(2539,29983023660),(2540,66962073),(2541,8847939646900418),(2542,28238771871),(2543,2143269584373785104425),(2544,8812405491328154),(2545,17274539169449),(2546,2310106995448107540),(2547,13426093228063),(2548,25550480538),(2549,17209720673429),(2550,5588725115503012377),(2551,17209720673439),(2552,605581067610862919118868),(2553,4601497422166322841),(2554,17479206497808),(2555,31998451342),(2556,33612727967),(2557,15414409084980),(2558,17484845740596),(2559,66946719),(2560,7893827538960438),(2561,16314352110734),(2562,21388970456631),(2563,67217573),(2564,17475181265460),(2565,605636479231831417322551),(2566,11759152459977801),(2567,29851489467),(2568,27835858607),(2569,8386129953842225),(2570,58295995),(2571,67229883),(2572,17624046330027),(2573,11970671011736084),(2574,13449243308651070),(2575,67229851),(2576,30115967007),(2577,3529349439518450420798),(2578,17482581367950),(2579,30648126089),(2580,26267917517371),(2581,59081369),(2582,30254925972),(2583,25953123993),(2584,32140284584),(2585,10878095480856),(2586,48062111),(2587,62505679),(2588,59089047),(2589,59088585),(2590,1182883711112241246253),(2591,1182883712145319038011),(2592,17626470637215),(2593,25144671894),(2594,14870424922247),(2595,6556808893971984),(2596,26887659145),(2597,15421639000628),(2598,7083486392946823),(2599,25549692993),(2600,4402421487757457456),(2601,3807595047698377874),(2602,6977933679333511),(2603,28368253588),(2604,4438028557263656598),(2605,8989227815886503),(2606,16934844335766),(2607,2254762350482360162346),(2608,4257390680574286350),(2609,28494606482),(2610,34284596911),(2611,28639308422),(2612,44073521),(2613,7047336037483065),(2614,14869493527176),(2615,66945711),(2616,6129159136271952404),(2617,55915125),(2618,26887671433),(2619,26890030729),(2620,2272559204433429081225),(2621,26088128149),(2622,13449243308357151),(2623,2364359765719771012653),(2624,14251015873679),(2625,3915962913735135890),(2626,16383071558791),(2627,4617890172271352362),(2628,4583551325958077983),(2629,8177645701632135),(2630,7895894752280665),(2631,17209049584794),(2632,17626474052791),(2633,4438239733020961927),(2634,22588497545),(2635,8177644760814215),(2636,4511425017170179215),(2637,34275423914),(2638,13288408702633),(2639,7472374888607893),(2640,13484426874360376),(2641,2292091427099270673),(2642,66967745),(2643,13273321447930430),(2644,2365440418530687476269),(2645,13288006313114),(2646,65893547),(2647,32805062331),(2648,31327604873),(2649,61723304),(2650,14594482205336),(2651,17626477220520),(2652,1182883713795790499871),(2653,30249676976),(2654,14539958842350654),(2655,7048435557744153),(2656,3429292678999256210),(2657,23395376777),(2658,2272956329956259211913),(2659,1700385279739406917256),(2660,4205392174315573398),(2661,61182147),(2662,8952115276639382),(2663,2180901626505864466473),(2664,2051487103507484191878),(2665,4401998446356097557),(2666,7436005876719661),(2667,4185544952321740935),(2668,31870799048),(2669,6777925769841639991),(2670,4617465059608910379),(2671,17557083483823),(2672,13238136269205545),(2673,4185791312452470920),(2674,1182883713795790498335),(2675,34288006839),(2676,4439684908055109270),(2677,6767922642973200),(2678,7085277397199893),(2679,6777925768230236213),(2680,59089049),(2681,59093199),(2682,605581031157650915618864),(2683,17622435459766),(2684,8812478108349582),(2685,14595412535945),(2686,55939737),(2687,6777925769837701673),(2688,55932569),(2689,11977607111192),(2690,4602484373706075823),(2691,23397743759),(2692,30253325447),(2693,10280715587439113),(2694,5372203513187933706),(2695,26076585609),(2696,5443132182320927758),(2697,6904026559683809368),(2698,605580814634194384466454),(2699,2356472104893180112559),(2700,6633810580958380585),(2701,10351839844781577),(2702,66962110),(2703,8989219360169615),(2704,6904026559675658293),(2705,7049397621785145),(2706,17212681866434),(2707,310057376929979254859393584),(2708,2292093077307030575),(2709,10281334062729737),(2710,28636689032),(2711,26078424722),(2712,2310107752983204400),(2713,1182774781673063344681),(2714,2787442124458158742030),(2715,4620675243831817903),(2716,11759150178250254),(2717,8701967509033095),(2718,32006053574),(2719,17212676613274),(2720,3573019804157153415)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s36640,get4 s36640 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s36640 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d691be08f6abb10887e61096563958913d9c3c9ba2a566e33be84fe35a657324888c56c5ca6e3875b136c48f3a3cd8f1e6c5627f058832e01e8af1452c9624525f4795c82cd51cc13227194717cadaf62879b0160ae27e60a9f4617e85c67ca627f89fa6e281185da7fb66e317285fe801627f7b69ee21739ef57d1d82a7c785d67d5582b18085f6174a27d608d82200f80467d158237b8804280c581ba4a805e9948111600c1fa09157fb30e860200f82cd5a6c03aad2809d4adcc2a0b351b30cf82cd461cb8609c514b3128cdd24ecb36941802e02c89791a9c6a624e98229c3a86660b46a71a9957e50a828e603a70e3d4982d3edc7fe46c493b24eaaba606493b1a9957e50a828e603a70e60b82765a696d260d9e165fe8e320698b9a2c6808e237893a44190ca3ed91ce461982a45297e9461c6a655f942a0a3980e09d969a78597fa9c3982e5b498364ad97d62a198023c6a59124ed42a28788de24e86a655f828e603a70e60b82765a696d260d8b4e461493b1a9957e50a828e603a70e60b82765a696d260d9e165fe8e320698b9a43aa5a63eeaaba6068b1a02388de28790ca24e8a5222e982aa16816e9b897e9aaec6a655f942a0a3980e9c3982ea9ccb2e8eb670f1a9957e0a49429942cfe23df505f40d90e234ea69a094aab93dbc05e04546a750a86a66038f6e0a68282608982e5a6a6522cca7b242a81b29c387822f198363c680da28497ea1568d3a9a6909a417887a1a1868a08697fa017a4a7a1a8115417d7ea06c980e4ad87623df98020628fc200b86f201782191a9d2b6a15982e0a1969a785a65208a8f7e06ca85e5fe87821ff8806098818a60097ce60d80da5fa802e39e8e3215e86a604098222898d4a3b9905e474863643baa711a9c6a606c86865ef983638c8e7a99487fe5f381b25ef98364ad904a60ba42e0368f7e062942a00b805e040a40e608981a2898d4a237a4a63b94f6f9428f6da19ca422f3650b942942a9c3c28e9ba957d942d2b6040942a0a6828e60b957e2cca87606c8fe2031820d3dbc2825a64a73084a70e082417f10fa509053c14e29c8dda05f8f6e38467ab18f85a1802e8660a3827a4f4570b05381795bed70a5be948e0a199f57cbd5ee4e9829a5775637076828e0a5945131ad4d631a949d555d556552a7aa58d5efbad49f2e7be85ca8025f2f17d85c67cb6b538129f5a174a281aacde0224ba30d6d4c0220455b136c48f2e3d09b516c4eab26c457ff69a97fdad3cd3a9a66b4b9aa82c96a0cb0e6a04c4f31882e23138981ad1d95e2599921ad0c3f20f880660cc6b3f309892e0009fce23159cb3898e2a6726b3b288949533acb0e32d9e0e33a8e5dacdc1b25ef415b086821201781594bcd2f299c9909acbeb2e9946b3367099220bb97e5acbc8069fe562b647990e39e9629929e4a6275425708981aa1ec8255acacc26448ab2723190f342c8ff5256d6d261789366148b023c78f5295d8bca2b2984a32d9d826108e7a785a3b660f87821aba5a124dcbda2a18f52076893661294320a0828e5a8958206c895924dca863d481da2f68a122c88a5e3c78ba2389ab26560983a1ad8936473a8526108e8a43c96a20a0943143cc1b208e90f29e58b8a3b889e634e984dac9c28e50c6b23615a91a5a86027809a00689f85de8976027809a04616ea2b9809c5b6171a025aa8c21a2b58ae206daaa189ec23289e67f32eba7f184cc3fa1da857a84c620f3389b4615ca20d9a6d0e240da699ac7cf4e2a16b1b1b99799ac5c22ea976b130bb84adac3c9fe28189020436b0b01584720be6b077f1a01a0d49f79ac0c22a09a6aff39f8f463ad55d721195d68ec6afb343841dabdce323cc91c1abcc7a69d6669b27589d22aaa699abbcee292989d9abac1b209b43231938321ab9c92e231432313c83920c85f3baa68a366bd5edf7cc9f3a17e9edd43cc7821e490f26106ae33448421ab0ce8aab06adf201903da46c28650c679f08ca79da22c106a425ad36b487c21e39b096b4daa21ea9ad16a6da9a1bd675302da751694cf46a20572f694972da0dcafaa0d5c132c3a919465cb36a224237704919506fc23606f67072c5a705382cb1a38266f728aa6f57c1cf2a7c14fcb2878fc99f8cb029f84f132eca5cd267c99e3c44d172668d159b9c8da2aaa6e62836adb3d094f1a6ad49a51d944e14ca9a9ab5eabe9e46ad303880de6646acf2eaa82a08c8e8a2b48e3638fa3d23ae8ef6ab051a720691a5374ccbe3746acb00a8199ab1e48692b8ebdab0c7521d66abf29a8a6616a6abb3b88aaaa116ab734e9991aaccf2a6c66aaf3ca9671aaae3fe1359869a42c996a4268e300988b20438a0157fcb0ea384f633d895de1a595fdaa9caca1a064d7298a4d5a70c6c2a706aa39048b89aa7ca266bb6a9b28b8a3a5384dc732d8dc5aa5e33a85c84368816a9306e86ea9e35d2334689ae26d9d227458b89aa3cbfa3048e1d1c8c6ea1c8421702c8215aa2c98626c8981aa1ce069c268e32e3a8e1) (ReplayFast.packedGroup 6 0x65087ea657972637b8dfa21f92ea72d999a2c096652a8c87e2a892ea32e8cb65f2998602ea3a23f882092a8caa26508e2a06a972637b8dfa221887e1e092ea72d999a2c08e6a466905618d8576ad194fea0b5cb72ca8196405ab160844aa31fe99aa37b8dfa5c987e26578f1e2a8a4eea3e572751e972657286ae91f57275c98cba32d97ca661a76e72d572737b8dfa5c9a68e57299221a599421fd87fa1f8a76e5b999aa65799863c78b16a72668f2c786ae65087f61fe87e25b999aa9a3995d5c9d7265f2668f3898f1ea89a8f991fd9421fd951d895c36e0d59f7d7dae0d60cfa0357b7ce7ea5b4def21f992237b89de8959f6a451dede451a9a57dae25637b89de6699922221887e1a586be27886ba65095ca5f287fa9db820a66a99860f58f1e32d9f69895c8868954def2218dee895e4ae3b04def648887e8098dee17385e67fac5fa7fa61df173a02584bc7ea1fd85a537bd92221f8dee748dd2217085ee7fb5d2380385d68944def21f992237b9f5680989df277952137bc9e2451a2b9277c8866158dee27757271ae992137bcdee657876a6484def37997ed277d9a63798dee37c8c02277972665787e272dd9421a599215c9cc0237c8dee37989de66999221a586be1ae994257297ca1fda76e1fe96e666199aa393cb1632d8f1ea7249df669888621f878214589de8ae8e4e8ab972614588861e089de21f83d651e9dd23c7811e04e99aa7a4a2aaab795623c157271988ec1548c15e8e787e216b551f09d96e5546c1b29e5550f35280e69a38ed553fce8a08ca7c153ae93e96654d31b99e1d526c7ea22554771aba289513cf4e94d40ab15e80aa96449df8afa20a21fa2f5276caaa276490b06eaa929db80ae16b8c022998df22bc8b8a27789094fcca122f3460714c8605056eaea05682654efe69a44a480f203a65148bc1ca8ed4ceb3a2823287747a31e895225478e265138cea53a85463cb922e4ef93f25e0a6521e0949a1db86b621e909a40da852abc94d220594754fcce263cba5e22cc94fe2f18b1632d8a12290950e34e80a6373885aa5e917148bc7a2548951e3898cea53a8f2e48b86c60a5827a54693f297894fe8a2919a40da852abc94d251d8816a3da59952dc8161d54be72f9a591508c22a96a4ceb5479cb633a94d21e8952284ba8565468f2a48b8e262c394223df82464fc8b8608ba8fa3af802e47391d23469196443917a53f911628b8686371820a34a8d3a017a90a5435423534944e526876a50893f29949e161ff94b697e9476106a131508ce7aa72972632e8cb652d94fe9db942172dcdfa33a94d284ba85654687a2548922e72d822a090a4124fc91961f094fe743951d72dcdfa33a94d21e8952284ba856546922e091949a3f8951e2c39cb653fa3a21a186e659994b572dcb0a3ca8cb6743a9ca1e0a64e4fc4ceb1e8952284ba8565468f2a48b8e8a08c97d6966949aab193f20628fe2748951e3898b0e72da3f237ea2568e894fe32d8cea7438e5e2d187821f4919a1d6888e51d903675e8ed6a228d3a54363a306d80b290362571b9a5eea555d0f2c38e263ca8cb633aa94e3975cb748b8eae26e89ae26d893a53f8cb628ba2566fa9d0e17e9cb5895d7b62e2950e741a25634e9d09748e12e966818a08c8e8a1e89522a15951a3ca922ea0b89ba74889b628b893a53f612f48b93be84b94d23a282325f593f209f951a2e88f528eba82e2aea5a984bd3be84b87a25488e7a8e893f209f951a9788f5254794fe5918bce3c7a83a32d8a1229091cea5c950e96981ea95a63a31e8952239ea12e513922e7858f7e52da8f691f8e321ffa42e51d80da34f83fa147a5163b9612f1e895228e894d21ed87c284b63a31e087a2548922e3a282325f587564fc87ce52d8596a3161df96aa82d84bd3f278594b53c3e33e812883310fa1751e8d51e8e894ea3c3947620c8baa87794b61e8a12e08c8812ab0856aa6a612f51d94ea513851a5348d6e0feaace51d94ea513851a15a8f3a84b6acf3be856a84447a31e287a2534a3ce4fc61df3c3a3a220c944e53a949a1db947614686a21e5861215a8f3a8828f463be951a877828a1bda6524fc67df71c8efa72463a33c39476ab7a73e5e993f253494b651383fa547949a388c76a3884f0f3c3a8de53a4f0f3c393f220ba6524ef9a520a595193c3c28a5468f4694d827a4ef483348ba7de53a8f0e3d1978248ba7de53a88323c38f46546829620ba6524ef4f0f39f922e9f7883253a91a23c38ac620ba3a25e067df39f8f4aad58d223ae4833ad48e7e53aaace9f78f4620ca6c65e0483339fab5253aaace9f78f46ad68f165348baa52d883208a8b8a29a8a6616c949a1d8857a7266b5b2ea8ad22e2822a5e067df39f8baa4688f0e2b48e429f78831ad4d22e266ab52ad5ce7e3d29b4a93191a1ad4d4eaab3ab525346acf39faace3c1914e3d19781ad4c9965439476350899a1c1842a53a947614c944e15a83fa84967339cc8f15ad2c1ca099423f3a58e42)) (q (ReplayFast.packedGroup 6 0x64791d27ee530f8498f7e06281b290b80da994878244a90e240d89ce2d5a4a64c39fba646530f99481b290b8f7e062a12692980da44a90e22738b422d588de28590362c287824c3a84664a530fa1aa6724bcaaf64c364a7036912a43889ce2378a162758b0a1e08d4292987fe4bea671929cb422d5991264a9e164708e32642612728588de3df819606ca42e036a652201a7c2849a50a67ca4a6644650b8498f7e9f0819612b81b290b80da28588de0a6a896517a4a72d78d429da61273d0a65220199d33cd99f9673ca2652459bb3c88b0e28595ea27390e243b912a4748bbe2d1a83957acb0e3898b562d091c14c2ccb66a052db0a699ed446d03243d416b12ba6d205a9306942416b57aa6d205a8f224464fbf6dba52505ae6d226492da929816a57a8ec699481b290b810a2648fbe96688354b6c16a57a8ec606ca42e9b4810a9948fbe20d92fa3f8a5993efe6d23ef911b4c2a5093efcfbe57aa6521e0911aa0e91d642ea6d22d79302942511ba1795ea9b48e7a6734fbf9b48fbe480a5093efc1b290ba6d204281423ef92da9424fbf28c99d205a911a66e8b363ef59d3a17a6d2673d2f6942511b28c8a1257a81b290b80da994878296491d240b8fbe2b08b3697ca12661b4fbf57a816a3b181b29b48baea66a50905ad11a9b484ae994822a05a93063f899d105ad11a673a65206ca6d208a8bae9298fbe18f865205aa8ba00b64a7a8c8fe1446d9ce57a84ae9299119a8cc29a48064a73cc8f2668c511b67384ae929911a68c64a72cd99ce12ba4a6682a7bb0a69491929d9ce3f095ea12ba4a639e948a0a699dd929d5ea2ca8ac26738fc206ca42e04284ae036a6521e0a83a47491d640b90ba929949e52287a25178b5e284a5f250d8d2a146aa69929d1d245e902e2b099ce3f0a65257a81b290b810a12b80da1e0829a64899de14ba4a632da755929ca1297c9876849cd2aa9a59cf3f0a6521fd95ea12b878267d948e6738e7a67e8f22a0e91d642ea1262ca8b3667c99ea28c8b5d849e6521fda6d24be8fe208a99d33ef863e05a802d646c29a52955eb9a284ae994930e4c19202201829a4be511b0a694a123ac29a67f44af9eca9e212b88ea2909a2123ae5e212ba7b2a1599fea78930e529855a68e8a1294d8f1a06ca42e08a9a1257a88de999992a03f8fe209144afa78a53606ca42e99488ea9788992290a6e212b9a15264c22a40548eb97888e9263e42e2eb8026929a99923ae9e2290ab762c0a9e2284a5363c6a6521e081b290ba8569b884ae68099ee32daa52646a86a20599be67586a29b644afa15ab76389a9e2284a5363c6a7b206ca42e036a652ade91ce47491da6db90ee40b917a4298d3a27589d22ab88de23a898e26499eaa8c94921568dca37384ae205a7ba15a9c8d12bcc1e67a80da1e099d2849991620d84ae12a861299583fa3fd911a34761271e0a86a13984ce66eaa4684986361c48879adece261e08d3a3b86b77978a9e2284a5363c681b290b80da99487826838a426878d3a23789d643b91d23b78ee239e8e326788fc2671668b9b4a509676c7469a2499f676899dadcce163a2ab6f8e7875588bca1e88b565f06c965dadacf1a94d6b672b98979ad8c9ee35a6b5f50b8f1e1a96b5b2bc89560866ae7309aae5ad5c23a3a5881e1d64be393aa4b291a8be244f4cdb2b68ac22ba8ace5c183d62558cd9ad4e16683684867ab618b3c98e263b85d9f862892e7676b4724ba05d681c7a63528f263899a05ac5c8d226f6b138d1a176122a0e5a7ccba6a7c6aeb20b810a3c58b7e2e18a0e2ba8271ab3c6b63898f26381a4f1aa4eabe8e78df22e26a5faaf8b89a89c0ba9034527149ab119b4c1b69b46a1738186be93c655b32ea559a6aca8a29369a728a80a5693c79a1e39a4da5ec20e0f38211a5bca6616b694f33883d20f58209a4fc1ba19fa8ea086693306c8261999c0e699967e7a3481da14f854a50567c320ba6519e5c9a239f8b899a3c6b61a294bd91fc2824a8627b2eaa7e57e7c22a4a3a41172dccbe541585f06d916d616e9d653c585708a8111614cc3aa8541af06baa5d613cd3e350977d612ce2692a583b096a931256d85624dc9365609432616828e09d81da25696a124dc9366165177a1581d924dd43245d983e2cca576a1581da3d1985e1a88f1a2f18936978984924dc55a24d98522c08a1232d80a6290984d45dd85aa1581da9789176612943260e809250051772cca5763c68bc6284985a9788a4261294326138b1632d88de24fa5a645d8f468eb985e0768d3a1568dcd60ed83a9ec985d60ee76e6128b162cc94323c9855a28d8cb62f18a42613983a5c9c6b60294def37b951f8efa31235da31537be31a8ca8da28cd440337b88e6100a10d37bdfca80f84367e749df27799a52a8e2be812833e83949df2a895ca27799aa201951e51e49df3c78e262a895ca2c7972637b8dfa2218782399919a40da83a39d8e7a3ae995e89e89de96654ff05b8f7d2a8caa25b9880666a87f6) (ReplayFast.packedGroup 6 0x6758f2648b96c9675d22e5b1550f61199b667386e21ba81da54391ba09e95a9543c1da3c9950d673d9ceada99b5673d9b63c68a866a659c73ce99d166dd9c607699b667398463c68e7e3c28e4267181da3cf86f6994973d673d9c658a81d9671d84640f9919611cf1a67186ee4ef9846646d91a6418f2a63f591b3cda72d611d8465698f365685847ab7991a61198fd646eade3cd9919671d9c63c6a9ee07686ea3ce81da56999ce674cf2e64159cf20a930d672d30e56959c70768f4266fc1da66dcf3a63f591f3ce81d9646d6c209d9451611c27e5b1573f0a296c558ad62a6418f3e640562b3c98f3263f550f09e95a54efca86022530f09e96c54bec486015a46a4b6c0ee3e79001440eb0e04650fb2e28e7e3a650f7132a4051b5c6121b546572bc8656a684f5b0ab80d20138f5940cc70616c502f2ca91392abe892135986a2ab502b93a915e3e3a29e33186ae0284deb24b803aaca4b5701881f602f4aaf13398192aac3a67754a9f42f8f8e0284a2713491a11c8c1ba1c849cf131aa0d250c9420b248bb2378b55150c28e05a95ed149d7762bc416b99481b290b878203684ae05a8f7e06288ea4c19a1a99c9922527854267d9e16a1797be67099de68d8e3239e8d4a3b991d243b902e14997e6246aa2668286732378a1e275454312b88ea1508f3a68c463b3cb9a35150c8ea12b949e05a9a1a28a88ea12b89ce6828b363df930652781b290b818a99c99220659a2605a9a1a05ba6521e08a262368a9e2aa90f668d8bde98999de670903219c863a2d088ba426854261d48bb03690e235089d119cc1b212b88ea2739a0a90ba6521e0816a3df816e0659a264c1818a99c949e648852e2cd8a262368a9e2aa90f668da62667090322f799de2ab9a1a03690fa440902a41590a618d887a1c4aa2118ec1b212b88ea2739a0a90ba6521e0816a3df816e0659a264c1818a99c949e648852e2cd8a262368a9e2aa90f668da62667090322f7a5fa2ab9a1a08a8bae29d8a7a22e8dfa37d8672415863aacc80ba4bea40e3328cce9c883d22668dea9f78d42723467306c84ae23a89ce682a42e994878205a8f7e05b81966899306062a672527992214b8b3628988da2a78aaa43d9a3639f9a1a45c8d4219c50f7527992268680da352a69a3b890fa45c91d243b89d22d08a7622ea75632a8f6e26050331a1869a90380ba5f94a2723a84ae3df930652781b290b818a99c992214b816a68680da994878228992da27590f640c84aa23a84ae4c181b290b8f7e062a6725cf98754b6c4ae23a81b290b816a68693063df818a99c8d426484b57352a669289cbde3f09a366708d4a38c89db61189d5273c8ea12b8f7e06ca42e05a9a1a4c1818a99c88de5278a1e648852e9998cb668c48eb23a92da273a7ba67a49cf273a7fe27649cf4b68f7e06584ae273a89667c49cf2738a222be8f7e05b8b8e2d58b5e44b90fe29d88ba276a62628994864b6948e5288e2a1a89a8232a92fa1bca3a23f852fb2cd92f9289c9da06ca42e2d589ce2898b5e0a68afa3df816e2e3912e43f8a7622ea7c205a8f6e06ca40e1a189da98992da66d8b362d58f7e67e86f238a9a8232a92fba4b8fe1276d2da276991a67f52db2d589da27388ea3df8196062816e05a81b290ba65278597be1ff9a2e68494a62be8b8e2cd8a262ef912e43f8a7622e9a3a6728116941805e8e889821a18caa6a04b5727681b22d597be6474b572d58f425234b570a699d1276c9ce3df819606281b290b80da2d589da28992da4be99f299c99123528f2a4bcd3be2d752db3caa6521ffa85e78589ce2768a263df81961e092da68a99e26718afa2e38e7aa0552db2898ec62c399ca57a962a439ca26352950e3b88b467c349db23a94922768f2252849db2d592f22e38afa273a6521e0948e785a85e521948a38c8e7a4708a122764b5727388ea3cc92da2848a2667392f22be8b8e276d2024bc8f7e062816e06ca42e036a6521e0a6725178d4a43988ba29d90fa43890363b78ee22d589d94b6cf322738f7e06281b290b80da994829a4bc8b5e44aa69a35292da51752f33df81961e852db3cc8b5e44a9036a1a88164bca67296492f5273c16a52592da66f816a4c39a223df81966858b8e2bea6521e089cd66fc16a28e94954c3c16a525930e99450e7062893923ac16a99488ea52590e6688930f20192d9439c16a23a8f7e5258a320659a162e38b0a99487820a699ee273de16a1799be6758e3239e91c23c89a1d23acf7e06281b290b80da994878227388ea3cc99ba439930e4bea672644530f99493031ff9925439c9ce23a93023c68a162378f7e05b81b290b80da352930e2758e7643990fe91ba83523ac9ce84994a623a991f12bab2e68e530f2738a1623781b290b80da99487823cc99ba35289d643b91d23b98e3267e9e1667153038498f7e06581b290b80da994878268b99ba68a49cf8498a163df819606281b290b80da99487824c39fa62d78b462d09a2e4c089ce99c90ee))) (q (q (ReplayFast.packedGroup 6 0x5008ce202580ce78b446318184612a6d17e02f465f2378a1a34e9a7a7c94607181852a2a6865e0768f5295d87f22f384ae569889a2bd88962908cb614586864e7a9a6566465f181865e092a0092a6c65e09d827a0768f522a69455197e86a181865e2c890fa5ab8e7a5af96c654d96a612b8b1a14a86be3819a4a34a8d3aa1b96b943ece8a08c880aa3185961d5465fa1a96c6389860654d84ae2e8852a8eb8bc607686c68a2919a40da8525ab8e8a08c973e22e460714aa856076a9e2a1a84ae18196a65b186b63898b168a2919a40da8525ab8232966901605b96beab38e062d19a4a290a789181e85618190fa12b890e6d18ce250081da06e8b32086865e01982d615ca8d282d9fd64acc33e87850fb12b890e6d1a85607687aa14a868643ea59a4ac8b16a5c828250f52b3076828251550fb12b890e33881fa0b594020768572a34a7be883465f12b890e06e8b320318219181c1ba2cc8ba21ba8212086818a02b8606a0a802d181cb3206e86ea08680ae084818a0c1a86aa78a8563b18ba2a60a8a61818e4619790fa2e1aac62908ec6904890b3038d5e24250fb02b818aa78a536a158ec62e888ba3a98ea22e888ba2df8a4226c811243e9d1e1429b760ee8c669ad890b4ae92b280048bb2688b89181c1ba1ba8212062821aa628909118c4621818bb2256852a569a85606ea9e20768a1212b94561e982825b1880e90b98b20368a4239e88b9181cbb225686060768f52a159e1654d84ae2f387d2284a9464e746072ec895a181939e4c384ad181cbb2256a9e2284860612b58a32ec895a12b8bce28486054c3ca36181446362884624c384ae2ec895a1e9852a34f9885628c4622ec895a0768f520748a8653a98a267396c5628ca862a68e2614a96a65af96ae1af984a93ba7492a6ce262f38a8612b8b9a06882762a6816e50d98a21e84a9b2a68245628ce061af8e09118c1ca90b8bb225684622848d3e14a84ae2f38a363d481da1e99456621ce261b1a94286244632ec895a34f8ec614a84ae3f0841a62181da3d487f62f3ab628d8a1be1ef846212098b2892a10232da61e8e5588712b828e181945522ec8ba63b46071e9860561bcb8226f504f9e181a615e904d38ece3a166867558ace0638a86969f852c31b992c1543e7064734e631e78e6145dc4d615a44af97884ad3e8c1b2a2144af3e891763e8a9e2284a7b263898de14a950e5ad81b2264a42e6358a4203684ae63486b66128d3a9a69199543c2825114fa397895963e881da0a394454fcc4d6134ab014b1e5c68244fa3a9c959651198de4b1852a09d96b65b49e165f598e262198a206998be61b452b6468fa214a950e3c68bca58a4fa36468f1a3e8950e2f393f229098f14fccf1e14a4fa34fc99c63e853f36468f1a4fc59c714a8f1e671950e51659c709d808e237852a2c599c643aa5a675159c7237852a54399c63c796c9671cf1a646a5762b2950e2eca3b690b80da2758d4225687fe67181d93e8c52a5439fba675452b849991a3c690aa54399d2569991a3c681da7e98bca28498de515808e543a1266418f1a646a5762b29d8262c8e7a2ec852a785a3b690ba97662587821ff80da1458e322568d3e0518ee640d8fa1849d6c654399066468f2e076a856831d9ce56960af0a081d93f2cfca0955fbbada99197e9d91a3c68bcd543d91a54381daa378e7e3c6a576ac7a71a2b18bce3ae91a233e8c52290a6ee3595f0f5b18cb65ad550f6468f1a39f8ba2543a57608a8aba2e289a22f3550f6468f1a5435dd712e8419722c1b6086591f1fc8011646d91e6465a839dd9c8a54d59bf0a19435647d91e66f81da3cd9a123cdaade5b159bf3d0991f39f8f1a64782be624aade07699be62b852a61d87621a2857a894a5823ad591f63f987666f991e62498ae5b09a6a3ce81daa37ab220379451647d8fe5e9991d68dc03aab959bf9cf99bd68bc2765b05a2b831836a82b5a278959d7d688e00a0765a1f82c9e82121a10d5cfca6a2978b7aa3151bbab28f7d39ac7fe587452b46e94025cf852a39a8cba63f4e6b5cf991a3cd8e6aab79a125b14e6b39a91ba1bc452b39a91ba14a86f1685e59a3df8841684c28651559f308081f22bc452b39a973e684991a67c91ba5008f1a40faade21fab227b783260bb852a82d5a136258f3662443270c9a66e38f91a167cd73ea379919678d58a06a9535677cc02337573f3c68e6a46ea5361be562b3c798e139ad73e1b997a658a8e6a675cf1e56a4e6b5cf97a658a8e6a3c7987d39acf1a5cf97a639a816e0918b863ae991a611c9b62f34e6b5cf97a6646962a2c798465cf9e165e991ba50086863c68bce28499d638199de5b296b63898cc20258f7639a59df3c799b5675cf1a2a18f1e63e58475cf97a63c68bca646573f647962b3c6984607699d6569a53658a98fe39f82be5cf59d746e98460748701611c6e661195a5673c27651559b709d9459611d45609d9e165b1550f94da00946ed84666d99ce1b881da54391ba) (ReplayFast.packedGroup 6 0x23ad2ba8ed42e34bf93260b8936623a92ee4c548eb4dd86224a5aade4de88ea3c68f222a193690b8c02a30485ae4c993762fe8a6e381aa8e4bb93161a5857a897808a4ab82e280182ba4b252ef78592554b9e6524aee42e1ff8115495c6224a5517f22b9cfd23ac8ae1ed88ea73f9265455cb762da8af1445ccfe84150fb0389995412db0a35099793ddcf3660c4ddf17b9851070cde6960a49a070802a8f847eb28e945d054cdde0548f761fa87f61ff88061e08992412994265799aa64895ca3c788e9412cf364ae925645f904a4bc9465412cb0e39e96669688dfa32d91562a295bd3ddcdde05487fe669947e0a498a5377c1521fd87fe2018dde652948266a99a228e8afa66b8f362d79132443aa8664a4ddf3778f761ff947e41287fe1fd8f2a43e912a40da59265150fb28e8b5e667504b1ff87ea6584f7737781521ff99a5377c1521fa87f61ff87823c7904a3dd8dde65090fa6574ddf37790ab0a487a1377ce263c787f61ff87822e3930e39e8b124709f0647291ce2848a3a51b90fe4438fba518a3c237781a61ab8f7e32a816e9ce8a753ddc7fe054904a3c787ea3dd9662657504b2c38b026664f771e08f1e2c491ce4438e2605487f61ff8f76666993e57197da06c97c61bbaa26660816a1a591153ddc7823c78b12473910e1fd87fe3dd9462aa1945d3ddc7823c78b1247590ba473910e05487f61ff904a2d78f75412ca3a3ddd942aa19921054ea721e095b605488061ff998e3dd8f1e1fd9936a1595be23a99153ddc7fe054aa7266241531ff880605499ae1ff880605492ee3dd904a5744f771fd87fe20181526528e2a32d948228d92e62bf8a52069808e1ab965a6658a422f38bc63c68ac2377a4323dd825a91641531ff87f642a8f1e6518e323c695b639e8b9a4b98afe2948782a1595ce2f381a6290aab6054999142ad2e656d87f61ff87824c0946228d8afe243a8563d4994656c8bce2c48cb602391ce443a5a695a8a4242a530356da592473910e38c878263488ea51d9301634d5b696491ce4438e321fd87fe634a28aa159255634e85657358b79bda5694b9da7e56d87f61ff880664f92e666898d262d904a57158d33c7999d62dce3296491ce443947666758a726495cd56dcf521fa87f61ff992e201996651987822a1995a95d8a5238c8aba2bd8b322cb95b66589952069808e3c786ae32d8a36596a5a26558e7608a97b5628ddb25c9c12a74c5663656930f1ff87ea1fd992e3df816e58a990d45fd17e56c52bb4ae94814bcc29256d52bb0a495d145fc292518515723a829251750fb23a992142ad93a984997d417c2aa31d9155413dd5a0d39f7d3f2cfca7cc81ea7504fcb07881de77447130bba0be82a87128394e530f7a7660fc4e0b2888d3a4bc49db1ed88eb38c904e964460723a958512bccb696841d718181d63828f461188f52076852a12b8e522cc8bc62848fca276990699489921a8855a32da28a1e098fa46a8a4205a8e0645e98f2a7a8dce1d88d4262d8fa224d49db3d481da1e78b322f18a1206c84ae3d1846214aa42e036905e29098ee2378d3a276505f3d481da05a868a06ca42e1e784ae2c5852a1568cb64c3a9a6968893639e8fa204298a53f2ca1206c846214a9456516a42e1a8a28a29080da466ab4e5124e5312b8f520768f4614a8e520a39456516879e6218d2a34ea86e5124e533f284ae14a939e56995aa2c5879e1568cb64c3a9a696889365668e7a042a6325634e0b18181d638281da2f38a428eb8aca2a190aa3dfa42e8ed87fe98d8115382d0aa14a8e0a4e7945606984ae2a18bce1e88a5232d8a425128b96237aa29382d0aa382828e5698bb2256852e12b884614a856a0a398a239495a9382e5762bd8aca12b90aa3f2852a694a886382828e56a958e32d879e9b64fcb1a786a25694e0b0a395a5118ce3238a9905075c60611881d6076852a12b98962c5943a0a3958a9eca9e26268a12290855a05a988a32d9725075c6061188f52a1596d26268b9a6258e2661898962a1988e12b958a2f2852a38181761af9a9a3829f3e075a6360309de1181c4ae243846214a8fcaa15a7b22cc81da2f1905e0a096c65aa96ca7c38b161a8855aa698605417ca1214a94564f4943a516a7ea1a8a28a4668a4241794493f2c46212b852a80281da3d4a5762a18bce2bd8fca51593d24e7943a1e88e2a1ab8b9e0688a4232d8a5259888de5124fcb3d4a5762bd8aba2f384ae2e890fa569953656299e238a8a4233a959a56380e23f250fb2f3a5762bd8a8612b808e09d96c65af96aa38a81a62948a122439f0e596860729096b9118c462181a7b23d18e7e0af97a66884e5339f890e32d8e5288e460718181daa159e1656a99b65b2460745f8bb2181895a14a90fa5b284ae3f098b64aea9e261f8a1229086b61d898f2428ccb642852bb516828e56a517f45fa626641517f64197a69ec99ca0764607a1a8606076a8ca5b290fb0a09459181e8ca14a8f52a1595aa12baa726339b46)) (q (ReplayFast.packedGroup 6 0x1be4f131888edd032cede18880c9242cc122fe8e1e9c648eb0a4929d097e16284684467ea40cb3b7802609780ca1bec8ea8eb40cb3b7825e0b88026a158f524928bca4a4a99632d80ca4efa97647a811203085620239d3a0399279032cf522f2929232da856492802649d80ca1b2809678b9dda3c792a65e986f9097c2e2097929e3c492763dd890a4924f772888f362c388ae298802a22c802673f929a2d7913244d910e969917a5f6928247aa55a9478d3a4a492ee4a94f130978f763c492493ddc2e2097929e2888f362c388ae0099cfe4a68b5e47a811244c910e9698f6a4a4a9962938cb695a811e7b14f6b22b9cfe4a6802a009a76e4a0aa864de4f13097929e242c29247a425f45fa7fe3b79e1624286fa0974d733c78f75097cede7858bae498a99a1c1802a30485b222ba7f235c889e2238ea2097913a3da4d733b788ae7858bae498a99a2fe8c062428cd600980be4188a4e9fc88b635c825e2258ea626f4d731c18ede303842622b9e162eb9262a668bfa301890a335802602f9062293802a30485b20b8ab0235c88863c48a228a4490b3b79e164988c0e3018d5e1c1802a30485b20b888ae2fe91ba44ea7f23a8a5ce439889e225a7c60b9815235c890a47083fa352a1bd439cede46ea5ce498a7f222b913a39d8ea237e9e162eba99a06782e21a1891a4398b0e4a5889a05491c24c0cd4a6925297009856221f8116ac050e74da93193dae7f239d8f6a78582e2ac087820548d7228891c23c890e535cd31a4e38d7248d51c3491829249c50e738991c257a8b8e43987a1498cede00988eb2b288e945fd2e63b7d30249893664df8ede0a3917e4a7926a482d2962cd936145fe5e24984edf4c0926245f93664df82e23ce92362cb938247a920a4d886a21e191e29ff920a0698b1e9fc8e762cb88ae22c92463b7a77e96891ce05b8caa3ee93879b081ed4dfc2824df53834a591e94dfe5e248d536749893024d9935e2cd93624dd537b05a927d4d9d3024a593754d8c0262eb81b2994a42ea66882e04552ef2cda27945fd3024d882e245f92ed4d8d3024d8926e9ec923e263a47d4d8d4764c0517f45f947649b535795d8ea29fc52634d588ae73f9302498a9964d79ada49a938209ea7fe4a7535f0a5829a47853574c092624d7a9960b88c0e3048c062fe93624d59a8a32d937a3578f564d993854ded30249893629ff937d4d8d302498935e0b893924d68a224d8937a4a453633cf8b5e44a9036a14a7fe4d8539349893024d782e24e48f3e285950ea658a4e9ff8f568e0550f4c093764e4d262a659ada4e0a7fe2ea8e7e4a7a4d66b182e200992366158a4e038c0e27b153833048bfa3038c066a282e24e38d5e3d5936734ea3954d7c2e24bbd38a3d08a224e08b5e44a90364bb93929ff93654d1c1a6a8a52634c095b24d7926248f898e0a3926d498c2e23ce898e5438792a148d3a47391d296990ee45e95b6478934649855b734e8f3a621828e488550f491828e49c535f56c93020b8950e4d793924a888de2868f2e4bb8d3a47490ee27580e248f550f56c93020b88f3a54392924a9a85234e91ce474a5a643b917a4d191e9543d3023038c0656c8d5ea6595b609e8cb60b88026044950e49c9ece478550f32d8a1a2378f3a2e588ae2cc9cfe0a092461e8a8523898a5254355b70a0922156cd3029ec95b2498a7fe09e929156cd3029ffa7b200982e20448026030a9963d195b2478926e49280e23cea25a7b455b309e92a247a808e3ce8cb678b54770a3923d4dec28648853770a2829a47a536b62f938d4d9c28a4a853034d9a7fe4c092194d9d21a4a3827649782864d2a7b24c0535392192d5404c226404533b0a493494c0c2e228a934e22b935239e8f1e34e9f2647590ba4ce934a2d793014cec2e24d393523c78d3a39e9f26473a5a647490ee45e934697893394d1ca2a2c58cb623798b54c0d34673f93014d0c1ca09b518720a82be07291854c9c4fa04553030a4925d35cc2e23038c0600981521ff80e63528d7204583324c0531778589da4c6530f4829e1647a53037a39e9e1869e6d4b9c1b24b952ff80992fe7fa9d214bfe0261799d214b9c0264b952f30a092351a6c69a15488794bbc7923b752cb0a687a14a5c1ca009a86a045a42d499c1a69c4a5913b7ce7a34e8edd48ac8ae22d89bd0b8c2e248a93793b6c23293542e34bb929646692ca3b692660b8934222b93761b18e262c78e6637e92d64d9984a4bf52970b8934240d92f24a592564c9a8524dd52573a292554bcceda49982e209e93414bbceda49982e24d082964da52cb0b8934248a8f2e4de522b3b692660b893429ff827a4a54edb0b893423b692960a092293b6d2ca3b6936a263cb3206c898d4b2ceda9ec93693b6c2e24d08eda4bc93793b6c2e24d092ee4dd8e264b288ae73f93660b89342994a7f21e08e764bf8eda1adaa414bce7fe4bbc28a4a552cb0b88f424d052bb2ca8a8d495cbae08ea4d50b8c2e23a2a7f249552af2e8a829) (ReplayFast.packedGroup 6 0x99831a70b8e7670186862b58aba15b88660e89b5e08681ea34f95b919dc31a70b8e76701886a19d96d632383a60049b5e0db97c235298055b5dc463969b0665d467734a8e767018b722b396d5099cd2a39d9c062dc8ace0999c362219c5a19d96d7283a61e394cd8671146770999c3619d8d3e05446770999c363b1831a6138aba221a5767168f2a277426734a831a2de8b762b587821d6826619d87be5b88e767018b722b389ce283467734f96d50c6ce767018b7a2dd8b722b38ad22b584caa2d84c61308a0e6e19c3609c875a0c682525ce8e525d2431b39d9c0613084c670d9b860948e767018a662de8b76130875a29a9c2e70d870a70985b20c7831a19d85622b584c609c8ace2dc84ca28397c65a396ba0dc95b61989c455f1c6761588ad639d9c061318b7a13082726e184ca7138ad22dda8b62719c42394969e0dc836e7119c826d74e5339d9c061328d3a713467770b8e7670184c270d884a2de8b762b584c609c9b862b38b721328a0e7138ad2a2d82525d48d3a5d8461770d884a1a18ad22b59c2619d870a1859a3d000db5e00d9c1e0d891b21a182b60fc8002712aa561128fea3948f8a0128099000ce767018c8e00d91b226e8c4270f8c3e0b38fea3e29bb60004e530d886860ad82c23f98fde41b903a1b3855e184845a394566300d91b20d882c23fa8f8a39d9c0636395ce713901e6e155cf013812202746070a5828a18196a539dce7646cc5de70b4e7739d861a7098a6618495cd39ddc2e46c8fe641b833e2978a6a2198e761b39bb20748199596ccfa9404e772198e7546cc33e46c8c3e30c9c3e26e9c4946cd1b20b1804670f89ba57ad5b670b55d3015849a0bc55cf29a85a9572ca6229aaa1d571d5b66fd84426f055b7114843a71255b32aea91d55de2964008f9e03c556f2fb8bf2358550f2978b89451c02604349f32e98ace27c8b89278d14654389e27b885ee7d552ff4bf9d22809556b008810d4bfe1de4bf551b3118e1d543d14627885de1799ef551dc0360b0a6aa02854730288a36026527b2e9ab0e3208b8a9058efe358473f1d0873d43dc3a243d51fb03291fa49e92eb29092e33d18bcd49ec0ca47e88b222d8c0e3018d6229089fd494c92e78651fb4ba91fa4b882920a1925249e93bf054a6514b8d2ea47e829a4b8503340c92e214d921940cc53215691f9232c92e232477f1df82d11ddc6d21dd861240c532727b80724c953933a5aa6d4e1c47e51c538300eab3d4dfcf369f2531b3ce9319453c0464534eeb13f8ee94dec0aeaa0536b3c895e94d9cc2e95c4e0f1758e0d05fcc3205f53633cbaaf14acca6a4ac525730f9255103c4361034ddf0db8ddd4d3c8824ef53370eba7154ccc4ea96d528322d92814cae84a032532376180c9029cf1e029531b1b095754c4cf1ea1f52f73cea5194bbce2696252e73cdaa614accad6a2952af3cea9c14a5cb02aa15283a3880c949bd56a55b52631ea9c65495c046233520b32383b2647a67d470c6e622351bb0c7867d453cc3e69d82c943dc06643d501f13ea1ad3ddcc328e6440f11980d21034eeb3beab610dfc48a127a13d0d2c37e3baab060d2835a7f5437f0df9a2a0d8837282d437f7de9f760df9f853bac33a0d192b13b7cbae2e28ad60994edb30ca09135bc4ee35b4e7707886cd267cbf698a498f356aae9067c82e356810a267aaea3baa731032c0ca067898e0a292f1263c0ca06786221bee7ce4d240cb4ab80c90b8cac646840cb0678622032931e0678282484419f3b6a7f239f8ede26380ca453925a1be931e1b18eda9fc8e762c782e222b88b24cd8f263dd8aca06781ca4c4a77e1e7901e05b8d3a96891ce6218caa3ee93864c84f773b680ca3dd914e4cb8ede263925a1be931e1b193363c9a7f239da3b61e0a83a473910e22b8b1e3898e6637e92d64ca984a4bd46fb3b680ca3dd914e1be932d453d2563b6498f3b692563b68f76032932e9ec898d43ad0ea473865d3ddceda3dd92e6453517f38a81a6441514f49580ca49682924844f773b680ca495931e46e80ca3b692563b782e206ca65290b87820368f764c899ba9ff93353ddd20a3b64f6b4538aee8ea4edb3da82e24708c0e3b79a8603292863018eda4a98d5e34e917d3dac2e24708ede03292864988eda6a1929e28888ae73f929a2d79132443912a40d90e22c392a61978f764a48f6a49d5263032928608c82e2470929e2888ede6a18c062fe924a4988eda4a98f5634e8e8aa0a926e1f8927e1d586be9ab9cae4a6888a19086e2a578cd649da4e26ea526fa0a924a08c802a00992821ab9cae220a96a966ab72a57526330380ca4a18c063b68d5d470c0ca4ab92853b8cd3a3cb8ee146ec296496517f749a829439c37e0dc9d51418cd3a38c8ed53c4ccbe95a4edb3a58baa3b64edf03293324ab8ede49b923e0a493893b7d23e3b792a20a086224d34edf0329332009951a3e88115032c0ca48f80ca3b7938a3c492a20a4917e49b4edf0328ede3c492a21bec026)))) (q (q (q (ReplayFast.packedGroup 6 0x6afa27131bc486125a0e130eca6aa5b4c238de80c9269ca42265a6a1218c57a894484f205a6f91ddc4e6106470b5fc98261f3968d1b7dbda0da9cbd186c6d20d8d06e3ff434b0f8834a50041e719384f28d040a332684f60cc400370b8b7a2dd8a6629a83621d6875e16a863e1f880a270780026f0a4ae71286de0289c1e70a88622978a6a6d786160669bb207985e257746172b58aba08643632998a6a16b83620009bc22b48ad6185867a1dd839b0e6a4b5185c0026f0a4ae71280a21859c1d0d8ca6629a85ae7099c2e0009bc22978362173a08e71543632998a6a16b9c260009bc292b9c4a0289c1e0d89c2a185c616160c3c692d43631c29b5e0009bc20289c1e0de836292d85810d8dc2e0289c1e0009bc292b9c4a11387760e69c0618683611ddc0a270780026f0a4ae1859c491c2c0a270780026f0a4ae71286df9ac86173699c45160dc4602180026f08ace2ae8c6270f898224b97dd0d8c5b661840a30009bc292183620009bc271585820cd838e0ed83be7019c2a7118c22395a41e7118c726d780522b38aba70f898200e892e331915a457a4ea3e282fe0288692683458300082d66f04363000960a6f042b72de8245099cfea976a511000c00270a8266160839e70183d271186de6d782b630e8036185870a0b38fda93a9122116836215a470b17e9c2d1b7c362099800270a86770f38571185c336160c36215c826511ec1fa06643630ad8dfa099800270a8b762228eb50addc560ad8c520c6ca662978e1d0add5ea0ad42c32998a5e54642b771582660009c2a14a9c5a2229c4a30c8a662978e1e3118c5a0759c460ad9c3e0119c46099800270a852a716888a0768ace2ae94028e683ce0e78fea6d789827018f8a24b8052636829602842b70009c2a2de83360dd87026009b5d099dc1e0999c460da9c2e1118a5e0009c2a500808a21b81d9099dc2e111852a716800270a8a662978266701833a50083da0229b5e07680362139c360ad9c4e11daa363fd8fde8e689a63068e1e71542b73be81d63d5426770b84460009c2a2de8b760eb94020d99b5e99f864e1909c361d69c26171870a619400339d9c0646c9c2e0999c1e21884460d882b60b08fe63f7906e40e831a157845a1609b8611e9c3607694024829b5e07a8001160cc8e70b9c1e218989e93d86120ec86ce07a9b5d0c6dc1e0c69b8604d95ca6d7431b04881326d79c420b1c0660ec9c810b0c266707836270b844646c82c20b1831a30c9c490adc2667079c460ad8da671242b70999c1e0d891b270b84467118c2a0b18fde40e886239d9c060ad9b5e5729b8604a855e3638dba116847a7139c5a70d8c9a596431b01183190addc460999c1e70b84461a182b602183f2598892e0c6c9ba70f426746c8e767018a6629882667138c9a43d9b5e00d836e16088460c68cfa3058c1a3108c520b39c467158fe6395906e07a86dd0c6c5822118e76701826671390f66d7836e00d831a70b91b256d82c23f9906e18583a619da6b9185ce76701826671390f66d780360db858270b95b646c82c23f9a4fa420906e21186162998a6a7118c6e70f8d327158e5638387767094d332978aba26c8fd22354c6f39d9c060999c4e43d9b5e00d91b20db9c2e56d82c23faa5da712892e4d99c424c99b86013811e5a64beb047809d185ce7670182667138c9a0c68b76185886b3ae884b33e8d65185ce76701826671390f66d7836e00d8c9a0c69c2e46c8b7a2dd8a6629a8d6a3598efa33e9c361d695b621282c23f9906e3d2861616c86771848869099c266160c31a15a426716082660928e76701888670d82522739b85160c26634a831a39d9c061a18b722b38ad62ae9c5a2fa8eca70d867616083a6987920a6e18a0e6d7821a0db81ea5594beb1608d2a39d9c062dc8ace0e9a61e2838d35160ce52716426734a8e767018b722b38582283a61e7118c6e34a8582099831a2dd8ad22fa8f1622185692face76701831a2b38b72283a61e71183722fa83a215a9b5e1a18b7a2dd8b722b58aba221821a3b781ea5574beb2de8b762b4a34215b88864118f165a74583099831a2fa904a6d7836e34c904a6d7836e0998bea34d8d2a0c68e767018b762b48f162218582711a6ba9b1967a350968d160d04a6d7836e00d82660c69c2e46c82a630a92b63f68866160504b0998bea34d8d2a0c69c2e39d9c062dd8ad2004a65a3239c460dc8d323c5a6c622188665a14d3734a831a39d9c062dd8ad27168f0634d80123239c460dc8e5a60d4d3734a8b762b48f060c69b5e0db8d336098d425f44beb39d9c060e99c462fa8c6f3619c592face7670183a6711833646c83a26d780364ad8fda30a826634a831a70b86860a98b7a2dd8b722b48ad62ae821a21981ea16088863c58ede557458331b8d2a2dd8a6629a8ad24128f1634d996e4b796da34c8bea20aab5664c85b2160994d34dcd2a2b48b763c58a6629a8d36350933e5d48bea20aab5669685b26a885831609c2521ac1ea1b34267) (ReplayFast.packedGroup 6 0x655c7924f859538afa04a2a8836e43d9e0120ce82e8cf972a20c594f8fc8ebea568401652c99a922aaba604463318c8019183c2ba1ae860d46ece4646e594780f85ba89d593f120a10d43ec0de43e593b34f8d3a65b5937265ab152c6ce2634e99362378b1964dce262e68cb643a88de9c159331ff8fb60429a71051c0da051592f22088868764863391886164ace1aa8b5927389a75a93b97d9647e1668ba84828365073395a1f9153d0724664523153947a14b85225094f7b1c0901e19f49a755b89a53b8c79e3b8465f2868cb6197469b3ce97da3de8699646c6a2970a9b5419c5324d887a696e4dcf2c888ae032932244e8eae419465f34e8dce45c90e240d865d053c28254f40ab39e80a9010c042053590b642a9d5232cc2623242e33d182e1335c036335536700e93650c8c0720c855631359561204cb36ad6423f204823d645c232ab05887032a41160ecf1e6214c372e9983902ac7b602a414f30d814d45fcb1e45f52fb03492f9643c176a85590b1a886b6521535390793515deead25ba80e65de484f5dd884d352cf2e54b467335286715fdcba6391a9d13a4c8b222d97f50bace920ba58f31568532520494b25280c5073c1ce0c4867941ed07a4694a9b2978a99213c23a21358ef37d907910ac42a3b258e328080c9153c54e14b97c9637e31280d834683558d31e98f2e14c8ab21a2a5b962dc4da0f758a7290a5f1627c106a845867042a7ed613c822ad250734159072613562f8f785a9263c82e2639626032962d263c82e263810a2bb826d618ce7e3c5518f7a0918e843507b35680ca41e58530db9fc9613c62e117871d612dab26ae9ab22869ac91e5c79671c4097286809560dcaba5ed4673039867146dc23a2e88f4620791b68fd8ac62b48e3e419a52d4d1e4ea4484fcf042a3fd2e5cb9638a86ae32d8a1a8a288de46693464388fcd60cca3643aa5a62c7808e99858270cea035604cb7e2e087553b9c22639e87c23b958078ac844a80357ff28da94517fc5e217fa7255fdca0e03250a3022a9392d4c2861e84b1b2d48b192d3ca1a4284b1b2d3a6d5025cb1a0258f1127cc07627c8115250c94249557f30d1a0c15f9de0281283768cc57df84e84867a457d31a997d25f74f335f98f3e3cc99ad5f9d9aa3c999a549bd26e8ec57df603980a3c898115f4cf3e3c998315d0d75a881842e85c573b7b585fe7f8425f097974210e97395d0d74280d57c72fd99dd5f0e4ae5eae4863b0575b10e844617d9f015d2e16e11f9e755d0c25e10c9fd15cee16210ba1f527fe90e27fa9ba88249ff84d84327f948e722c88b627f80c9100c402239973a10c844e7ec573b7f684427e448e710088e6114a1215cacfb2a568eb95bcc736abe8eb95b9cc3e7d156e35b8a00e84e842e87656e35b8a10a1119f995b8c43a10c9fc55b6ce823858eb5423cf66423568f5a3a9125b987be5e356d711ca0995a6c00273a84966e7568fa44974158be67258b567f2ca96610c1c1ba462830659ee98219f815e9815663907a48644e565b33ea5e9337d70633756230dea01d583c3fa1ef9f0957ad72210955bb3548e3e46942e30b8a5753a3e6e624f4de33a38de23c555b73cd97a9559ca8694d819935ccd721a95557300a55551dc74e97987594cfcb0e9c24217085982e3ca903e60d421740f8d7106dc1b608552df4b7836e0de9fd54b7e1e20d9a01949ed7e65fd97fe5a54ee727f8a0234a80da8f98ee5482cb4669251b31bb967e082515f054a64d456da4e5ca87865d150835559082456829209d9759456d5560a39081107e8de9cf841d29fce0692a97a229f45d7175915a87485ba7f8515b17b85c27f045d787a9fc6175a1c5420d556420829609e93f5420d4ee412c27e4f94eff13b805e27b8115164c09a164a449335cc2a0dda399312cbaa2e98d69257d15a41247eb13387ea27b811a0548569251cc4a25147eb1fa8fd1251c94633447eb05484ce32087ea3128cd604689f6334895e0f5888621f91faa3689ba5cfa83e49e4eb309d95ad21ac06e94c47eb42087ea21a8bba3ac486b21a89f626f4eb31fa84ce3f4815255a887e3ac908221a89fa2e98c8233e866235883be0f58efe1fe87ee25e8aba96a82421689eea3cd99251facfd2221815221f8eb224390822ec8c8213387ea8b4a3224579ffa198a19e0efa07210eab21457e38a987a0f692fa98681c810e78984520cf85de01281ea51d47eb21a89f626f84ce4208fd2054956a2218eb221a89fa2e98c8233e866235883be0f58efe1fe87ee25e8aba96a82421689efa1fa515b3cd8f4265d4eb31338c823348bf23588efe9518eb1420c4ce3f488862f389dd412d9723ce99a53f4c4ce15a486b320a6e21338d6a3bf88692cec0ca3598b3a3574ecb10085291c5dde676587167714e933a38e9241e9621394da9239496f139dc9e292092fd383e2f6383a281394c7b21ee9909383c71685d4d438a0a82687248630c5867d1a4c6922184d371e1a2f534cc57a5834cc7)) (q (ReplayFast.packedGroup 6 0x406d77690b42735dd82713fad80a0a19685117cfea79d845e7994fef13f88993fac4665b5413f13a889904cc13e77b813274c4f930f88c9aad04f772b48b763c14f736b79b113bfc826a484b572d5889d3b6d42a50b8f225094d377b79b11347e5362f280cd335ccd63874cdb01b8111335ca866c44c7b04d972530ce4e23b0446b5d2846a1199eb52f8cfe25104b3b112a325195c0661954aff2bf9d5a0e0a0392bfc36a0d99df12adc4da4cd4aab41383660ce9d7d2a8c1428c5496b0ea889d254c47687549173c18c9e0cc4893137aa0d04fc13e0489ea905fcc8e05f4627262a959102e2761749f510b4c0d60b4a1fe35ea2010b4cdae365a33505fd9e669141731fd8891035c17205f8c5603583360b740d7035817205f997a78089ba92fa4e68c3a3320e383b66588c2600e9a36839a2be42ba5da42f805231c902905fc17e035817281282d20cd840a78090f68398346a18a331102e04a33e80860d097e62aaa0e6320a61e8ff98c10b4c17205f80d61899e0210282d285d90f6839a04a26b89527af896a8cc8c7224590f291a496b33e8c4232083d615c8cda159a8de2808d5d254e04a26ea30e30f80467369ce2135a98645d8566785822a0f583ce3dfa5aa8cc949a2258916201a5da5558fea6cf82ce3aa9d35189e04a05c8626839840a8c8805200d89ba8c38c3e24888c642f8f8e04e809d0b4c2d205c4627812803605f817233e80d61328c9a2128d62265840a7ff832a0cc83a60e784068cca2be245a5da3fa92b637785ea16ea34a7d6916a8a0440b26d817305f80d68cf81728cc840a81286265829e01189c40a8128626839997275ea17626ca30e37a84867af894313589ee558ab6215a811607197bd189c4ca0e38565102dd7a85d843e1029e0243da0e60d190f68398c7275ea17610f8cf29589ebe135805e04589ee65c440b3358fea9769a368c38da226ca32105cc17e035840a8398c828cfa4be8129d7a85d8cf210f86260cd99520d09e022509ebe01580d244f901a05c914a8c341730118171250c4d6017a8927208116258a3ed189e4be8129d7a85d843e30c8c821899ebe2f88fda3b682ca780a30e0f59149189e4be81286268c889528af894278083d6500494300da0923fa8f8a25049530f49401250c05224ac13a8934627135a4be8128c8226c89ee8c38d664538bf26ed440b05f80d613283a6159417f8d1817e18980d692f8409189c6268cc491730a89b626ea3228c3804665d440b8d1840a8cc817e189c9b6362a321102e04a05fa3460358c4298ea0e6102ab1226d89ba8c8a30e2459e0233683d697c84721598aa22ab9ebe2718bce189491730f80460d08052248ab2687548333ec862b3a2823296a46276078a3a507447315985722ab887e144440b05f82d37369ce2102417342da48e0a988a230f925600782d229b814a05c847a7d6440b33a8fb105fe3468cf80d605fa4be660417f81288328d1a33e660817e92f80d505fe33e8d180d605f9e021028d7e8c8440b0f5a96105fe04a30ca346035840a85d817e839ab12014834231d92c60be417f9879ebe98890223dc817d102cc320359cda738840a839834282494023f683d293aa2be9129192116a2f6103eae21cf8419102c0d60e984b2500841a9ae836e8af864e190a79d035c4728c880d625aa331035c40e11ca322882999e812840a1898cfa7369ce23108c8203589fe94e89ae3ec873e3a28b3a3ada3fe8f540d7035840a189a20a18aa0e60ce8c8226ea30e453890ea6c462b3208c4233e83b24218012407a3fe1964627254847326d840b663840a103e6b2035440b8cfa20a662a33e88280d626ca30e664a04a011a33e882844a32a82c6839833a3dd914e2508fda2bfa4ea360a346103840a85d440f28480867359cde3bf9ebe11c8056ac299660bc8c7a24f90ce441862a189a2f64cca281035c40e92b80d5196c4f62ce440f8cf80d6882a54e664440b33c8c2e3fb8f7234740d778080d6882a04a0d9803626d89ba8c8a30e04f8c3e248914e23189fe42f8f8e573809e7af8052445a0e5035e20a8cf998a882a33e8128c321129e0200d83663dd8d828d18fde40e8fea9768fda3e4a4b293a9cd67378a1226ca30e2319256243892a2458a6e1029ebe048804e103a176196a47a839845a13aab0a0bc855e8bd8c7a18a879a2ad80ee03e90ee03589c9102e04a882844a780836650080363dd8fda92ca4ea94e89ee4c9a176293a0e60f78cf22ec8052117808a102895a0bc81da13f8d35254e322254a209667cdbe8cc496b36fa209254cd9a8d146572d580c6254896a195599b0cd82d5665e82e5ca5993369a331663e33e8cc8da6882598b36ca321660cd768cc597f35da34565ecc56a13597724788c52aade0281297e60d08c422aaa0e565ccda28c855d318795d165bc61e99559630ee83be65850dba3590d9659cc7e01682f9658eab28cc4c3739f8c351ebdae66a587ae66a595f4e880ea4ee595b4fa8cb64fe40170058b89) (ReplayFast.packedGroup 6 0x117c45e124a65e445853625cd74a5b5445f6c4849214187fe1f9845e633897202286ee24696da169a7a62c18d423c78f3615e9a9525cdb122278493124807e15a8c3225c89ae26daade4404973124807e15a8c3226d89ba934845e0cd887e2aa897130cc49201f8c3226da65e239998a2ee96d604e90b63dba986017986a3df8fe20304c331248c329974aab30c8ec925ccc3290aa0d680da1628c69eaa8bea2aa31d8cf68a5805603488a20118c3e3fd9f4693391123d785ba1048dd6052a26e1c185ad124c492133a4d211785626c4495736d8d928ca450b37aa311124c51211785626c4882e1589b1201f91a22bb8ac639f8f762ea856296a8242a5e908111cc3d625ea9b1117c95611c918e01f850a25c845e124911625c8aaa201810e0468076a9e4aab14d8ed9282dbda71a842e000450b4638472255850614280da116815220087f21f98eda1a9927a0a18f225a749735f28f365f3495711c918e085c21635c447311c87fa0d4918e01f8b5625583521fe9b66198a96225c8c8a2aa95ca6e59c6a7338a0a4e149579a59c8225549731988ce225c97053b2ceca22557ab3cdaaad5d2cf2a3cd952d11cc07e159918ea37856626d95ee11c8aae66b8bba5b5812e7999e4e0cf9e915b5da4254955ef5f98d92658495714285061ffa696a24a92a04489565dc8b82600889d463c17e15c8d360d4516f117895d445e0b2843848a8804aab87d982683543530d4a0b26c8a1f91fec7fa2aaa0b1081d6d6799417f05f8f3a3d0982d07dc06607d86e6081a9a111ac46a4634f730198f7202f4aff2bf9fca76c837687e4cd70eb889d04cc1323359db13dcc6e69964dab390832535ecaeea9d4d07234a465340c3da2274cdb68c86ae57b4c7b31e98a1335ccd687d4c7b31e811e7a04beb04ea3152f5c06245b445f1179a1d1fecaaa2f59fc9085c216200856505fd80a3cd980d04fe90a293407f5ea80d604f87fa01f84b275e85660e98c1d01fc13e03587fa340852a05f90f61328cda573856601f91160cd83a626c804e44f974a00e892e68d90be3e38be905fc0d604f87fa307a61e3a4817d340c57215a83a61328c1d336c9ce785a57d321cde69158245307c32a8c98d7a8ca47fb04f87fa1598336035852a66583ca3ae8e863a08ec26b78f72321913e3078c726638d8636789b280fa16a8cd974a55bab62011911691a8ff642c9b162334c8704f87fa1598eba3a18b6a2dd99963a0a83e3b09ade3dc80d614a83d667995ce341998e36a8d028f5a9966318c861498aca336824536ad11630c811e6674d0732099a5340ca3e33280ca96c4cdb985a9911fecf7204f8562035852a66583ca1fe913e3618d9e80fa3360d184d208547fb04f80d63dc9ade3ae8e8666385622da8b76665852a6799ab6338a356a58a476321aaaa25395ce65d97763b68cda664432b3618d9e8cd407f65c8daa98783a63418c9a407a66e0ca87fa390807e3c28b7e3409b4166bdf6a8aa59ab98d80bd669dade3ae8d023584d073208d6a358956e341a67693f59a384ea2b210fa00d5f9d7e677b599f51f8f3651e59930479115663d97236a8c826ad8562358598b835a162122a319149c526982598317ba31d65ed97a689a0c165ed97a0d0a256803597b756833e77459776588d7a80fa0de0d09df5658e0e2810834277e4dab6588daa36da32565cd9728c68d7a8c559733648daa8cd4f733dc80d5658e316367a311654c9967ff50b776590b677e514f2eb9081413d04e453a2ae0cfa039630c98e42057e780d834283557df810843e85b57bf01c81155d2c8f28c0549b5d2a2fe24c9de9123c48e526574b247892277c57275f7a0c15b5deae0d19e4d307cc1e30aa03d44fd13e8c956878c4a0360dd9ded123c48e799848279d448f126848e82655cf7569df610f9d9516fd5627fb85be7b8556316e85ea7c7549b7a8a0ce121a159453d14e413442b10aa31550ad42a80e9d5a0e1a00d50ad42a0db837277c542b8ab837677453378caa1661259ead4ccc11e04b80094b1e15a80b843e8bb514f0d68346803514b2b1ab650f2c3ca837513f80e843e85951177ac90f3793843e79d50b71229d7d124d0b6124a0e2120a16d42de15a8bc848a83350872cd9081413e0da7df8372830449312784928264ecb2ee89dd31be0d675f81267994c3330ca0e282684967994c3330c8c6e1229eb530ce16e1289e7523ce03210fa15d10ae16210fa0350f2df7e10fa0990b4c4ea0ba413f23c80d60b4813e30c813e3ae8e823b09ade87f83ca367a1f904fcf723b2813e10a4bd70d09db12a5cbd68f58a9536bc13a76c442ba0b8429335c1267a0442b3b28d0a10a48f30b480d63358c323b09ade3ae8e823358dae0f2cc5e3408c820f183ca9ed8d5e8f588ae23c889e6c44cd733599e636b4cd7a0b8eca3ae8d0210a84ea3a09ade3b0889a3354353413833a0d4a039413df7e0daa0d93cccf329d7502b89ba0361749f4936bcdae36ea325408dad25d445272eb8525))) (ReplayFast.packedGroup 6 0x35c93291340a300480d501fc3621b3401306080a201f8012131856901fc0120288182131856600480a206084c601c839e01f810e1fd889501fc0a2060801201f84c601ca57e0cc8ca2a9e97bd028c18204c801240780a21249b1222781e62264133060801202881320ea889e01c9b1239f8172a6141330288182004807204381326c48e7e05cc2be05f413306080a200480722aa810e05c86e20cc8ca2045807eab78132a9e417305ca98d05fe57e2454163526850904cccfa4aa40a3004818213e84f213d818200484f2226401306080a200483a20588565004c182028816201f81320048c9a124817e3dc889d05fc25a3cc4133058807e04c8272028896a060413302881820ea83960ec816201f8cfa3268f9235897a610191861fa895e1dc817e14a85365b89e828438e5a03783fa5d140a305880a21598131028c162060807e04c83a60288e9226d81f64688c9e27741f71dc847299740a3028856904cc13207d8c7a1fa4133058807e1dc846a04c999d07dc16201f8182028ccfa3268d6635897a640f80a226d995105fc35287e416305f865a060817e1328e92130886a1588206060a8ea9d08b3601f89ba26d89762b38ada328816207da3d241f97b9081c17e1588182132886a01fa4e608589b619a417f081830e01f9b12939817d0c3c20621a818201fa8de35c8956019a4e602f8986a3a8b562cd830e07da762a68430f1b79c69081c1820c3807e2329b120818e9246889df38da3d1081db1239f8cfa8f68205232c18225a807e232a8de31b49877309c6e0da9bdd255e4e62bf486b21a807e199818121ac86a06083b20e9807e232c1321fa486b06083a6335466b2559685196c18213284c213de4d26c4417f2ea8182a378e7e19a84f63dd8efe468817e34d8ac62bf8066a6844f739fa8de060807e33e84f60818f0a679817e390a69e2bf449336a91a111cd3362558d868c644676bf8f226be441f00e88c90d4deae119a16509cc95e096c77211a42073268d5a1964183060841e01fa4e646341831078272096917601f8272081841e09689b639f8baa33e81820f589ba15a84d23c28ac62bb8ad22b989763ad8c5296a9ad6090a97a030418301f8272081841e09689b675e8e7e33e89ba15a845a3568d5213487ea3c28ac62b98e4211c89863ad8c52060874e0d4984a36d8cc5096c27230c825a3208491096c20639f8baa01fa4ae14a89de1dc8a0a96a825a0f989fa08aa985096c2062ea8e7e01f852a09c8cfa107a4ae2778772282a5aa35989faa6c895e1fa853682ca10e120a1ee3c0886a096908697f49df01f852a34982720818e7e92b8baa35682d2282a5aa2ed83e6277805e61549df01f8272107820692b8bb634982d227785012edc07e0818baa39f852a09c8cfa92b8d260b48a0a96a8d5a2ed84fe3c29ad66154bb7081807e09c841e34982d2140882e420a9b21fa80ba04c42d335680ca0b449fb107916d277c3e20f98d5a20b908202b81fa6218245212c22e2e247eb1fa8f36ab647eb53b8f3a549441f10789fa159841e01f820640fa73e459887eab789fa3468aaa1fa83eaa6189b64a0884a5c9ab52396a7a602b8be1212c87e0fa999e27782922ed828602e95391fac41e14a807e081903e9cf916609c8f0221faade27e8baa0f58c82212a9b226da3fe04387ea21aa3a2965a6362c18fca9e983fa3cd9d96858813a4f04bb7145999e27782862ed96ea4b996dd107c41e30c807e3128271107cc32081807e09c8cfa39faade9cf97a6107852a3ad8aaa097889e1bb891a9608b062eea802370a59d312e8621244c3326d807d27ee8de081413326d8131081c20601f827233e9b1230c8c963408c4a5968d6a35889fa3018c9222786ee022a4ae29783e601780c22c98525340cc9630c9b123fb8271325cc32325807e26d8491325cc9630c9b123408205325cc3231bcc7a25c4c336c4820609c856255b82e609c82066c4856201f8d6a33e8d623258c32301955655b8c6e0f3805ea61802e3df815ea338e1e4bf8d439fe9a3a3ca9a3131bc2720819b12158807e5968d6a9978cfa3588c9630cab627fe83ea21f991e36da0d685884828b94c33265a805142e31277b892e8be44931248dc236da1f9124e1f636ea3110d4c9ba26da2fa77b850a31b420701f8272a188d72081a4e60d4420735ca86225c8566135a4e6081812e26d98dd117c262420445722c88b6638427309c807e117a4d211584e61dc445709c807e3a4849109cc27230c8aaa01f845e6c484561588771115c07e09c89b635c8956637427301fa4ae01f845e09ca8326c442736c48d4201f845e7fe8e9201f852a7fe85160fd8d1a3ec9c1a115902608c900a09c83d6145808632a8d7222586860e2a59a0ae81fa9fea799350db123648d4201f4d9301f845e6c4877226d856257b8d71350e8321174c3330ca202361a1f930ccd9636ea3292aae4ae01f48e759b9669117c07e92b845e01f89b623984934688d22349a4c5)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,55399466),(4,34418524732),(5,4511883238773978291),(16,4121320170991637),(31,5316503284382453784),(37,22550610727449),(40,67223612),(41,1173551656132973195312),(42,2310315555570870810),(50,105667),(53,3609645979443438089),(56,2143574310778700578321),(79,8389301823937671),(81,9579986843345416),(83,5569584888295441),(84,25954172462),(86,3897948927671743126),(88,8177094318133820),(90,41759284),(103,17551295594138),(107,50934423),(109,13837351069831),(111,41756302),(112,2263949553399188514470),(115,8668024526164615),(117,115244),(141,15350261963839),(143,4600510263389410473),(149,19661703626254),(151,7330466882428973),(153,39356500501),(173,108180),(176,64344787),(177,31327604361),(180,9024754859204267),(184,66968801),(186,9024753373904047),(193,3429292679001625241),(198,64342227),(200,13150294198927),(201,9024747194634407),(202,16386944717372),(210,8175442374248492),(216,160551),(223,3429221338489839143),(230,61165221),(242,4257390820953446950),(256,16241463478317),(258,4257671051463387685),(259,15283959717035),(263,22279225379337),(266,4258728101975980077),(277,54625934),(279,7894514196884622),(280,34122526252),(281,4582707307305275456),(286,14593398482057),(291,6696735325321263),(299,1182883750148397366328),(328,7893279110627889),(329,2272956331817467206799),(330,66092),(336,7892238646667281),(339,1780905096051785449628207),(352,61174437),(356,524607676662008246438916),(367,6274108105978421),(373,4401999416510147120),(383,3470298205608748542485),(385,13036185644),(387,2842982415088374534676),(389,28368253576),(390,5318474090658949160),(393,17279518606507),(394,31867905211),(396,305056499015515592621173058601),(398,8952241012638260),(405,4006599574488698505),(407,4512343262007856),(412,11760318273576465),(413,25818391177),(420,3320916275078392345),(422,2182842919494381097),(425,44101672),(437,5626939329051906072),(446,15419385610271),(450,2346453878575885483560),(452,1210570648134345729793577),(453,3429010235613804040),(456,8668230683808409),(463,7825388855981739),(477,25684432527),(479,1803695849640839684),(485,3807735219564077103),(488,55617552),(491,2346778279450777272383),(506,30115168784),(510,6203878968162345),(515,25146769049),(516,2273154701307704062614),(524,31867905195),(530,17209720673427),(531,13356723158674),(536,8140671397221014),(548,22995090575),(558,17209720677018),(569,8952244108312600),(570,7894720860140049),(572,3536814735755343917),(578,34281195201),(586,4758655063023684612),(589,30244625452),(590,7332188366910098),(592,32132915855),(593,4439755827360402070),(594,13701660873350),(596,10351839843208710),(598,23379074092),(604,34150089232),(611,66936479),(612,55918233),(615,63820456),(617,2347050257607083004078),(627,23800396943),(630,4512334934207001),(632,16792291452981),(636,17206624203919),(639,9019316742717485),(649,9024755789030063),(668,7613593006715540),(671,605581066624873174952468),(677,16042564094100),(678,2272956332021605544073),(679,5857215542374697988),(680,8317819975393809),(683,12186879598217),(685,16037322249895),(710,1995009075275844591177),(718,4259567977453869605),(723,605580363534190261334063),(724,28479629343),(741,2310107888001248793),(757,8670640303837831),(760,50934406),(761,1182881740580842401325),(762,8317819975377417),(775,16386971730492),(776,100027),(781,4601074728260419215),(782,55407795),(787,7613663605246600),(794,7894105623389712),(798,12113722505233),(801,64317076),(822,7891757608234548),(823,2153160793249573589142),(826,34418042043),(833,31333132997),(837,17211874989738),(839,34418806921),(844,3283976807553197592),(848,34150089268),(850,17472092668432),(859,32126883471),(862,16996028190855),(875,6201806223859729),(881,6633810580965728329),(883,59091651),(884,2309649599555723305),(887,20081805642249),(888,17556413734078),(890,7224818159113),(891,16386971770940),(898,4512340042358286),(899,4618383304041723963),(904,2181821884297139231),(910,8562884265209494),(915,4476740125354527),(916,6415534132065844),(920,2292090394426239514),(922,26088922783),(925,8601641915861045),(931,124174238938622361375354619674268168),(940,6132533095317009),(951,17207031053978),(952,13449173369913911),(953,984165112332262958710294),(954,17693038444175),(963,4620001234596689965),(964,5911824444034404872),(982,7009926146103710212),(984,6767926818668601),(986,34288006815),(987,27694538377),(990,1163910006164883784150159),(1000,25144671897),(1005,14250881662618),(1007,14818745019035174),(1011,27835850399),(1012,25819964047),(1018,4041992231660310545),(1028,2784589848002070),(1030,50937486),(1032,2346454231656556953663),(1034,3753268998083475509),(1035,32805062809),(1036,26222877745),(1042,6766270154289680),(1043,8175441031493673),(1047,7335878853892539431),(1048,13449243308629559),(1049,2310319542107140143),(1052,4185541234463371824),(1054,8988952414484143),(1056,30115183768),(1059,163623),(1064,14594482986665),(1066,28479629337),(1078,7050088977302073),(1081,3176313734648058376),(1082,28879257640521),(1084,3068227756445686286),(1085,32124522121),(1086,4582917176167244303),(1088,8388201365978255),(1094,171823),(1103,4259572526912403501),(1105,26218151055),(1106,17001680832648),(1107,30123327640),(1109,17281662946454),(1110,6556821391180351),(1111,13284240077358),(1117,32128459407),(1119,7444210364093853209),(1125,27017947271),(1129,17556546614959),(1132,6839053767223442),(1133,17553714666655),(1134,8140671397224086),(1136,13288408440985),(1150,51207214),(1154,1182883714623385940024),(1162,61972675),(1163,49901215),(1172,2180467588098120782405),(1173,43508599333),(1176,6768205724679711),(1177,605635974511324186832409),(1179,13218611277881),(1189,13238136261078581),(1195,25854794039849),(1196,14524822417062),(1197,10281059184822788),(1198,28639834772),(1200,14869359047304),(1201,4258094783273662509),(1202,28479629377),(1206,5315868105148994566),(1207,4185826495331062281),(1208,66962128),(1210,66962127),(1211,3811562970972377611286),(1212,15419360444959),(1213,2183618352487098921),(1214,1838984329988415503),(1215,16792295131189),(1216,605636480077905614630959),(1218,1182775521371123388984),(1219,13426216156176),(1220,2292091427907734587),(1221,542521411631118266965715481),(1222,4265289222486057),(1224,61981379),(1225,32132910735),(1226,34142510222),(1228,14317174923791),(1230,7894725432455697),(1231,6777925769843994165),(1232,25549422222),(1233,26745981390345),(1235,15487836451497),(1236,59091621),(1237,16866527512223),(1239,26212352577),(1240,26267916730927),(1241,22279761463817),(1242,4476743352096318),(1245,26213925441),(1246,6978554304994439),(1247,4263986234413588),(1248,3699106088230921),(1252,9024753373902511),(1263,25945780782),(1276,32124526239),(1288,17211737089183),(1290,8175440755718185),(1299,34284602009),(1308,4758653892645096452),(1309,6697905711297682),(1325,8808967501069978),(1332,13288005787801),(1338,14594482204312),(1343,81429),(1347,17209721459866),(1350,32946901716),(1351,16248989605436),(1352,16656067552917),(1368,6272996782402085),(1369,34418797202),(1370,23395378831),(1371,34154072750),(1373,524902932689793821971462),(1388,33611420826),(1389,2183160952828750367),(1390,34286171823),(1393,8318034482592301),(1394,55385737),(1395,4257390679756397064),(1396,10348542382067215),(1397,24467505721),(1402,32939013291),(1407,11971014608316948),(1411,1755508350771393223188),(1416,2180036227688785266697),(1418,2310106995448637972),(1419,8527699220709006),(1421,30115125273),(1430,17486887375534),(1431,13286388871822),(1432,56732325),(1438,1755797851649368208022),(1439,55921305),(1443,4583551325974347839),(1446,4294863827322305583),(1465,1025039121929406258692),(1468,34408586411),(1470,30115183668),(1474,9714466960714244),(1482,67204267),(1483,8949636802314815),(1486,2253679091545940451364),(1487,108184),(1488,2253679302659554957861),(1494,3176525659607685669),(1502,7259959077118479),(1514,17475182051864),(1520,131237),(1521,32676090024),(1524,8952249487262248),(1527,4293419473298552877),(1532,3320497155124253221),(1533,8142461599575702),(1534,20081801185813),(1535,4476740126137873),(1537,4257883250764046893),(1540,27296102066),(1542,14181757689481),(1544,13491067975685),(1546,16791486146613),(1548,4476740934316561),(1549,33611423386),(1550,2292093488684366873),(1553,67230433),(1554,7895482452451898),(1555,24607800986),(1556,3176308505523016201),(1558,13218583966224),(1559,4439367835569164935),(1560,34290130110),(1561,16383207104159),(1563,31730010267),(1575,30253342343),(1577,32002907846),(1581,1764984912863398545544),(1584,17553581760152),(1588,4472890088778287),(1595,8988814572872879),(1596,17478134039089),(1602,13218598908432),(1603,2310108439505037849),(1605,15283959461550),(1606,605581030594700962197040),(1609,1182883712692788157993),(1610,4602484577851240111),(1611,9055672137183280),(1612,16383069216415),(1613,16246439517897),(1614,7261198177066560),(1615,3176519818316635687),(1617,4257672150975017525),(1618,27296883883),(1619,16799273928749),(1621,3356245989667912720),(1622,13765129288720),(1623,3717098623224258575),(1625,20213067698215),(1627,5299931857844981254),(1630,6485353944873001),(1631,9023571698700860),(1632,4402837091334253093),(1637,67229867),(1638,84521),(1640,4257883677040603181),(1642,14591117568649),(1643,3753480243902445609),(1646,2292092596138572814),(1647,13032773663),(1654,7825388854929067),(1660,4439367421650088597),(1665,1173551656132835307567),(1668,16131577887),(1669,17480430476436),(1675,7892169921671697),(1677,43514104329),(1696,21246296620),(1702,28502748312),(1732,34150121601),(1748,27694540431),(1796,15421669438041),(1826,14868143214727),(1837,13760029020688),(1859,4476745906688574),(1895,1921998196476869644842),(1909,25010984591),(1982,9019453372170293),(1987,13765129295902),(1994,2069753352429886537745),(1995,15418972465176),(1998,7895069034315793),(2001,1025597568283200200196),(2023,13214978441246),(2091,25781354001),(2097,20432574495),(2123,16656067552927),(2124,3212548339787914797),(2187,11757019067589134),(2206,8986886527348377),(2207,2273100658525699920039),(2280,27026076295),(2466,27834007193),(2467,12515683887632),(2484,27824829063),(2499,32811362964),(2516,7084107420474503),(2533,17553318060698),(2535,25550480558),(2538,13150433142418),(2544,34271477401),(2552,1182775522677465837588),(2553,50417713),(2556,65635999),(2585,67224271),(2594,31998172807),(2630,11970220152863),(2636,21381067406),(2639,2272847681100185424025),(2643,16038528103060),(2666,16797673038542),(2684,17211867346062),(2697,13837355266710),(2711,8811375905826458),(2722,15971962424456),(2723,64334019),(2724,7824836412650645),(2725,4403828865601927213),(2726,13769690620480),(2727,1903624281370101055505),(2728,4511213359162536584),(2729,8670293209736358),(2730,27835851439),(2732,4618591518413066812),(2734,31457640107),(2735,55405747),(2737,128165),(2739,2292092253344393748),(2741,9021724210846874),(2743,66945695),(2744,53304491),(2747,605636407630738981682190),(2751,66971873),(2752,49888910),(2758,28639063705),(2760,15416558115884),(2765,34276195993),(2766,14169252587536),(2769,1921997983236976035849),(2772,4185333223974271023),(2773,34274628767),(2775,17477329506320),(2776,17486880005263),(2779,4512127327263077525)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6aaa020bb852a96698fe05b8e061a5929693c919a2d28fc5118e85e5b0aa020bb987606a823214aa73e3a298fe11899021d586964a587ce5f8477b1a395a21c8a85e5b094d21f886e606e987638e886246e856250087e208c92d23a2aa4a63f875a1de86ba32e84ba7a548631f886e653482324b48e8a1d6875615990d23bf8be11c8c1da19381da1a395a24b4852a203a6ea3e898922f7895a64098fe1a8a59a264987605b818a0bbaace6a38b023818b464c098e91a3d6364b497d668b467b1ad9875193c2825b046330cfa0d912bc7c212b8b11162cbda26ca8590bbc2ee07598f50bbc58a0bb8b525afa85e42a959d0bbd8aa1e882ee0a4959d0bbc2ee162d2ca07642ef2d496be994878206c852a78593beacd988e63e9872964857a47391d26db90ee16298d618c94020bb868d18cc08aa89458b4b38b525af87a2acd98fa4ef86729a298e50dac9665e7933d0d2c51636f8db10c7c15224dab210c5c44e10da16685c8e5684e42373c3823682284427ef423710e845286e418f7a49eae3959eb9006e9fa08d818e15c801908dc18e3918c0206e8b2a1b9831608d90664b043171b9818e2ca8e46a4f42375488a71063ce4630081ba1ba8316218867a063952259d418f1ba8e4606e831619e8c022ca818e1c8a482245418f15a801b3918bfe06e8b2a297967e006818e19f867a08d97062bc834a241831e1cc84250c7cc062ca9146100423739181ba2978b2a063867a19f97f62e88baa702823614a94020d28cca9eb8a4e746ab1a3d542376fe9bc61cc8fb1063ce46162831e0c586325009bfa1dc9bc5006d67e39181ba2ca8a5e1b986ea063858a0c78c8e19386422da8b6e1d582366f8801a72c9ce60da9401063c6ea1b9967e2ca818e44688f63829b5a6ea81fa2588a8d382d67e1b986ea0638baa2e894025f48f5672548f72ea8ba259f88f650097d272589ba38248f73389ba9063d1661ba8a5e2ca81ba23d97062a4967e0638e8a3a8972a1009b4614a940281fa23a0cea0fd063ca5e2ca81ba3918af22418c0600b818e2a389aa21251672978b2a06e8e462bc8906301914726e97ae2a3511b2da9c0e3ae4d3734da22288c8d7e88d4d3734d8da2362a23d34dcd368894db347b8d9a36ca38d36fcd8e36fa385445c44279043071fc8305438c51e34f83fa7e587be94540a728880a5436c4ba15950d3ab8874656c50b71068401421eae29088b8941fd8068764d4f100841a109a95a353a9bd419e8ea19e502706e967a19b4e9f49f802d382ceae40b4cdb33699c1169e58277285a5197df1a178c65e17885b67b64bbb3a08e75239c8e625c82763828e9d1f2c7ca2ee4c63318a4e240b4bb72c78bb5407ca3e64d45cf173a1c5402cc225f54ff335a9e853fbcb323bf8fe13f2c2321d64fbf054a8f53e4d2fe97e89e13ddc0b6a454eff02b9c891f2cf764f587ca3bf4bbb53093fe1f194811ebc7ae1ed87be650401b71d9c7200646ab1aa82ee2ac87ca2ee8fbe47348132048ce11a3c68e18b4f771f38efd3dcd62a1e84f6b96ba4e660a4f3715e8e323cd4f6397e8ff21684f5f6b88f1e6b94f37a02863511acf3611a4f33275a3312d5cf1e2d54f13275a2813c2c2865c34f032679519239d7aa2394eff51887d24f74c6726c8c653b6e02e174a2653b2cdfa7434e9f5e28f1e5e34e934519329396db725fa8cbe6834e0b3ca8f365e44dc300880c5359c5563594d930418d9136ed92e8af4dab0248f11364c9024de4d733ca99fd359de0e28b8cbe7184d539439cb534dcd7688a4d031ab94cd335cf2a3cd9ae9331d72a27f4c9f29797b511aca2e4c2430f2078f6a11aab55079cf1e07941830c381811cac6be1ca46570ea8655326c8464364c973cda5bd31bcf2e41946af3ca8e090d4c6ae0d4450b5758509212ca6a212465f1779561176cf1e197404317680410c1c6ea0c14a7f2c08a7d312c10a032a67130cce9e62e4bbb1f29925004c01288249d73c6801112ac4aa44689d52d6cb5a88b415b06c81592edc6ca8fa4b5732e9c312d0e7725ab4aff20aa6512bbc82a4d04aab0a393e9282c28e57c49fb0a3964d277c28e55349cb90f962d261d63a3ce8f2e59c495f43390d243890fe257496b6bf8f1e6be495f25789c90e5d72e0e5495f2d08a79232c8ca03049570119f45245c1ba1ba8211232c06201aa43921ac86a00980c121ac0c201790191cacb1e389990e38192091b7d1c652b44fb13e93b119ad46aa1a94ad196cb9a499450b3d8a3b113ed48e1af94f113dc2765d744f32fc9795130d4ae276948d12bce7a1ca43970e5a442699449306094f511cd4f21e88e06523418306093e50e5d2620e5446b94e91ad101cb1612b43975cc97190d4ce2a986430f1ea99550afca36023800a15a9db909cc28e57d425b0a3950905fc27a05f421709e828e4f8420708193da0a3953d081c27a0a093a507dd2961e841e71e4a879060c7c2531417f0a393fd05ce8728ed413304c828e0a0955904cd3c609e93f9) (ReplayFast.packedGroup 6 0x626829256a89920bb990653f96290daeade0c9c09203783260a28286076945a0daa73e50f436b03783260a19456024945a0a281da178852a9c697a637e836a50e432714d85e202480de2ec852a4f496ca5b1829a07686065aa869618b96ae15e8f4aa3796f2169ab2289886ee50083261c4462f03793d20a681da024a73e5b2460703793d20a681da02497a65b245e350d85e2076809261f80de0a182925a9ab3656145e318180dd0c7ce9608c8baa632875e20687510acd1962f842570aa82b218b410b08a8fb60328e69024c0de024829209f831e076852a4f491f250d822a41197d60429439024c2560379caa02445572c39059024c25654d939e095831e076822a411958a14a924e02482ee5f5958e96491ce443958603785565658a8a37e933e569455702482ee0c781da095822a411958a14a924e5f5958e9648f7e06491d243b8e6a56086725669a8e40642570c781da02482ee037852a2ca9cfe0658992ac6aa0222b82560a196aa5aba592473910ea7e85561bb8efe51045575ad852a500a60e5b1425702482ee0c781daac6943a0c781da02482eea80ab1a0959bce06a943e089852a50fa5924739b6e38c80920bb81962a4967e960943615e80aa17886350c7c0de0a5829a0a2939e095d3d202489920bb4093037809207685560c7825602481da0378b8e193a59a05b96a6ab396c5193c31e02481da0378b8e193a59a05baace05a431f0c7864f5158092076829a037431f0c7809207680de2be852aa14829a473910e075943517fc1da03785570a5829a4e7431f02481da037829a50f425702481da0a280dd075ce26937410320291ba3fe409304081d602480de0a19445040c25604086e62cd81ba084816e9db940207580de66f80de4df9a11095c1d6037827e09581d604080de29b852a561831e53a958d0c7ce262be8e7a08987c2a3e91ca473907643f910e57fa4aa17fa745095e0c6075c10278580920378afa2e3852a5ad93d228e8bbe44b90fe19e9e165b19e1603786e606e8b36084816e57f96a5040c25604080de14a81d60a18555075c64e0c79132443825614a81d65b1467b0a49535193d00a040431f14a80de2d78256040831e037852a155e59a50d816e58a94550c7ca3a037425750e81020378256562a85e15542571939439051ce7a38c81aa08990963b941030378afa2e3852a040988250e8a3a0a18bbe5aa912a08a90367e5983e054831d040c1024af80de2be8b8e14a943e28e8bbe44a90362ac82865ab8fbe3df410338c80920378afa2e3852a1ed961228e8a2214aa5924758d4647c944a511a3fe03682564f48f7e0408fe24e789da50d409319e940205180920378b8e14a9e0e44a903629b87222aca592610943e42881521a34723037852a50e98820a19f965aa983e05490a119ec14602480de2e3852a783913645e91329698a2e2be8cbe19e943a9d58d6636a828660f8d2a62299325aa467b0378b8e14a9e0e44c910e44a90362be97da96498b1155c2865aa431fac08fb603686ae622414702480de2e3852a783913645e912e43f912a40d8a2e2bea59a05b8a7629e88c222f8dfa8fc8d1a05187e60c78ab234f8dc6625414708c80de37ea3f226da59a3a28a2e211875626baac6aa49bee72e85fa1df40930378b8e14a9e0e44b90fe2be8a6e05187e2024a59a53a867a05b86e606e8a7a37e856638e8c223a291baa92409302481460378b8e14a9e0e44d917a29b808a7878516158a91a0378d3e3259a11024c1460378b8e14a9e0e785913645e8a2e2438a6e4f48092500808a78785625a89f0e9d5414778580de2e3852a783912a29b87221de96a21fc80924289401024d3d20378b8e14a9e0e4508fa644ca5a628b8afa1558cbe36a8d6602496ba34a893e23689960518a0d1dec0de2e3852a783912a40d877a0a1a8fa515477b9dc80dd1c8d036037852a7e58b411a3c2865ab467b53494e9193c29203745376a080dd075d2965a940df07580dd118cd5662943075898c4aac0410b276943d037d45261d80de0c1810a1939636568a7c225685369899892076846262b852a1d8868a21e909a427905644398fe14aa3ca4a58aa6a3982ed193c0de076846262b8786624830698981090c1c0de19381d9042c0de076864e08a84620c180de4b49636568a6ea06ca64e036883603f810a3f898ea63f9876640846262b852a0c1989296491d243b80de076a53e3988b5a636430711898ae03781da640879214a83065b0822a61398fe256a85219e853647690a621e876261d430782b80df03795a20c19e1668b430761d989203795a211898ae14a89da640aade68b40df11898ae14a80de5b08992785ab3661d82ee624990296491ce443929663f40df14a846263f987662b80de624ab1a5e982ee64087c22c48e26473910e92a86ba500a76e0c198da5ff8959037c46262b852a06a9a6a62f80de640a8de25644631a395a21c8a85e5b0877a62484621e087e61fb895a64080de61d8e32a1796c2)) (q (ReplayFast.packedGroup 6 0x8fc97221084c6b5d387665cd442f0008c6a10c842e6f64c6b71a843a6f2460b3ab8609088e9e2024a59a16289b6088460b57a840111be0ce779a2e237aa2e9107c3b60f183c20e486ee022891a1b8a41e91c8a6e4d497c22208dc6107854e598a3a62c9842611b95da1828dbe09f8d3111bc46e15e8b0511bcdce11b827609f8c6911bd5fa11b9601373d7165c7846f32d9abd107e1ca899a26a771a0ba89c841e11b934642b4dc71bb808a24697c2220854e1da93522c14dbf6b8854e4dc4dbb1729fc136ac24296a4d678ac8e568c94d57110a111308cd56308a231355c432113a1a10b7c2de3558442aa590728764d5784aa10a395a11d351c5662234cd78d4a182110a2e9308c4428474c170d5a449304c9d68cf4c0f8c5a036112a1f512bc22612b42b334288ad009c0260ac41030098101301c0263fb484f009884d2fec026a404be3009aa492f4c0266a3415b0098159149c0261494b5b0098be1189c0261894b5300990192d2c02664a4b4300991b10bac0260ba4b3b009a8d92c8c0265dd41af00981ad2c4c0264e4423f009823d2a9c026aa8493b009893929ec026a824a770099e05298c026a414a0f009a8f5262c026992495b009a8cd24fc0264584937009a6b5245c0269c8490b009944123dc02696c48eb0098fe1230c02693148bf009a41122dc02626248b3009a3d122bc02630548731a18516a5d486355c964e32f957d1fbc432a2f42df88c82de87947b77539f720d59f991ebc4521eb9dde0cf9d891ebc36e0d0a0c91e9ccd63d7477f1dfa07610ea1a11dfc4521109fad1dec77a0dc97f11dedf7e0d6a00d18ce2ae18ca0391d7c75e80e8b3a87e475f1d78446114a2311d7e0761139fd51c8c442845471f811a0861139fe11c4d73a7f246fb42d8369177c5de660a035177c5de179a06d00bc02601b802d19eea9a7ce94ed18bcad22b7a5a9188db8a70e9cee6e8401730e8015163cb061da85879fd858e161953d181c36e76945ff6fa9bee2e245e33c987621ada5baa1445d756c8bc516fc65e16f4403100809116cc9d63834333009833201c9019153c0265874457009802d0fbd16a936a4810f7db2a8cc422310095ea65341db0fba54e0f740cb0daa02a36e843a85540ab96491ca41d87b60da876a15e802a1c782220fe915d00ac76a02a402700985b22ec81da22b8455009c5b215381da22b9cfe009867a49740279ff81da22b9cfe30887120328c0e00a88b23018bfa009836a0429e1674782e60cc875e35880c2334aa7a100823622283ea15945b315381da22b9cfe308871216ca7fe175938e49a932e4c193164d245b315385b24a786224d245b337381d9153c5b2153828e09e91ea48d85d707688ae2c893564b545b315381da22b9cfe3739269153c1da22b9cfe4d7445773f862d0b7ce5689041db07684560b780ca153921a09d925e155ca42a78454f07684560a080ca290827aa7891e1076c2de30881da1c8871200a80264a8928e4a692864a9a8522c091ce44381d63a744570b781da17882de1be81da15342df30881da1c88bfa3a484564c8922a28485b20b790a21e0862207687221c492a24a692864a9929e2e3855516cc0ca1c48722076802600a8c22747845648a8a3e28493220da840218186224a8929a4a792764a4aa6649f445707687223a4845607687221c4802600a8c223a480ca0da8ba622d8c1229888b226d977216c8cc63a98eae2e2824242885ae3da86223a745b303288b607687223a488b226d9772428a4e5076c7221c481da1e8923e4918c22484824a16c8b12473910e2c08e261d7922232d8e5e381920116cc7921ed930e48643271e9a839076e7f203281da4c88a423a98bcd076cbfa30180ca1c8875e334802600a8c2274780921c488b2076932e4e39ada4d6854a28d83263d5934a17fa23a1e4a74e134a3590c9d38e4cb938a08a80ca7858fb647e87ae45441db1c880ca009802a3089d1e024822a1c48c0e22c8c060c98fb635881daa9e867216c82921de925916ce7f23a88c1200a8c2278585b22fea65205a82e62218882175477b4ca80da47e90e249c4673a0382350c9c722009802a3089d1e1c48f560a6931e19c832617fc09217f91fa15aa8fd1d7c0ca3038c0661a8fce358472339f80ca2e98a6222d8b8a9ff8722242802615386fa7e74723aa3aafd1c4cc063048bfa3039a8a0328f1aa19468f1a3886e21da2b11a3e1fe219a1e519ec2924864673486933a497464f1149fe518be84247a88ea492445703288b226daa7a1358455181c5623a445e347a85e24a345ff1528546486454f15391ea178c29a4a7454f4dd92f114ac872275432700a8c4a9ba42ef0bba1c621ba2510bbc876219a1c9076d1fa40c851e0da40df26d8bd1024c0de0da81da0a69456037836a076829a0c9809251685fe994882e50c882a50e881e50f878208a8bae178852a2c38e7e14d82ee0658b2a91145371a2857a1d88e064a5854e646436b0c985e202480de14a9e160da945a) (ReplayFast.packedGroup 6 0x18c8452806435b0d683727e28d767e3432f3d4809210a818e158888622287b6181832e44a8666033896e1df877a0d691b1181c0922228886063842a1ed8aa61f1825244a85625978bfa2c284421149f721878ae2181835a3744ca30d683727e24b0b024888a063912a10a8bfa3c6856226c88861ed8aa61f1825259785161448d2a372918242e8ca21818086437917240d89a273f8b5a8e88a4e3568b0a5db8cbe374e9621df4b0b2d797865da8dd22c28cbe2d18e8d328d69673f8b5e5a44bfb222888606387b659780922a987c6094912a1588ca280f8bfa8374ca30638562221888a3289f7e1878ae265e877aa588631328c09210fa09a2fec33e1878ae35a0a5f640947c71f192c52a9e8c243c845232847b702485622ab86661ed820a062898a2fea40e293466719991291edc54e54c466765e86071eb91161ed83561109f8910ac42a18184421149fa9181e19a10ea069063c18e071c5620b5418f06384c612c8562221888a024912a19987c6071877e2a98ca209486064809115181c3861814aa702484b2131856210e84520dc9e7e0949202769860707a811e4e6965e4f341c712c8886063809219987c6222912a3d484c61588c8e2a981c69d095322b8843a11486052b8cca2094911607a8ae1445dd4e1109d6d328d116a30466722284b2063809244a8f52131856222186661df8c8e0718aa69d09532573836e07aa02e79382522b8c11e4e54aa732384b2024818e43485622228aa69638ae22af8aca2044667222818e3d484c613285622218caa1998b5a8e8813e37b46679d0942a0cbeb0254c418f158a4e60cb84c6132888a14589b626ea7ee19991fa3d28eae063a742a3b8b36328418f50a897e1a9818e4cc942e50785da50651fb19984c6158a4e60cb888622281c647e942a4848f5254c521347e888a1588ae208286162af920b3a98da947ee74247ea8ed199c56219952039d08aa70198b590cbc32e2a991fb22291f38e88b592a9e8ee0cb888a082861626b8ea636a8abe2a94ca332889b626e89752b8c616086a58e4b08ae289f432f3d491f1071df2209b81c60cb51f347c84b2221809297d858d47cc4c6221ab0147bc88640f51eb852a2ae10ea4e6806513f86ca33610ea08143eceb21af9539039d0fa5df80e65bb477f1df913d478de460479d51476cce22cba3ae15c4f0b3c29a3146cc3727e284427dc4e5364fa1ed1f1c7c6110843a81447c77e8845286147373ac8e525bd87c666c46fb1cd86f946be4223ae51a33a2aa5e9f4518f67d8ee72ec8ee65be4543527884615096f9182c51a1d983fa1824ee705a8bb23b99f2d3acd45e3ac96ce05a8f7e56b8a0e05491a13acd18e0a099123d48eb2463515f10ba4ae457518f64882924634eb394d8eb1468c28e644518f46395ae05a99120a296cd463d18e5b38152153518f0a1945d3b8ce323b849372fc8935075cf260754d530cd8d51101cf1e10148b7570995d107c41e02447930d6996d0c9cf260c945e31e485e11aacf1e1aa464b192a7a1166c80a22d875630c859a22b518737988ad45bc8be2e2407301ca5352c6cf1e2c6516765380912d2ce7e2d249df27793e923dc8f63ae40eb5de95124fe80ea51f51630a395e5457c00245784321109c85457dc6a10d9cc5454c5961bd50974259db5186c61a0bd4e6b74c844274b474f0208455076c80a0768e6a1d35147109a48a2fca6a1450e0ca8b58dea8b251377778442764512b668912a7e68452853512b10e8442807511b43f9bca6fd844e6f650ff43f84461149c8543fdcc61129c69434d5c60009cc610f9bd90fce9c61bd83f142dd0b6889435f728877a43487ae0d783867de50d31eb9ca2755835a75250ab43490fe42a9d5143fc44a1139d59434ddc275b844677d50b71149fd142bc27a4f350ab1149db1429c44681850971119d6141cc446817456f0f5856d419ccf6034aa19416cac6aa942b332082b1411c3c20b550333a2aa7d406c4fa1ad93c5337cc463374ffb1bc86f607e83e53f8d2de3f883767f14fef23a985e2ce46833908681141cc8232385053f8c3824b74fcf8d9a05a1809f613f1cc4a2d44fbf0a593b53edc8c24694fa73e99b0228a94ed3e9ca3a28894e53dad7821e897560a19b0d3d7c4ba12dab01051ce3206a91ca05191cd3c3e8e61e84ee70a582925234e9f529948e1ea93d93a4cd0a1094d573a48d5688484328614d571138d553a4e2ee856843687b4e6b165845536cc23a205a7d134dc092107889d0d2cd360d28da636c49372ff899a24d4e6332988ad391e41e26f4e3b2759cd9383d836a7948db1b9902615983122d6414743288da05140ff08aa64e9ba8f7e03f88350dac36a5ca89b619c4e0b209a435373c79e4db460b106a10d076c80aa49402b089802901ce6ea9949e16a178992220888605a8b5a017807207682d61828f9103fc0fe23a4dc706585891d6c2329668e8a1d6a7d21dca5868fc4d33264822a2eba9e234c8dbf268a81d34ceabe9578772))) (q (q (ReplayFast.packedGroup 6 0x2508e6907fc5e69219dad063c2da02483ba0e3833e31c83be0cd818e77d9de618784820bd8ffe41b81fe0b9a4862fd9dfe17c85c27509dc635da48205785aa77e823e55b418f024833e31c88461109e0a18784821c382f63ff90921f5824a0949d3e0468996907861e1c3848231c82f63ff90921f5825274f824e1f68ec6401906e3fd90b29339b7a6e09e1226f88a2309ab6278c8cf64178ece3b4841200188c632d892624486da1b490c206385b6296433f7629d7e1109d75071c88a22180e20b5a4ae0b6838e0ee83be0cd8042024835a0d7844214481c607aa41e83b93820d8811e012837e79a41c70248442014a41e07184820cf8dea179a4868dc41c707183628d3433f211833d144c442832a2c6120a41e450435f0d6888a22180e20b5a4ae0b6838e0d7a2b28a8a0c21208dea8a989b2368a2a90d7e4ae038888a22182d60b6838e0cd804207a835e907a0d24e08362047804a799837f153810d0d7c1ea014836290788468b8861e1e48ffe921906e8c28e561b6435b222888603882d692b82da0e3835a84ea09a85680521e48ff690790b268da15d0d6e4ae038888a22182d60b6838e0d6a14e825835e368a1450d7e13e26ca14237a837e126a1522509e710d6e4ae038888a22182d60b6833607a835e014835a8618da285f89b285e836324b9a3600e8a9d0d7e4ae03881ea22288860b582da0e38336211a41e921a09e8299a361798e5698b435b2118c72014861e8a7807e3fd85e642ca41e68da48686442db0e383ba0ef83360248846335835a0d7a1a2859a0a285281ea18783620b686ce126849e41a9e7a86990b2250a1964d9a41e8634363179a48686a435f211835e8aba0da07a861e01484820bc82da3fd8ffe42c906e90782e692186da8bf8c1a8cb803a38188cd0d7c09221184428b5a0fa12082da179a4868e4435b78a9df21109da10cfc4820b6c05207a861e1b383620bc41ff21186d2395a48677f407f187807e1e441c78b181ea782418f07a85e678a9d8a395861e31c8619038c0428e98421010c8861538f52010856222280e254c91f21de8a2e28d9425038c1c6010818e1588886222809207f8f4a0b680e20d6a99e338833e0d785110b6d0da0b64513284a3fa14485a304b825210f433f83aa0520cfa2c5144de9a797833e79a443f4fb8a224fd435b0388d7e0cb835a0d79f8e81ea0560d58ce275c8aae47c9e629e9812e09486ca4e5435f12f877e3208ce2a59aaaa357435b10f84520cfa0e212fa0990cbd12a0cb84be114a2b50cbd12a12fa0210b6caae19940e336880e212f8ca244a4107240810628042130848a1a28b9a19084da0a2889a0107fc2da010818e221888a3ab8ea608491f26fc81fe08283031858da907fca1206b8b5a26b904e6fc85620248dc22ab806a28081fe981a59a278a8f26128fb21688e5a47a9b366af833e6ce41ff26b81fe0908daa18b8a66a4fa39e46892fe6128fb23969abe727421322291f208442db0b682120108a120638562221888a024aaaa3ab8ea6198a8622a28c8a0c0997a163823226b89ba56c89790c0c56255e85123ec99aa96642db010818e158888a024904e6fc8a129e98cba72880ce3ab858e08c903226e8aba2b38975031cce6a5f8861010c3020248562031a4e60b6804206388862228f5297d83069e995322c18cba47a9b3618c833e813870e7eb430315880c60b680423d78f523a9a7a654c8fb226d8cba0c0a5990b6c0c61588c420b6832e15880c63d48042221888a3aba5f62678e7615385850cbc0c6084856201088863ab8ea62a2899e3ec823296694eaadb42131588ce1010c0c606388862228eae3a989ba06b856293981d20cba606a2ba59a0918212278867e2db8b363d8881226d8e5a8a39f668da80428df432f158a4e60cb92fe09091f226b89b618b95b2177a93e729aa910cbc56247c89b63388e5a0c0dd027418da9031c1c603140e30d6a01e0d1a0c9031c32e3d484ba12f8562221888a1458f1a024ab020c0835e021860633880c6a22813e1a9877a25b80e23398dee2b8e066114a375038c2866079dce038496f2c5941e9438dee4358452819477b605941a0a19689181d1f254c435f0c0832e12e8886ac08f520638562222835e063832e12e874e3d4888a1588886ac0830218188be242877a1ede81e1ebe95a2e2474f2b58ace29a874d1ded94a05784560d7c35e020cac22b28081181cabe0d7cb3a54c43030cb84ba12f818e158845a221888a0c0835e1de8632a5899ad0d7c88a221845a158818e0cb84be12e8302024835e18184528b3a0caa588346a674607805a022807a96235d86050d7c88a221845a158818e0cb84be12e8302024835e11483720cfa99ea58a0f10d7c88a2218562063832e12f84ba3d4ab020d6835e9e986ba161435f2d6a88a8e88a4e338a0650c0c09265e835e1eba96610983026f5a0166f48dbd0c0c70621183027e09bba6ef8dbd0c0c3567579d7274a82521878c76015830242387d5181e99e) (ReplayFast.packedGroup 6 0x37e82465ca816e921895e100809615886a502acf1a3b1a53625c407348e837e485835e490827e02a80722e48a5622a8f220fb87a22e381aa1b9848248387e206b9e1d120c22639e8b62a3e41ab01c83ee1e8835e4908f222c380aa229920606a87ce4bb919a4a591fd0fbc35e4908e2601c8f222c3837e485827e02a8b9229588a6ac6920606a90c6475aa02964920d0dfc0aa0a280710d7c0aa01c835e0a292150d7c0929cf920e5e98f4aa3796f248191f647f8f6284c427f02a807209f91dd02ac0aa48580723d080aa48580720d7837e489807228883ee47988aa9baa7c226480da47d87a27cd96b22d743ef02a921601c835e01c91e69ba80da490837e48989921ab87a102ad1e648e80722c3aade4908f2202a437f479923a0fb92420dfaade485437f08a819e47d837e4778bde989920e481807299487823cf8b0e26487a214d91fd0fbd23a01c8f222c391e602a92160df91de9b488ea0fba59a48343efa1491ce44380722c389921e881d647f40ab29588a6785920602a91de196900a48340ab7859206a1791fe02a920d0e1e6d223a8f7d0dfc29601c435f0a591dd01cd23a01c921648c88a622a835e48186a238a837e490879e0e191de371a9e21e88a120fb920e39e93121019226291921d0fbd2164908f26228a59a47f816e29f438701c92160df92423c98b9a0d7920638a86a229588a60698b1e196910a432920e41091ce373936215d91f609e8db2479437f0d7807248592329ecaafe3d191de6b78c520df8b1246d827a479437f483923201c92169ec91de3d1920647f86f616987621a4435f01c921648c835e490a57a9ec91e609e91dd0d7c07248592322288f26389835e4778dc61e891fe2c081d61ad8a7e466816e40da59aa14920d0d7d23201c92163898f2622988aa1b1827a4798fc2a1a922e072822a48391f61e0826239e8d3e0368406abb921ea1d922501cd2322288a5622980724819e1648e91e62e78f52a15908a69f97a62f291de2849646490921e0688e2632d965501cd2322288a56229923a69f87a22c0807249096d25138f4e47991de2f28bce2e7917e4878a1243397b101cd23248e9a7e1e88b0238a8a562298b9a3c7807247981aa441919a978a856487a612477407348e8f1e69f87a22c08a56229900a01c920e19691dd0d6cbc642042b73dd8455066e41e0ad8a5e29a8ace2b58aba066835a02eaa260f189810d6ca5e29a819a2b38aba31380b223a433f6ff9c022e2431327f825e36d9b4d0bdc7a61da8d410b6cdaa3a2858d093e59a3ec41ff6ff844672441b722381af0108895063c51e116856a843818e08c94c61da948d063c002147845a15a9c22091818e5318e8a36aaac6100418f147845a15a948e1daa10d043e4ae39140e30e190e501bc06e3ab810e038809201b804210b9bc6039822e22f824206b8b4206d89e298188123969b4d043cf520108092038806e10b9bc648282f5039cea696a40e33d48042024806e6f1842e038808a482a70d038c04201b89ae26e89b602488820389b4e10b9bc63a9a5f62128daa03986e624e8f6260a8e59039e7a632e9531038c42e6f186622678ce21418a8a26d89ba26b99163a9884a24e819a16b982a161406f1008043221903e06382da07f80e62e98f520388042221888a024833e0d6824e043a986273806e24083ea265a5f2320965a358912a1f190d226fa4165a38946090a58e0c4424f0d789969fb8cfa093435f1f1842a2a9825204b93fe4f587be4f8435b01085650cfc886153418f03988860cf835a08a818e3b7435b47b833e024804215982da07f80e63d480e2221888a26d912a1f190d25a397b6090822e2d083132c183120d6829207893fe58393d50d6d55e1ef95390cfc8862e18246283809201082da07f8f5203888862228ea63a88e821f18e7616188da1cd43131f0a7810b6c1fe221a5f5093ca0228188fe35841ff010841a402804290880e62e9aae210682325439d7a222a9f255aa9861d48616066a599039d1ee222888601082da02481feac08f5203880e6091824e2dc8b662df88ba36a842a1f185a22a940e7221888a01082da97d809207fab023518f52038824208b88be2d0833e44a87c62a980e69e9858e094831212390f90cfceae0bdc9e2161424f221888a01082da97d809207fab0235a80e2091824e97e80e63ab833e3e48eb21cd9699039c7c62a9872e03987c9093c246221888a01082da97d809207fab0235a8d463d480e2236973e0bd866e0e9833e1df824e1618d76800433f3a98eae36a92fe1888eb10bdc2460fb916a0578ea6a3195b226e91390b6cd46ab8841a1088772908875a08ca79e8fc85965c884565438ade46f426b28a9a19093c7c62a9913e09484a6714423f290a86e2f689a507fc54e04641c725e83d625d418f2e089e609a40e3222809203882d60eea4ae071818e44d9dd1063c09201080e20b583ba222888692b82da071838e0cf818e7699d9a76581fe3ac8da235d849a61e9daa)) (q (ReplayFast.packedGroup 6 0x2d48b2203684925319c324388669124e5e2538863253d8fc23a2a88652b8e0e64e8b9653940ab53c94f61e494ee3d580aa2d68686966919655484923b294e11a1d4f653c879253b863205b819652384721e8a40a23b867a1a191f11e4e9e2284879102ac80e02a44fb18c94f697894e253c8e261f08b161ef8cb61e8910e39b8dc613e47c397887c253847bf2e8863253d91ce43aa8fa53987be53147c332d8b0253d8e262e88a6e18c948e11c8e4e39794c644390ea53987bf265a9e62aea81d1e9d4f65238e4e531824a1e5ea0242047932cca9e697894e62c694e1120cf4612044c3130872e53d44c31fa94ee0298ec63d5879253184c202a9049130c7ea130479302997ee37e90823f094ae8f0919a40d8ab251a8816153475b53c94ae18c94f61d694c696491ce4439296523475b53c94f652b8e3218c8a6e966816e5238472616962a4a5a4f253b919a2d1855640d906253947371fa94f205b94ee1cb90161cd87a2523937e505473753b90161e8948e58aa40a52ba76e19e40ab531a86a51a80aa024472f420809208a824600b94c6263946a02ac41a02a402f00b81568ea402f207a3aa00bab011c9c27a5c0470f67e85da67f46db3d19add1b2d34242046ab206a93514dd13e14d84421149fb5060c1829a18491199e49a18fa5f5198ce8aa56465b5739116114843a769463302594f5188c28e540461b96182421d546177ab9e6639a8dea7a946071058fb517ce3f23af839620e8e8610987c5177c7c697d839516fe7d212da55d16dd426165c28a4f345770a0829a5a545375f7913d144e2a28b1845280445075c6828669744af7ca8a32aa744ab0a580a5129e652133a6e9123c04215a43ef0fb915a5d787b269844832f389b66b742b736782b50fde32637aa301099e03a8bfa32e7d382665fe43ef4569aa90dfeaba226436ba52835f26d90890adcd8644f427f16f9f19089e1f276ca1fa37aa0b1066cd0a33e8401051c27a029c0a64f281460668f4642081af02993ca051809206b856a4e893b21518baa08987664eba3cead5881e4ea87961d4422705193b202993ca02481ae15a93a21518baa71a8752843ab560fe93ad06bc14602993ca0668f4642080a626393c9066d3a64f181464ec80a64f28e7e024901a1db819a38286f63cea2bd066c1464ec80921db93c64e8851a15a8f3a88241474f1809202993ca9cf93aea3793a20feaade4e597a64ea8e224e940a708993b202481464eb93c6066939a14f8cba06b87e606d827e4f18b0e08c8e8a08993b21a1a96a32780a64ee41af024819a4e6853e08993b205193ae4f182323a281ae4e58ec64e8856634f86aa0da93aa32794e9066c27e08993b205193ae4f18e2696682323a281ae4e580963b180920d793a21f48d3e9d6851e474917a32593b60668042a0b97ee9e48d2226b89b6379815e24595b20ad419b0da97b661a819a91e842d0dac11a22d8ff10d7ce8a2ec80921f98562428888e9f48a5e32786e2961aac64eea9aa40c8a229ca414709f82264ec81ae4e5809602487060fb93c62c383f61208562051848e0d7837e4ee836a4ed448f34d8cc5120c0961f0a67a474917a4e890e234f80da22d8c968ff93b50fdc1ae4e580964e68cbaa7293a50fbd3c6024853e4e6851e4e8851606b939609f82264ec81460d793ba0df93b6a08836a226437f06b939639393a50daca8a3ab901d0d7c27e02581ae4e587c299e91d243b87062ec82264ec80922888d3a4daa81a4ed8a8a921858e331806e0fd84ad051c7c299e91d642e8b0e0258b9a1e890a22948b8e2d787f22848a224ea81464ee427f08993b206b939602593c22e88f5269f908a2f2a5764f193b65918aba2908cea4ee93ae32d85da21ca971089c1ae4e5828a08941af06b93ae40293b20248fc24eaa59a28388164e893a61db98d106bc0961c181ae4f0827e4ec9a7e3d4836a42241af024809606b93b2153815243880da2d442ef9899081089c27e4e587aa3b180964f088464f1a5e24ed8cb62c582ee4eb8226a3e8e7aa5c91ca1a186a21b090764ea939a0d793baa798ac62b2a78e15d88661c9435f21d85d90bbd3c297893b64f182323a28092383854617693b909fc0964f08f7e09f8a0e4ea93c623886a20bb93ae20593a22ac91ce443a28a97893b50bbc27e4ea93c61a881e7079809109fe86a3f0aa064eb93c617893a506bc22a0918a0e1e08bae21193c62c381ae1e88a5e06493a6406827e205a81e4e88b5225680da2f4805e4ee99ba68193b632a89aa268897d09fd3a64f188464eb85e2145809214693a2a1a93aa1bd8f6215e82ed06bd3c608a824605b8b8eab393a506ac05e115418f2f588bd03ae70207540ab0fe818d025c0963cb8f1e53c409702a80923c68ec625c8ba22f2a5764228aba2b28a123c78cea4f194da5418a425448d3a237809651f83fa1ef851e12a80da90b80e9025cf1a25c8bca541908a29095122e8a5762ae8cea69f87a226d88de4228a1295d8af63b0a83e) (ReplayFast.packedGroup 6 0x2490aa223aaba3438d121908356a59875e03886a697880c50d5c042039833200a888eaae8d0e344864202490aa54c837a0db84521139fc607a83560299f7614791e1190c0924469bfa082a58e09095b23fb436f0db8366588436f879836e7f643330b58332039841e170e4868fc451f1dd87e2954433300a824f010888e8e9aab9043db7e1139b6900ac10e0108686223802a1fd87fe0398402093a56e0b5424f10083322fb82e5043c02a08a810ea4c805e2d6410f00a886a03980421008686223802a1ff8b523db899628f810d00ac042039840292180421a1888e3d480e60248f1a093a3f23d2a5ae3af8e8209195220b78642528802a17087f2147947d190c54a1708f0900ad4be54b94da4fe802a528424f190824d0b7c402921a54e0b7468701080e6100868608c841e0b5468701080e6100888209182420b5808a1b8841e0649475192c43276946479788cd10c5e1fe8c98d8e8cd42df0b786420c587ee359424faa5824e8904643aa5844e10ca1b5093c44284a40e7093804202486422eb822a45780e5190c24e92b806d093c24e0109c1a2238fb21908242a55464392b85df010809217786863ab911a6fe8c861d4810a057916a9618242115874a5349e1e191864298d88ba19286e22a08bda9658a9a54c8cde4494687177806e402916a3df45df010809217786866f1806e10b822a96a854e37ca12d1a1c5de1a086b21a1a8c6177868297246b31778a5e1ac806e1a089ba44e8abe1c2e6023ec46b32eb822a78589aeaa4a70d1a1c5de1a18f52010809226e89b640b86b27068fb21dca64e1d2871e96a97b62ea9cb29ca91c22d6824622390a2008a39e07e893a5f19b561de870a2858a1e509471f01091c2aaf46b31a180420249bc610b80e51a1c68208a806d1a0c7463ec45e7179a2c1199c6027c446073a5a95917ce48a0058425179c71e114844a88145df0109165140ce5a338875d0ded07e0de9851083cace2998e6101ac1ba297819673f979a2caa27a1ba820e01a894913dc6f6a8fa63d138e68e11a447b0f485710fcc6b240643db63b8605098c9f209843ab5ed8a4d0e0e9de5e895fd0b4df4a80d902a180a49a8c740e30388fe10b0cba245341f30b48f0503fc0fe1bda8ca0bb40ff0b081f20ed8e7e1ba80fe065a5865c882ea19a84b60c2e4c210942eb3148eae0ba88c228941f30b08e7e1c086f207c8e42a6f8826a2d84be1a0815e19942c339f8baa0b0a4e21c086f207e81f2080a8ca3828e422d2a9be2098eae3c0840214084e299091261a0874e45a8746057a27a024a5061d790aa22e877a24c84f90b0c4f63ab82c292184010b0ce7e0c282c213984eea6f8de21bd8196387a08e3118ff90b0c30a39f8baa0e08c460b083da0ea86f607c820223aa89aa6443ab2098a7a24f8de61a043830c283821bd8b4a209a4860f9847a24f815e1a043830c281fa92183e50c2c3ae0ea83820c288ea0fc450313984ee61844f739f8e0a1bd8baa6b781963148e1e2998da9006ce1a385801a22b439301780661408e9214343830e4a4e1088db120888f1a0e0a53626143836c482223c681d21779b1a2f2896a025808e13d8bca2e88bce95d886a02489b62ae8cea5ca83823b045df088828e35243632f2a5de290a692235422302483626c48f3a3c78f1a2f2896a94d822258f94f6665808e09d976221a838392186590d8cf1a6c498463b042236c48f1a611418f02480fe063a536a7881d22e88dc60888246062847a17789b665390aa3a888ba26c8b5a0b090fe012875e6f29be60e08361177c18e088824607c818a371847a02480fe2cca7b2921a3a692b82d6ab182e68fc84261ba8e822fb8e4a45585f29ba839620e8d55088c242088818e2cc86f2129e54a2d6422303f818e1ba82d6090822103fc73615c818e9ec86ea0ed85e603f84a602484ce12e85dd129c5e606386ea03f8b32a79811903fe7b21298d3203f45f3a78a54201d89ea06281163128111179c18e0ed83ce1ba85e6024a5422b3a6ea94da9e29ec8ba209085f23a888b9179c18e0e783cea2a8b59063c18e1a18571063c18e1d6a5363ab82423a8a9e22e8809222e90fe9218c069f99bc9173c54a15180a9170c5ce17985c287245cf173a1d91d6c18e1cd80926538c060b5473726da9e11a1cc06063cb322e88246a2ba606063820919ac66a15384ce2d4466b0248562420818a5be8b5a36480ae1968b3e19a8a4e10a813a19e86b644a83d21df8932656828a540466b2d680ae47c8b3694183d2aa246338149ec28d7a34e5b9a0e913ecc0e42d844e111a069130d4ae28a9a59124ca2a28d9aed11cd48e11ac0aa124846a08c8736966446b11a93e652b94f212484c261694c653c8966415919a53b8b0e38a87ea56d8f0e399446b53c94ae12484c253b8e2a616899206c87a211c8b8e1fa846a93ca9da538449312080ab53c94f612480aa1e486862d6875a3df91961e893e61e994e1124c63253d80a6130a5e25388cb613e93e608a8092)))) (q (q (q (ReplayFast.packedGroup 6 0x529066651a2de1c1a499103c57206380a615a833600d804e34a845a07aa2b20f4839e8c98dee83791224008f8a027892e0f9c9b28c0432b0caa3250f3c0423478c110f0c5720ecc0420198c110e4c04e12682524b691210dfc0561289575003e29609490023e7800d0decd8e8c9436f0ec83150d8c6069f5435b31191850d3c34e014847616443570ca8db635a8a428c5434b3aa8eae9218c5234889b60908bce0cb84261dc8b120df833213a84e61cc8816a7c96fa17380121db8fa67f485c68734333283a4c21e5a4610cbdbc610b8da90c2c18ea3142fb6ff843a73642f309085d50b9cada212a5050ade0728c8843a86742a392ba4860b5a54e0b9a41e0cda32e8c98bf22fd8c1a8bf82a20ed960a0e3a2ae77ca0da014803a22881ea0ad9eae047809a0298f82082a4ea92ca2968ca9d7a859ab5233c80d23d682f2104857e184870697ea2710adc03a07a80520ada3120be90be228a5d6250a1668caa5122338cf21229f4e417a44a3808dda37f8ffe89c906e1b5a39d0bec0524018f8e026811e7aba5d6250a1668a1a3290adc03a4d99fce24a42a3953a4ae8c9a1fa10da16617096050a7cc4618991861d5426b1b985a9085cd129f541fb297a6fe9509b622ca898a2bc41e32eba5aa5728b51053c8463b9854103ec54267d40cf02f8a3a09a40bface949d022df167c484527b5407f029814e577406700a835e3b0802a2a180663878c0223d406700a80663178c563b040673498bf22fb836a024802a2a18ec2a0b99e610986721df836235782b5018eb46759403f00a806224282463df8b7a2db82323ec84262ff8c0a00f8066420a5e216291462f08bd63bd86523924067018824608c802a00fa4961098f7e420a5e203384f2581a645012c04a1d98215012c0aa09d8c6a5d8975e60c975100fc24608c8b6e2de87522428e92a22845a3ec8b8601780660128f7e0e485720ee83ce0cd83d602d808a26c8a4e2ec829e00f982201f80be87582fa31ca32902fcff63ff8fde3f5906e42480fa07880be80392b68ab41e380b92b68ba40bf21680bd03edeae4ad9e4d01fe0de8368d76838403f01f803e7e281fa7e3403f114803e8329e6a7bf885209481e2552407f11680fa114807e8758ff63ff8fde3f5906e424803e21482a28b5a2ca0b0c0464ad403f7d7803e18c42a318780be1b381e278f407f8e3a35e8b6807e7db40fb11682a203e832e81e9ef201fa0550a8e0527bba07601fa01d0a7c5f209f41fb35d9f8503ee1d63ff8fd641b909203e9e5278d9e5a792807f21481e201f40fb03e8d7680640fb21980be35da04d02fc252187829e0a8974e5d486d260c87dd022c24608c8fb23df91461629081018c02a02280be153806270389b620c8aba0d6406300a808a02f854e42082422e8a5e2018a48aa56950ea7d406397880c2018808a00a856a09080be15c83d60f383ba0e89d7a03e86629788ba222e8bdaa7d40fb1058aba2b48b762f1a8b2083861a31940bf12d8569022c24200a808a02f82c203e911a03d80c6139a48a26889962d4881a13e9082978a6a6042827a0a3817e1518132066d3ea17693ed042c49202a40fb921802a02280be09080fa9789352a7d40fb00a80fa2b595ca11740fb56480c71cf87ad02fc24226b89b63ec87721cc874252d80c5022c02a15380fa02f808a03040fb1dc84228e980f76fe80e7446875102fc54e02f89b626b824200a8ea6031d5b20d640bf031854e0178392019850e02f80b6105802a420989e0398d5e2fb8c02324994e2328e1d039c02a1539082017806614380be02d8ef2232a635031c54e00a90824d4a63502fc02a033808b978908100ac09201080e600a80c602283321779bfa446994a1d480f603e80bea07839103ec88e07e8b5a966839103dc04203980c6024802a0cc911a6fe875204285de652808a220aaba3438b8a9f588be09f80f6465850103dc0ce9788585003c0f600380f9022c09200a80e601080c606683c222085de0389bfa0228a5e1d4a81ea5683922128455093c0ae2d6419b00a824e010888e00a80e60249bfa446840e00a804222380e6aae8d1234380c6024911a6fe84da0f8819a2ffa7d65c8a3d62588a95066c04200a888e13683e21ff80e6aae8d123438bfe2fc80924469bfa17792fe9f58b8a08b8b421918585031c02a03980420cc80924469bfa17780c6090994a1ed40c7031802a03980420cc80924469bfa066890a1d4a59a9c7a9ae109808a2ff8d05066e59a06680c603980420cc85de00a841a0c2982a24698b6223430b02480421098bfe3a48f525c88a8e4ae8ac22c9858e2a58dee0f98a4e224a6f1066c02a0108199031c042031802a066c332177810a1bea42255040c700a866203140e3604a489031c0c60cc80e203980420248882653804200a80e6177a4c23a48426a59972273f89b20d240e33d495320398332010809242a80e200a833203188821778309038c53e066a9661d783767f68d767f740c700a80e60108332) (ReplayFast.packedGroup 6 0x26c09a003a33635a803aa1d823d026c6da00e403300e86da00e801e8bb803201980a900cc84600c405f024833600e801e14fa1fe15c80422f28ce2354a32500ecc1200a8c12003a33600e803292ea2ed013c2965274033217a1fe15a885e87f800e8cd84d67ac825200c403b304801e003a3367319cca02a8efa3bba2ee013a6524f982527ac8ebe2cf805e13584ee015803a02486f20b7405f4f9946a04687ba27da81e531405713584ee471a4e2100404f1cb80a900ec24a013805600e91c6a4da88d015c6de02a404f1ec87ce1e694c61aa94f500cc00e8cd91767ac856a12fa16a03484ca837805611685720cd801e4be80ee31c8f9a8c98f6611e803100ee5f60604033574a2b1007c01e87f803200e801e87f800e8cd89ee0138f7e283813613f8f6e77d404f00e800e8cd89ee007a1fe55e813677d403b0078aa287f403304a9eb1007c00e8cd801e0108c128cf8bce0da80327ac811e77d83ce0f585620d5a32500cc4d6ad8401f003a33675ea16a007a0de0aa851602485720cd80327ac812e047848677d9b7619d83ba15aa3268aca03e1348c7230aa2ee91a8252216861e3fd8ffe42487d61f783fe1c68ec60c1928a4448e2e00e8f1a372a52a3b5403b088a33d00cc00e45da335007c00e8cd90f677d801e4c9811e7ac401f003a33643d8bea77d400f007a31605d80c6003801e8c583be8ef401f026805e77d801e87f8a12013800e04d8112275812203c9416509885e0a282968bb93ce029a6ea26483221e8a0de2be8b8e2d7834e44b803200e9e2103cca12007805e026811203c81232759df687f81368ac868e07a94ee029820aa96816e52387a290294f1044c05e77d801e87f813602681128ac81ea06380a5044c01e0038d2a160831503cc00e34a83c60c5409b0179df6007a1fe013802a04d8c128cf889a227836a025934e50b405f003801e87fa6b20de401f003805e0079df5017c3b2003805e932a0de014804e15c83b60efa2b28c981ea15a845a12e84b63059eb28bb900204783923e28006026405f85a805e0f040c70b5800d017c00e0179df60ef838e837848a26c83f5017c00e007c3ba007404f666800d007c3ce15c400f80f800e007804e0319df601783367319cca720a3260d183720b1a0dd031c3760d98342031404f024800e013840287f801e80f9cc673289b28c0804603c84de139a0de0449df604d834e0778d967d4a33e268802a0d885cd044c05e06a96262d6a6be04440f31009cc67328751013c04e0ec8569013e03e0139df600d801e00382a611684c612e84ce837a16a31da44a33d8ff63f789b28c088a230f91120b38dd60ec80f28b785728ac83ea65185ea3119f528e7916a915893e46e859903cc45a0139df600384c6837801e26c83b203ca33e361847a8c940f3010847a0fd404f003805e007804e8c983d6720404f00380f28ac804e34a832a007a03e15c8fd20e8a2ee83791923fd89b23f782c28c040f334a832a19d40c787fa326987a0dd007c01e77d8d2a031a32603c801e77d800e8c58d2a0488177366a1fd048c32a12e856d03cc4020ca9b75031cd8a8c5404f80f994617a9f5205781a9007e31603ca1fe547804e732800e12e9cc67758d2a007404f80f800e987a0de0d0803685a804e07aa2b20f483c1013c48a91290023e2805251c401fab8910208e9085003c00e87f80f27ac800e87f801e77d812280f836600d804e1009cc673280c6074834e026a0de3e18fde26c833a8c0a2b230f8d8e37782ce8c9a33a65185ea3238c467d4835a1898215031deb2003a1fe0079df6048a03e0d98036013840234a9cc673280a60b289b28c08c3e07aa2b20cea0de2549f463fd90b205d80f609089a2031850d05de3027d48176495433b003a1fe363a3260eb8d969f9802a8cf42cb87f81220d9804e11f8d2a0b28fda3f7a4ea40e8952157a0de0c5a1fe1a3885e2ada2ed0b1c6568ac422f4de803d007c00e87f801e03ccd9a8c5401f0038d2a03c836e03c8336003840287f9eb280f8d2a7319cca83780562548ff63f782ca26c80f6268a302143804630f80c61cf9f46007824208ba7aa10240f3003a1fe7aca03e03ca0de015833a2548ff63f782c60b2c2ca0f942c780f800e87fa0de0ce9eb201589523fd90b21008d2a7319cca9f989b203d89a28c0850e0118c3e03188c622f890e019813d03cc00e34a82c60c5400f34a800e77d832a15c80f20f58ded0cac0420f3a33e0f5832903cc00e77da03e6dd857219da3260e88c2a007c3367aca0de8a58ff642ca2b280f9cc673289b2268a30201188c64959f462438a6e8b785ea6519f520578de616ba5ee9f5a9f6115873a9288efd003c0867ac83b277d811e80f9eb210385720cd801e03c856a11684b612ca2ee003a0dd03cc03601380f1007c33680f80367ac804e85a801e03cc9c2271a31626c8a4e8c0890e30f9ff5007c496034833601ca03e00d804e0a9837e03ca0de3e68f960e9839e923801e933a3268ac92b6)) (q (ReplayFast.packedGroup 6 0x2680be01e8e8a3a0856a0358bca08882363aa88b203789ba26d8e7674d8ac22cc82b619d83d21bda48218f846204283de3df8fce1dbaab20609ac228a9765035ce8a02680be01b807a02480cf028876e1da80aa6a99aae28e8f2a0ad89b608d40cb026806e01e809208889fd026c0be01b807a02480ce3ab8ea6026832e17387125d0975a199409b03580ce3a98eae02680be01b807a024857215a867611e833626b89ba25f8f562e880fa1ba82f2212a86a115982a041863e97d811a9a9810a1db80ca099411b01282d103ee9e21bd40d702480ce3ab8ea602f89e24bf806e0cb856a70380d503cd2d63d540d736a8ad62b48c3a076aabd033c0be01b809210080ce1df847a0358ebe8fc8bb9035c092100806e15c80ce1df83d6196847a0e9809a10a80be01e8ea23118f5644a840215a8572063850a03581262a98fd245d8fca4628d1607040d70fc80a9033c40202680be01b807a024856a03580ce10a84023628da214d800e03c876e05c8fa5035c402024806e15a809a10a80be01e80d6aaa84023628da214d800e03c876e1f180aa28aa5f640840d7100809201b856a026842a02f807a03e8996041811a03080d6196411b368800e1db855619e40fb042876e368800d032c10a09e828e656409b02f806e01e80920328ba22f08a4229280fa26d90d226889b2026818ea07804a003812a1df811a35d8535046c56a1168ba203c917613287c60468396196893e19d811104ad0d211e912a142893ea648bf63118e75012c76e1da804a585411b00383ca37a88f1026c06e03e856a0328a420268fc503ec9b610040cb01b807a3d540bf02f814e02f806e46340bf0248ba202f806e01e80ca100842e26d8ea696a825e063822a97896fe0818a3602a40cb01e806e15a80ca290811a02aa9e203e8205046c09201b80ca01e856aaaa989e29085ce15580c203e820667a82be57740fb29080cf4fc9865032c06e032949667b818e45840cb978807a024806e17380ca1c3818e03394a617694a1033c2721768a09032d9ea524818e0a395e102fc06e01e80920328ec261180ce27f89b615a82b603e8a3a28b9492aaa80bd032c06e01e80c603280cf0338f4235c40cf18e99f5032c09201b80c608d89fe3aa89b626b82b6048884a15a845604180cd031c06e01e8092088984608d406f01980c60248402010823601b8e8a01e8159031c06e3a2806601e80923a980c60568cc5031c06e3a28eaa3a080c639d89b61458ea6019807a02481b60469e162d4816a05480da05682b60328cdaa048a3a4389489046c06e3a28eaa3a080c639d8066161806e3a080c606d8b8609195223a28eaa39d89b622c8ea62df8b6a2dd806601e80922d6818a47c890605682b60848106a9e8a0221085663248a6214940c701b8b863a289ba26d8ea63aa8e822df8b6a2dd806601e809221f8246153a4820318b060b685b1031c0661bb8b5a062893a159815a04182b674d821101bc06e10080423ae406f019807a02489ae0318bae2db806e3ad811a05681232db9c5e0cf411b3f2a55e1f987e29619a15031c9ae0318042048811a3f28232a0787e61f8aad5048c84a08a854e2c881e254395b2a31887e086411b03180423ad89ae212a49a26e89b6349806601e8092048831a0568daa7be8586009811aa538e5a0f74123048831a9f54123926845621f8042019812204a815a7be83de2468e59056c2f6275412b215802623e897e25d9a9a9d09059048c3d23c0885633840c726b89b6019809210b832ea078f7e00a889e028858e1bb8026338831101ec09239f807a3d2836aa52a73e40f88066d28d222308f0603180a226d889e16386eea188311031c07a40f8802159887e5e98f4a9cf85a6a528e7e2ea89ae212811a5cf80c636a827d046cb420938301031c07a40f88060da858501ec09201e840239f832e04680c626d825e26e89ae10b8baaa07884a4b88f6242096fa60a893a3ab867a14a8cc5046c0c6024807a10089b609789ba26b8baa39f832e21292e242096fa01a893a2cf8f6a19e8e0614a876e27f8eae5d0a045031c07a100809210b8baa39f942101ec482048812a19d815a15c839e0f4856a0468e7e2ea96fa1aa8b5a3d881660318d2234982ea60a8df62f898ee080820e01e40c72d68d9239f8ebe19a802607e824629380c5059ce3638fa6fe22c8669056c98e15a412b15a8122120811a39f812a059882e05681b209b8ac645d8f15059cb3e5be990a1ad8696141412b024856a120811a44a8d220ba898e5be86aa3e4412312098c215a411b39f856a15c8826a8fa8ca47186c9045c1163b69f41006c01a1bc41170459ee61729ff1045c5f65c4411346e867e4ac866ea608ae6059a4323a640f31348d69031c8d661b407b2418af201e8ca5026c02206f8116017c1be133962500ec6821c2403307f8e39007ce5282c400f003a33600c809a13a84d2100a1fe00e805e00786da031a33e3d485ce02440c71b68f1a0258222a0b942e107a975) (ReplayFast.packedGroup 6 0x9f081b298994be08aa64e2ea8e7e05a8f7e0988f620a3857a1d88f12726a25208499f109dd52607e952e8ee829608a80a6a4c90160e180da1e886ae54441bf1d983fa146a10d054cb2e25d404b06f8276054402b00a80490a9c02a19d401b00a80190a6c02a0cc429300a870d03cc02a03c428f00a84e101fc02a01f428700a83ed0a0c02a3fa40ff00a80fd063c02a063427f00a8469060c02a06040ab00a80a909cc02a130426f00a82ed088c02a088426b00a8471099c02a454425f00a926d096c02a3e9424f00a8e9d092c02a3f4423f00a850908ec02a3de421b00a96f9085c02a703421300aa419082c02a1bc420300a857107fc02a15a41fb00a94f107dc02a53141f300a93e507ac02a50541e300a99ed077c02a6c241db00a9751075c02a53941bf00a963906dc02a1c041af00a948d067c02a3d5419b00a883d05cc02a20d415b00a9469054c02a5d7412b00a86fd049c02a0c2412300a86f501ec02a2cf402f066812200b81269ec807a05481229ec807a056a652207812a00b4127066819e00b815a048830e04980be048415b048815a01e80be05c415b05c802e048815a15681d69f08fbd056c02e05c815a05a829a00b829606b415b00b8f4205c815a1e1868a1d8887a0a6909e541829606b910e26481f505cc02e06693ea06f8171067c19e553415b05694b2078815a048802e9ec81d9066c02e0a2812206d8079048c02a048802e066807a063825a594419b048819a542415b048815a54281de078c19a01e41df00a8122056818e594825a00b41d700b855a14c946d056c15a95ea7b200b89de06dc02e09ea7b206d415b989802e01e829a0a293e9048c02a048807a075802e05694ca063828e586415b077802a00b855a048807a0a3815a178818e578415b048815a01e41df00b950652486b6079412300b8bb204841d700b812200a802e06381d606f8fc2076d6020a394b106fc02a06381bd075c02a06381d606fc19e06f41d700a818e00b81d6578828e52441d700a818e153881600b81d656f81c263441d700a854e205818e38c802e32681d631b828e51b41d700b81c31db809106fd54e06dc02e0a080a5033c02a08c8e8a3b1854634e856a35a9c8e880a5aa1d48866957a45e033419f00b8aaa09e802d066c29a00b41730a68079056c02a00b818e27e402f00a802e01e815a5d38286538415b00a802e01e815a6bc899258c8292538415b00a94e200a802e01e815a1199afe6be829258c81720e184ad05cc02a994878200b807a2e38e262c396122ef9a9e44c880e44399ea4a59a55056c02a6be802e01ea62669594e20a496322649af2019815a44c910e4a599e900bc02a063963200b974e09d94e102fc6da39f80bd00bc02a3df854e063973e00b8f1a088a8822f395662d48c366d4402f00a818e58c9afa67a802e6bf81726a789da695a86a072996a90b80da438809105cc02a67a818e58c854e5cf822a2e88e8a205996a34f872a6bc816722e8bd900bc02a06396326be99ea1af8f7e989802e69586f66a78f6215e8f46898415b00a806601e9af219e8b5d048c15a01e828a0a693ea9ba899203687a20e186ae048415b01e829a3ef407b00a9af601e8622592407b00a9af601e81665db407b00a9af66cb807a6ae89929948f7e2f79b26704a402682816e6cc81d6ab3919a2d190360c9407b00a807a5db81666bd407b00a950205c9b3239f9af608a9a0a1d89b2e1ad807a661a7c2067855a0488a4e056a2aa13da1f501ec02a6829af605c9b326cb86b61d889d65408e7e1c1878a14b887a426909e415910e0669a6e072882a3908aee2bfa6c68a88d6e01ea1ee0ed8f79066c02a6bd8762275a7da4a5964a2649b2505dc02a1c1856a18241735409b2e00a81726bd81760a0976d05dc02a6bd89926c99c1203a816905cc02a6bd828e59241670a09501056ca2228a9501054c29a4fa412b0a694c9049daba0a59619048c02a0489b1e06396426bb828e53e412300a9aee0a694f9046c02a2b5911a15a84ba9d4410b1098401041d99610040d72c080e9019c02a3c69b1239f8eb6019a486000406700a8f1a6c48e7e6d28eba34888c207c8771010d08200ac02a019972aa0b8772a37806601080923a2a82e96697ee40287e6105a4c2349834a0578de60d789ae75e831a97589b69fb826aa0788e67469cf21689bad019c1060004043035806601040d7041800270681b501bc10a035806e81240d7035a951042c012035a245037de561149ec9010e82e01040cb003997e8cc406f112800d010c04203280023ec80de000404301097c2010809201ba94a3ae8e86109815a08d406f3ec806d041c02a5f040fb03e864a77040fb110844e76340df00a9995033c0ce110843287940d7113864d033e10a113a14d032c2d600a8d35031c28a53540bf3df89b626b82f1026c0a604c817e09e8199000c06e01e8222031809a0328eba02f806e01e809226b8122033a81e0be8001031c09a03140cb01b80920328572))) (q (q (ReplayFast.packedGroup 6 0x1dc05601d405b9218ebd015cfb210997223af401b006809200182d608080023ec8d4d006c072029805a033801a06e809608291f200b8ce233080568ab409701c80a6016801a00185b69f0809205d940501cc00601c8e7e1538b521dd8077ab1800101cc1d2010805b0138005015c762053401b00680a607d800601c804f02faa39006c1f6001818e535804e52a8afe006404f07d818e53580ce3cf828a4f8816a3df899205b8f71006c28a4f840070338006013805a02a801a0a293e2264a6ea0e187a20368d01006c0aa12a804d001c04e006805a00180aa0a580a62c3814e02880ea1e8404f00194d6006805a02a804e02980a21e880d6053404f001949e00181d201680aa53586c617880c614581b251e860a024401b016800602a80ce00680561e8899202986c6013807653580c617881b2148407700680561e8899212a80a9013c01a01587a226480a6001804e02a4057006822a033800602a824605b814e2c0805a389809600180aa03a86b6381a7e2535401b00180aa027805a03380aa00687a22c080ea01d401b06080ce001804201590162a481960518c620668b6e2e08b86086801a0058115031c0aa914805a025800652e94d60698f35027c0c64f84077001814e02a40730a594d5016c00602a952a12a805a4ff8006019952a02a899205aa6ea3df83861e8816e062951606a845601d80ce1ada40a0e08a122858caa927802d016c00654a828a02a400702a818e029827a06380a602a80ce08886c6001805a530817e537854e3dfa6caa1a878263c8072a1d8bd200b94a60648cb61d8aa4e1e84073a1a948206380a602a80ce1b18222545a5e2024802e1d98b4d016c00606380a602a80ce1b1805a07994a9016c18e02980aa03386c6389805a31b8072a1a81e6519407306380a602a80ce1b181824f88e7a101809d016c0aa214805a01c93e21d893d901cc0ce06380a6a1a80725198d3e60e809f978802d01cc0ce06380a61b181e5016c00602a94aa1d89485001c18e02980ce08881a6016812200193e262f93d9001c612016812202a886e91480ce088818e02980723df816e027845a02480061db9489027c172153400738a81a61b18b1ea148b5662f8e7a70c966647391d21018cb232b8fba6db90ee45e802e07b82560d486362cb80524488dda2f18ff64008a1244791123e28f9e3848d2e0278a529b78dca0018faa33b80ee274412302a94de1d894a5016c0aa184818e029805a05f94de1538f7e05c8fc605794a60488691016c0aa06380a60338b1e184a4521a68e2a06986c60888c6e024854621e909a427905640d92ee44383523b88c7e01699669848e71028c1962ca84a5015c056028804204a9015051cb2a065a9fa29c412b2e180422a49cfe3168196385821a318a45629e820a19740a301580aa0708219015c05604a80a237e80422a487a2381821904ac05637eaafe06380a602880aa1b1812a4f38cba15481b68ab91da876412b05180a9028c54e02880a6208882e205812a503942e504ab5e276940904ac82220ba7ea02a80a209787820298f3a154a5c22ed40a301589921e88e0605a405701580a2056931a1e0854d028c15a01580a206e81a204a8552080a1d9068c0a2015818e06894ba0a293dd068c18e056805606f81a24fd879a4c641a305680562c3828a4ff8cba1a687821e181a24f841bf1e79319056c05605693ce0a2827a509818e029415b056942e028940e01581ba06f818e3e894265048b0e59941bf028940e015815a50b879e3ce81ba029812a9dea2a22059411056c05602881be4f3815a9f084aa50941bf50381ba0a2879a509818e02f812a8a840a301580a2063a86a02990ae015a86a06f931a4ab81824678232414824605b824e183809106fe8ca028c05606f81d60288e4261881ea08a81ca9f0823a98f41eb01581be4c6805606f821a07580a239098623568d2a09b806a1e8805607c878e07a94d632e81a107cc43e4bd41eb0a28055028c19e02841d71e0931906fd426015a86a16541bb1b086a250341b3a1a8041015c26a02a8e4207a8cba2ea81ae1ae8056734a2ba8cb81b633881ba0638b3697f894e096a31d015c1ea06b86ba02a88263908cba06ca2ea8ab81b6994818e07c98623cc8eae09480567ab41b32d28f01068c23256e80921aa820230c853e87e829e881415b02f854d051c18e05140bf02f882606c826902fc0be3d1818e02981b207c815a06881be07d81fa4ba81d507ed0122f2802d06fe3c609a41b306380a603386c61b68d1aabf8dfa02f8f463ce827a0b88bca2f3995a34a8a1295940cf02481b206380a607e80ce54b81be536827a4fe854e20b947e07f860906fc1b206380ce54b81fa0c38131033c1b206380a62e881fa025809208481be52f869e09e93fa153822a2f994da2058e8a38380ce54441bf02481fa098854e3f0a86a9b2824a536877606f947d098c1b207e818e04c421307e87821ea854e4fe41b307e95268ee82760a580a62f794da) (ReplayFast.packedGroup 6 0x9c01e07f84ba12d84b208083361989d7a011802633f8d2626e89ae3ec8eae08ca4c218ba4ae17f802a00e820e0f5874d00add126e99cba73d9c167429cfa17e8955009c01e036a48600781fe12e8202001804600983d600a800d009c01e07f84b612eab02198804600d804200989aa0bca5e29668bda451402700f8026003403707f84b60639d7a08081fe06784ba3c58ae64de8b5900ac00a04780dd007c02a011820200083be0ee803600ba4ae013a41e007800d00ac9b626c800200a805339f805900ac05200a8a4a067402b921805203ca3f296b82020ee800e07f8516067818ea31805e290801b00b802a0818019014cec2014a48608d40536b78221013e1968dd84428c44047011802e28d8005011ca1208080360009d7a1988046013805225f80b622f805605489762af8ac61d4a5aa9489996469819d015ca1200d80020808046014897e02d88be02e82a60139d7a61a86620018aea2b98ada1d4a5aa94884b612ea8b2469a68208f851237b805609c8a2a07687ce07740571db800601f8a2a1c94053080804e00d80021989d7a0f58cce332914a07f84b63c5805225e82e6941899a92280e216788ad014cabe2cb819e33a9729013caba2b381c5011ca1200d800208089ba0118a6a0468455011ca1200d800226e999626a88d21988216a07805500de41e08083ba0ef897d007dd9e110801d009c97e00b8ae20078452018401f494a36d004e21624ba221003c0460038012009801e92f804e080838e0208035011c012007802692f8051003c01e004802692f804e26d8012007802692f804e07f84d2116894275e82020e3833600386160119dea7659d7e77c88a230b82ae33c80d231ca1c23fda4ce42c91121048dd61c18716921a48277fa51275040470048026007a4be01382020e3894207f845a75e800e01c8615009c0120099d7a00040270048002011802612e81fd011c01200084b21dc848e46b4027004801e009804e02f89b6003801e029800500dcc1e0324027000801e00482020cd83d20e9802677a9d5a77e9dd275f804630f81fe12e9d327d185ea17b85ba7509dfe7718c46961916a090893e04040270048006000801e07f84ba02a81fe12e8006009811e793402708083360f483a607f845a12e802626d800e001808e9128ff63f7aa560479b966e69e9200d85ee16e9eba7a2916a26899d9023c11e799403700d9ea67999e9278e8c3e91285ea9cd4027009800501cc11e001405326d804d007c01207f89b2001801e12e809a009c13a0479ea9007e41e26c800626e865a04e8429004c00602589b60018c7a009801e01480120e6800e03a932601c40771528005014c00671a8136043401f001854a71b4013009800600380760398c7a04da54e82ca10e03a89b200180a2014802e007848a292a2023ba801101dc02603a89a201d40531528225009c00642a81364469bfa10080260358005009c0ea10089b2009802e02890aa82c87fa6fe911a014824219888b9014c00600b808e7f284024469f1201485d2180a1ca1798de6031a456a1699963a883a9014df120149fca00d8402003aa563f68fe693a8fae061970a05ea8a2872814a3118de60aca20231da44a0bf845a12786129099acd031cc467f285d2918a1c9009c0ea1009bfa44689a22928012198a7d600980c503ac09600140e776c843676540db1988ebd01de81e01da521035c7521378c7902fc45a07f40a703680a5020c0d603980be75e808102fc0e626d800e02f80e9020e49202481fe11680ee2e18e8a3a88e82020845639f8b6a26d800e26c861600180a60478b522428b5a02f9dfe774815601084d2395811203f408326c89b600381fe1168202924800635e8082a4b802e2d48246029a48202f8cb607384d203fc28611b40ef26d805902fc0be00140eb0298005039c0d602481fe11684d626d89b200382a2036cd7677ea0e237aa305035c0920018c7a001854a26d89b200380720898eea94e801d01cc0728808da68ca40a376c80a287e40cf0678e7e3af409b77b812e74c40970258099031c216010819e08aa79502fcd7677e80ab0479eb5029ddf20479ead028c92e87c409f15d8281026cdae87d4097050813677b407708c960501ccd8235da1f901ae1f21c8a21d013c97e058802d006c2920784007024800608c82463a2806a00681fe16f815e961880a97d845612fa9ce013819e6d28299013cba2063a6365cf8165006c00608c824601aa4863a2834a6fe911a2e288ba26584fa00680aa0138259006c00608c824601a834a9219bfa3a2911a22ea82e100801a01c815e1cc8456a2780fe067818e2f6a63501cc00601a8232091834a921911a0c78e8a0068db26fe8b8a265a82e067818e9788546026406b001a3f25fb82320918e8a0858daa2b48a6601c819e349907a1dc81fe01a40730018232091a3f23a297ee0858daa2978a6a049406b92b842d006dbfa0398401001c00601c80a6025801a39f81ae09f806a01d409739f80a2)) (q (ReplayFast.packedGroup 4 0x6fa401b00589b69b38009005c01600d801e6538ea242a911a0028f462e8800e001818e978813604e84fa26888ba290a81e08a8019005c0360078106611800b00d801e019800a27f972a01b80327258629002c036005800a3ab8d220008d2626b87720678baa56e83da1a08a75002c01600d801e44684026fe821e00d801e1009bfa44680168fc8e8a1d4803aa07823297489a2002403b6fe911a100875206795ba206835a632401700d801e0058e863a98109005c036007803a003800644684026fe90aa042a48a9f5a522005813608a808a08685f636e403b00d8fb2000403700a97c20038006007a4ae953a41e92180fa3088ebe55180ce292802e24b813601a402b198aac5004ceba3b08e863a2a486042400b25f802e003800a00a80122489dbe1119d69004d0a6886400b25f802e003800a00d893241c801100dd096003400b247892e002402b819844688840270018132012401f0078662080802626889b6665848e12c84ba085884a00a84562b3822e1d3402b007802626d999612384ba268866212d84b203689b20809d7aa07916e9f584262fc8c0a00aa85a387402b04f80b635e8f16067402700786620118026665972a08c8bce0199d16746a5a9) (ReplayFast.packedGroup 3 0x198800a0078002006911a03d800608a97b624da5222138db22058fa2008826616789ca60680c213789160f84007000801200280da37e800e3c68086001803e0638b5a01e821a02b80b2027802e14e86ba0aea9fe33091aa4038389006c02a00440170008b6a0164013000801e1008052000801e100800a411800e06780120638026002818e9788869004c00200782dd003c01e0048003002800600780023ec89b626b8076003a81e5729c7a04b9b8d003c9b6001a29a71f812e6e4400392b8001002c0160028ba200d800e001801e00089b626b8fb2006802ea078a3671e8446))))) (ReplayFast.packedGroup 0 0x248006000801e0059bf9001c012))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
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
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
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
  have Z800:=zl 15 0 [14,13,11,31,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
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
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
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
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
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
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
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
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1918:=zu 36 1 [37,38,44] (by decide)
  have Z1924:=zu 36 1 [37,44,52] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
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
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2451:=zu 47 0 [45,63,15] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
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
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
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
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3226:=zu 62 0 [60,54,30] (by decide)
  have Z3229:=zu 62 0 [58,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3403:=zb 8 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3472:=zb 15 3 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  intro h16 h56 h70 h78 h81 h90 h94 h102 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u69 := (R u102 (R u78 (R u70 (zu 5 1 [4,13,37] (by decide)) 70) 78) 102)
  have u72 := (R u102 (R u78 (R u70 (zu 5 1 [7,13,37] (by decide)) 70) 78) 102)
  have u66 := (R u102 (R u78 (R u70 (zu 5 1 [1,13,37] (by decide)) 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 (zu 5 1 [13,21,37] (by decide)) 70) 78) 102)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u38 := (R u102 (m.sepC 37 (by decide)) 102)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u102 (zu 45 1 [44,37,61] (by decide)) 102) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s36640 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 18 4 (by decide)),(zp false [17,24,54] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1057,(R (R (zp true [7,19,21] [] 0 0 (by decide)) u72 72) u86 86),Z1057,Z1057⟩,⟨Z1607,(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),Z1607,Z1607⟩,⟨bk113.1.1.2.2.1,(zp false [17,63] [46] 0 1 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z344,(zb 41 5 (by decide)),(zp false [18,54,63] [] 0 0 (by decide)),Z344⟩,⟨Z1195,(R (zp true [7,35,47] [] 0 0 (by decide)) u72 72),Z1195,Z1195⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [21,47,62] [] 0 0 (by decide)) u86 86),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.2.2.1.1,(zp false [39,51] [40] 1 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z607,(R (R (zp true [7,25] [32] 0 1 (by decide)) u72 72) u90 90),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z607⟩,⟨Z1327,(zp true [11,26,35] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨Z2044,(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),Z2044,Z2044⟩,⟨Z2956,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),Z2956,Z2956⟩⟩,⟨⟨Z962,(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z962⟩,⟨(R (R Z1465 u90 90) u124 124),(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk43.2.1.2.2.1.1,(zp true [31,38,47] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3255,(zp false [9,20,23] [] 0 0 (by decide)),Z3255,Z3255⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 24 0 (by decide)),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk1.1.2.2.2.1.1⟩,⟨Z1104,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u72 72) u86 86),Z1104,Z1104⟩,⟨Z1624,(R (zp true [21,22,28] [] 0 0 (by decide)) u86 86),Z1624,Z1624⟩,⟨bk113.1.2.2.1.1,(zp false [20,39] [40] 1 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R u16 Z373 16),(zb 47 5 (by decide)),(zp false [20,27,33] [] 0 0 (by decide)),(R u16 Z373 16)⟩,⟨Z1215,(zp true [11,14,26] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z1863,(zp true [22,26,47] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R u56 Z2797 56),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (zp true [7,62] [32] 0 0 (by decide)) u72 72),(zp false [23,53,57] [] 0 0 (by decide)),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1388,(zp true [11,35,38] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨(R u102 Z2077 102),(zp true [26,28,38] [] 0 0 (by decide)),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨bk107.2.2.2.2.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z992,(zp true [31,38] [32] 0 1 (by decide)),(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),Z992⟩,⟨Z1507,(zp true [14,28,47] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk45.1.2.2.2.1,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u56 Z3284 56),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨Z139,(zb 29 3 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),Z139⟩,⟨Z1159,(R (zp true [7,22,62] [] 0 0 (by decide)) u72 72),Z1159,Z1159⟩,⟨Z1658,(R (zp true [21,26,28] [] 0 0 (by decide)) u86 86),Z1658,Z1658⟩,⟨bk113.2.1.2.1.2.2,(zp false [23,51] [46] 0 1 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z484 u14 14),(zb 55 4 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),(R Z484 u14 14)⟩,⟨Z1267,(R (zp true [11,21,22] [] 0 0 (by decide)) u86 86),Z1267,Z1267⟩,⟨Z1887,(zp true [22,35,41] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u56 Z2844 56),(zp false [3,18,39] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u16 Z785 16),(zp true [14,26] [32] 0 1 (by decide)),(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),(R u16 Z785 16)⟩,⟨Z1412,(zp true [14,19,26] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨Z2197,(zp true [26,38,62] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨Z1008,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),(zp false [39,51,63] [] 0 0 (by decide)),Z1008⟩,⟨Z1572,(zp true [14,41,47] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk109.1.2.1.1.2,(zp false [3,53] [46] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3351,(zp false [17,18,39] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),(zb 34 0 (by decide)),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R (R Z189 u66 66) u72 72)⟩,⟨Z1179,(R (zp true [7,26,62] [] 0 0 (by decide)) u72 72),Z1179,Z1179⟩,⟨Z1746,(R (zp true [21,31,41] [] 0 0 (by decide)) u86 86),Z1746,Z1746⟩,⟨Z2648,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z2648,Z2648⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 62 0 (by decide)),(zp false [20,57,63] [] 0 0 (by decide)),bk107.1.1.2.1.2.1⟩,⟨Z1311,(zp true [11,22,38] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨Z1996,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z1996,Z1996⟩,⟨(R u56 Z2860 56),(zp false [3,23,53] [] 0 0 (by decide)),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z904,(R (zp true [21,31] [32] 0 1 (by decide)) u86 86),(zp false [27,30,51] [] 0 0 (by decide)),Z904⟩,⟨Z1431,(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),Z1431,Z1431⟩,⟨bk107.1.2.2.2.1.2,(zp true [28,35,62] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(zp false [6,30,53] [] 0 0 (by decide)),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1029,(R (zp true [7,11,47] [] 0 0 (by decide)) u72 72),Z1029,Z1029⟩,⟨Z1588,(zp true [19,22,31] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨Z2478,(zp false [17,20] [40] 1 0 (by decide)),Z2478,Z2478⟩,⟨Z3439,(zp false [17,23,24] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 20 0 (by decide)),(zp false [17,27,30] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z1068,(R (zp true [7,19,28] [] 0 0 (by decide)) u72 72),Z1068,Z1068⟩,⟨Z1611,(zp true [19,31,62] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),(zb 42 3 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),(R (R Z348 u69 69) u72 72)⟩,⟨Z1200,(R (R (zp true [7,38,59] [] 0 0 (by decide)) u72 72) u124 124),Z1200,Z1200⟩,⟨Z1840,(R (zp true [22,25,31] [] 0 0 (by decide)) u90 90),Z1840,Z1840⟩,⟨bk113.2.1.2.2.2.1,(zp false [39,57] [46] 0 1 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z614 u80 80),(R (zp true [7,28] [32] 0 1 (by decide)) u72 72),(zp false [23,30,53] [] 0 0 (by decide)),(R Z614 u80 80)⟩,⟨Z1360,(zp true [11,26,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2049,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),Z2049,Z2049⟩,⟨(R Z2971 u62 62),(zp false [3,33,53] [] 0 0 (by decide)),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z970,(zp true [26,28] [32] 0 1 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z970⟩,⟨Z1471,(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),Z1471,Z1471⟩,⟨bk43.2.1.2.2.1.2,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3262,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z3262,Z3262⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 25 1 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1113,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u72 72) u86 86),Z1113,Z1113⟩,⟨(R u16 Z1628 16),(R (zp true [21,22,41] [] 0 0 (by decide)) u86 86),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.2.2.2.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z429,(zb 48 4 (by decide)),(zp false [20,27,54] [] 0 0 (by decide)),Z429⟩,⟨(R u56 Z1219 56),(zp true [11,14,41] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1870,(zp true [22,28,35] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2831,(zp false [3,17,23] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R u16 Z732 16),(zp true [11,22] [32] 0 1 (by decide)),(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),(R u16 Z732 16)⟩,⟨Z1393,(zp true [11,35,62] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [26,28,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3065,(zp false [6,17,30] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨Z996,(zp true [31,62] [32] 0 1 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),Z996⟩,⟨(R Z1514 u94 94),(zp true [14,31,38] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk45.1.2.2.1.2.1,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨(R u126 Z3306 126),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨Z160,(zb 30 3 (by decide)),(zp false [17,57,63] [] 0 0 (by decide)),Z160⟩,⟨Z1163,(R (R (zp true [7,25,35] [] 0 0 (by decide)) u72 72) u90 90),Z1163,Z1163⟩,⟨(R Z1673 u94 94),(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨bk113.2.1.1.2.2.1,(zp false [23,63] [40] 1 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R u78 Z492 78),(zb 57 4 (by decide)),(zp false [20,33,57] [] 0 0 (by decide)),(R u78 Z492 78)⟩,⟨Z1279,(R (zp true [11,21,31] [] 0 0 (by decide)) u86 86),Z1279,Z1279⟩,⟨bk45.1.2.1.1.2.1,(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R u56 Z2848 56),(zp false [3,20,27] [] 0 0 (by decide)),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u16 Z795 16),(zp true [14,35] [32] 0 1 (by decide)),(zp false [24,39,63] [] 0 0 (by decide)),(R u16 Z795 16)⟩,⟨Z1416,(zp true [14,19,41] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨(R Z2204 u110 110),(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z1017,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),(zp false [51,53,57] [] 0 0 (by decide)),Z1017⟩,⟨Z1576,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1576,Z1576⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [6,23] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3382,(zp false [17,20,23] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zb 35 1 (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk1.2.2.1.2.2.2⟩,⟨Z1183,(R (zp true [7,28,41] [] 0 0 (by decide)) u72 72),Z1183,Z1183⟩,⟨(R u102 Z1768 102),(R (zp true [21,35,38] [] 0 0 (by decide)) u86 86),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z565,(zb 62 3 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),Z565⟩,⟨Z1315,(zp true [11,22,62] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨Z2020,(R (zp true [25,28,35] [] 0 0 (by decide)) u90 90),Z2020,Z2020⟩,⟨(R u56 Z2866 56),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z908,(R (zp true [21,47] [32] 0 1 (by decide)) u86 86),(zp false [27,39,63] [] 0 0 (by decide)),Z908⟩,⟨Z1435,(zp true [14,22,26] [] 0 0 (by decide)),Z1435,Z1435⟩,⟨bk107.1.2.2.1.2.2,(zp true [28,38,62] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3229,(zp false [6,51,63] [] 0 0 (by decide)),Z3229,Z3229⟩⟩,⟨⟨Z1033,(R (R (zp true [7,14,21] [] 0 0 (by decide)) u72 72) u86 86),Z1033,Z1033⟩,⟨Z1592,(zp true [19,22,62] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨(R Z2486 u80 80),(zp false [17,27] [40] 1 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3465,(zp false [17,23,39] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 20 5 (by decide)),(zp false [17,27,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R (R (R Z1091 u69 69) u81 81) u86 86),(R (zp true [7,19,41] [] 0 0 (by decide)) u72 72),(R (R (R Z1091 u69 69) u81 81) u86 86),(R (R (R Z1091 u69 69) u81 81) u86 86)⟩,⟨Z1615,(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),Z1615,Z1615⟩,⟨bk49.1.2.2.1.1,(zp false [20,23] [46] 0 1 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z359,(zb 44 4 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),Z359⟩,⟨Z1206,(R (zp true [7,41,62] [] 0 0 (by decide)) u72 72),Z1206,Z1206⟩,⟨Z1850,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),Z1850,Z1850⟩,⟨(R u126 (R u102 Z2768 102) 126),(zp false [53,63] [46] 0 1 (by decide)),(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z618,(R (zp true [7,35] [32] 0 1 (by decide)) u72 72),(zp false [23,39,51] [] 0 0 (by decide)),Z618⟩,⟨Z1371,(zp true [11,28,41] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R u56 Z2057 56),(R (zp true [25,38,62] [] 0 0 (by decide)) u90 90),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2999,(zp false [3,39,57] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R Z983 u81 81),(zp true [28,35] [32] 0 1 (by decide)),(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),(R Z983 u81 81)⟩,⟨Z1488,(zp true [14,26,41] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk107.2.1.2.1.2.2,(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3270,(zp false [9,24,30] [] 0 0 (by decide)),Z3270,Z3270⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 26 4 (by decide)),(zp false [17,33,51] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1150,(R (zp true [7,22,26] [] 0 0 (by decide)) u72 72),Z1150,Z1150⟩,⟨Z1636,(R (R (zp true [21,25,26] [] 0 0 (by decide)) u86 86) u90 90),Z1636,Z1636⟩,⟨bk113.1.2.1.2.1,(zp false [23,24] [40] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 53 1 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk65.2.2.2.1.2.1⟩,⟨Z1232,(R (zp true [11,19,21] [] 0 0 (by decide)) u86 86),Z1232,Z1232⟩,⟨Z1879,(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),Z1879,Z1879⟩,⟨(R Z2835 u120 120),(zp false [3,17,33] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z772 u80 80),(zp true [11,35] [32] 0 1 (by decide)),(zp false [24,27,63] [] 0 0 (by decide)),(R Z772 u80 80)⟩,⟨Z1400,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1400,Z1400⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3074,(zp false [6,17,54] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨Z1000,(zp true [35,62] [32] 0 1 (by decide)),(zp false [30,54,63] [] 0 0 (by decide)),Z1000⟩,⟨Z1520,(zp true [14,31,62] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨(R u45 Z2312 45),(zp false [3,23] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3321,(zp false [9,30,63] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z165,(zb 31 3 (by decide)),(zp false [18,20,51] [] 0 0 (by decide)),Z165⟩,⟨Z1167,(R (R (R (zp true [7,25,59] [] 0 0 (by decide)) u72 72) u90 90) u124 124),Z1167,Z1167⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [21,28,35] [] 0 0 (by decide)) u86 86),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.1.2.1,(zp false [24,63] [40] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 59 2 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨(R (R Z1301 u81 81) u90 90),(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R u102 (R u70 Z1973 70) 102),(zp true [22,41,62] [] 0 0 (by decide)),(R u102 (R u70 Z1973 70) 102),(R u102 (R u70 Z1973 70) 102)⟩,⟨(R u56 Z2852 56),(zp false [3,20,51] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 (R Z801 u14 14) 16),(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),(R u16 (R Z801 u14 14) 16)⟩,⟨Z1420,(R (zp true [14,21,22] [] 0 0 (by decide)) u86 86),Z1420,Z1420⟩,⟨bk43.2.1.1.1.1,(zp true [28,31,38] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u126 Z3185 126),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z1021,(R (zp true [7,11,22] [] 0 0 (by decide)) u72 72),Z1021,Z1021⟩,⟨Z1580,(R (zp true [19,21,28] [] 0 0 (by decide)) u86 86),Z1580,Z1580⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [6,30] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3392,(zp false [17,20,30] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z309,(zb 38 0 (by decide)),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z309⟩,⟨Z1187,(R (zp true [7,31,35] [] 0 0 (by decide)) u72 72),Z1187,Z1187⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [21,35,62] [] 0 0 (by decide)) u86 86),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨(R (R Z2679 u120 120) u124 124),(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [7,11] [32] 0 1 (by decide)) u72 72),(zp false [23,27,51] [] 0 0 (by decide)),(R u16 Z577 16)⟩,⟨Z1319,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),Z1319,Z1319⟩,⟨Z2025,(R (R (zp true [25,28,59] [] 0 0 (by decide)) u90 90) u124 124),Z2025,Z2025⟩,⟨bk113.2.2.2.1.2.2,(zp false [3,27,63] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u90 90),(zp true [22,31] [32] 0 1 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),(R (R (R Z933 u66 66) u81 81) u90 90)⟩,⟨Z1444,(zp true [14,22,38] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨bk107.2.1.1.1.2.1,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3236,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z3236,Z3236⟩⟩,⟨⟨Z1037,(R (zp true [7,14,28] [] 0 0 (by decide)) u72 72),Z1037,Z1037⟩,⟨Z1599,(R (zp true [19,25,38] [] 0 0 (by decide)) u90 90),Z1599,Z1599⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,30] [46] 0 1 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3491,(zp false [17,23,57] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.1,(zb 22 5 (by decide)),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.2.1⟩,⟨Z1097,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u72 72) u86 86),Z1097,Z1097⟩,⟨Z1619,(zp true [19,47,62] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z363,(zb 47 2 (by decide)),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z363⟩,⟨(R u56 Z1210 56),(zp true [11,14,19] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1856,(zp true [22,26,31] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R u56 Z2790 56),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [7,47] [32] 0 0 (by decide)) u72 72),(zp false [23,51,53] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1382,(zp true [11,31,35] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨Z2067,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u124 124),Z2067,Z2067⟩,⟨bk43.2.2.2.2.2.1,(zp false [3,53,54] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z988 u81 81),(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),(R Z988 u81 81)⟩,⟨Z1503,(zp true [14,28,31] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk107.2.1.2.2.1.2,(zp true [35,47,62] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3274,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),Z3274,Z3274⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 28 0 (by decide)),(zp false [17,39,63] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1154,(R (zp true [7,22,38] [] 0 0 (by decide)) u72 72),Z1154,Z1154⟩,⟨(R u16 Z1641 16),(R (R (zp true [21,25,41] [] 0 0 (by decide)) u86 86) u90 90),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk49.2.1.1.2.2.2,(zp false [23,30] [40] 1 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z469,(zb 55 0 (by decide)),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z469⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),(zp true [11,19,35] [] 0 0 (by decide)),(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨Z1883,(zp true [22,31,47] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨Z2839,(zp false [3,17,54] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨Z776,(zp true [11,62] [32] 0 1 (by decide)),(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),Z776⟩,⟨Z1408,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z1408,Z1408⟩,⟨Z2175,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),Z2175,Z2175⟩,⟨Z3078,(zp false [6,20,27] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨Z1004,(R (zp true [38,59] [32] 0 0 (by decide)) u124 124),(zp false [33,53,57] [] 0 0 (by decide)),Z1004⟩,⟨(R Z1540 u14 14),(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,39] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3328,(zp false [17,18,20] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z176,(zb 33 1 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z176⟩,⟨Z1175,(R (zp true [7,26,35] [] 0 0 (by decide)) u72 72),Z1175,Z1175⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [21,28,59] [] 0 0 (by decide)) u86 86) u124 124),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u56 Z2639 56),(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 59 5 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),bk107.1.1.1.1.1⟩,⟨(R Z1306 u81 81),(zp true [11,22,26] [] 0 0 (by decide)),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u102 (R u70 Z1982 70) 102),(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),(R u102 (R u70 Z1982 70) 102),(R u102 (R u70 Z1982 70) 102)⟩,⟨(R u56 Z2856 56),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [19,47] [32] 0 1 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1425,(R (zp true [14,21,31] [] 0 0 (by decide)) u86 86),Z1425,Z1425⟩,⟨bk43.2.1.1.2.1.2,(zp true [28,35,38] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u126 (R Z3205 u110 110) 126),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨Z1025,(R (zp true [7,11,31] [] 0 0 (by decide)) u72 72),Z1025,Z1025⟩,⟨Z1584,(R (zp true [19,21,47] [] 0 0 (by decide)) u86 86),Z1584,Z1584⟩,⟨Z2435,(zp false [9,20] [40] 1 0 (by decide)),Z2435,Z2435⟩,⟨Z3418,(zp false [17,20,53] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z323,(zb 38 4 (by decide)),(zp false [18,39,53] [] 0 0 (by decide)),Z323⟩,⟨Z1191,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u72 72) u124 124),Z1191,Z1191⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [21,38,62] [] 0 0 (by decide)) u86 86),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.2.2.2.2,(zp false [30,63] [46] 0 1 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z594,(R (R (zp true [7,21] [32] 0 1 (by decide)) u72 72) u86 86),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z594⟩,⟨Z1323,(R (R (zp true [11,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1323,Z1323⟩,⟨Z2035,(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),Z2035,Z2035⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z957,(R (zp true [25,26] [32] 0 1 (by decide)) u90 90),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z957⟩,⟨(R (R Z1461 u90 90) u124 124),(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2241 107),(zp true [31,35,41] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3242,(zp false [9,17,54] [] 0 0 (by decide)),Z3242,Z3242⟩⟩,⟨⟨Z1041,(R (zp true [7,14,41] [] 0 0 (by decide)) u72 72),Z1041,Z1041⟩,⟨Z1603,(zp true [19,26,38] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3498,(zp false [17,24,30] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 18 5 (by decide)),(zp false [17,24,57] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z1063,(R (zp true [7,19,22] [] 0 0 (by decide)) u72 72),Z1063,Z1063⟩,⟨Z1608,(zp true [19,31,38] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk113.1.1.2.1.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z345,(zb 42 0 (by decide)),(zp false [20,23,24] [] 0 0 (by decide)),Z345⟩,⟨Z1196,(R (R (zp true [7,35,59] [] 0 0 (by decide)) u72 72) u124 124),Z1196,Z1196⟩,⟨bk107.1.2.1.1.1,(R (R (zp true [21,59,62] [] 0 0 (by decide)) u86 86) u124 124),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.2.1.2.2.2,(zp false [39,51] [46] 0 1 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z611,(R (zp true [7,26] [32] 0 0 (by decide)) u72 72),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z611⟩,⟨Z1330,(zp true [11,26,41] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨Z2046,(R (zp true [25,35,41] [] 0 0 (by decide)) u90 90),Z2046,Z2046⟩,⟨Z2962,(zp false [3,30,39] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨Z967,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z967⟩,⟨Z1466,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1466,Z1466⟩,⟨bk43.2.1.2.1.1,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3258,(zp false [9,20,24] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 24 1 (by decide)),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.1⟩,⟨Z1106,(R (R (zp true [7,21,35] [] 0 0 (by decide)) u72 72) u86 86),Z1106,Z1106⟩,⟨Z1625,(R (zp true [21,22,31] [] 0 0 (by decide)) u86 86),Z1625,Z1625⟩,⟨bk113.1.2.2.1.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R Z376 u6 6),(zb 48 0 (by decide)),(zp false [20,27,39] [] 0 0 (by decide)),(R Z376 u6 6)⟩,⟨(R u56 Z1216 56),(zp true [11,14,28] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1866,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),Z1866,Z1866⟩,⟨Z2801,(zp false [3,9,39] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (zp true [7,62] [32] 0 1 (by decide)) u72 72),(zp false [23,53,63] [] 0 0 (by decide)),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1389,(zp true [11,35,41] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨Z2080,(zp true [26,28,41] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨bk107.2.2.1.2.2.1,(zp false [6,17,23] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z993,(zp true [31,41] [32] 0 1 (by decide)),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z993⟩,⟨Z1509,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1509,Z1509⟩,⟨bk45.2.1.1.1.1,(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R u126 Z3293 126),(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨Z141,(zb 30 0 (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),Z141⟩,⟨Z1160,(R (R (zp true [7,25,26] [] 0 0 (by decide)) u72 72) u90 90),Z1160,Z1160⟩,⟨Z1660,(R (zp true [21,26,35] [] 0 0 (by decide)) u86 86),Z1660,Z1660⟩,⟨bk113.2.1.2.2.1,(zp false [23,53] [40] 1 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R Z485 u14 14),(zb 56 1 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),(R Z485 u14 14)⟩,⟨Z1275,(R (R (zp true [11,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z1275,Z1275⟩,⟨Z1888,(zp true [22,35,47] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u56 Z2845 56),(zp false [3,18,51] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u16 Z786 16),(zp true [14,28] [32] 0 1 (by decide)),(zp false [24,30,51] [] 0 0 (by decide)),(R u16 Z786 16)⟩,⟨Z1413,(zp true [14,19,31] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨Z2201,(zp true [26,41,47] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R u126 bk109.2.2.2.1.1 126),(zp false [6,23,54] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨Z1009,(zp true [41,62] [32] 0 1 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),Z1009⟩,⟨Z1573,(zp true [14,41,62] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk109.2.1.2.1.1,(zp false [6,20] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3352,(zp false [17,18,51] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(zb 34 4 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),(R (R Z190 u66 66) u72 72)⟩,⟨Z1180,(R (zp true [7,28,31] [] 0 0 (by decide)) u72 72),Z1180,Z1180⟩,⟨(R Z1754 u38 38),(R (zp true [21,31,47] [] 0 0 (by decide)) u86 86),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2652,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z2652,Z2652⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(m.conC 6 (by decide)),(zp false [23,24,27] [] 0 0 (by decide)),bk107.1.1.1.2.1.2⟩,⟨Z1312,(zp true [11,22,41] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2006,(R (R (zp true [25,26,59] [] 0 0 (by decide)) u90 90) u124 124),Z2006,Z2006⟩,⟨(R u56 Z2861 56),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z905,(R (zp true [21,35] [32] 0 1 (by decide)) u86 86),(zp false [27,30,53] [] 0 0 (by decide)),Z905⟩,⟨Z1432,(R (R (zp true [14,21,59] [] 0 0 (by decide)) u86 86) u124 124),Z1432,Z1432⟩,⟨bk107.2.1.1.1.1,(zp true [28,38,41] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3211,(zp false [6,39,51] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z1030,(R (R (zp true [7,11,59] [] 0 0 (by decide)) u72 72) u124 124),Z1030,Z1030⟩,⟨Z1589,(zp true [19,22,41] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R (R Z2483 u80 80) u110 110),(zp false [17,20] [46] 0 1 (by decide)),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3460,(zp false [17,23,27] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 20 1 (by decide)),(zp false [17,27,39] [] 0 0 (by decide)),bk1.1.1.2.2.1.2⟩,⟨Z1083,(R (zp true [7,19,31] [] 0 0 (by decide)) u72 72),Z1083,Z1083⟩,⟨Z1612,(zp true [19,35,47] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [18,39] [46] 0 1 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),(zb 42 4 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),(R (R Z349 u69 69) u72 72)⟩,⟨Z1201,(R (zp true [7,38,62] [] 0 0 (by decide)) u72 72),Z1201,Z1201⟩,⟨Z1841,(R (zp true [22,25,35] [] 0 0 (by decide)) u90 90),Z1841,Z1841⟩,⟨Z2731,(zp false [39,63] [40] 1 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z615,(R (zp true [7,31] [32] 0 0 (by decide)) u72 72),(zp false [23,33,39] [] 0 0 (by decide)),Z615⟩,⟨Z1361,(zp true [11,28,31] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2054,(R (zp true [25,38,41] [] 0 0 (by decide)) u90 90),Z2054,Z2054⟩,⟨(R u126 Z2978 126),(zp false [3,39,51] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z971,(zp true [26,38] [32] 0 1 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z971⟩,⟨Z1477,(zp true [14,26,28] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk43.2.1.1.2.2.2,(zp true [31,47,62] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3263,(zp false [9,23,53] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 26 0 (by decide)),(zp false [17,30,54] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨(R Z1119 u6 6),(R (R (R (zp true [7,21,59] [] 0 0 (by decide)) u72 72) u86 86) u124 124),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1630,(R (zp true [21,22,47] [] 0 0 (by decide)) u86 86),Z1630,Z1630⟩,⟨bk113.1.2.2.1.2.2,(zp false [20,57] [40] 1 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 48 5 (by decide)),(zp false [20,27,63] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨(R u56 Z1220 56),(zp true [11,14,47] [] 0 0 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1873,(zp true [22,28,38] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2832,(zp false [3,17,27] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨Z750,(R (zp true [11,25] [32] 0 1 (by decide)) u90 90),(zp false [24,27,39] [] 0 0 (by decide)),Z750⟩,⟨Z1395,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z1395,Z1395⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(zp true [26,31,35] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨Z3067,(zp false [6,17,39] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z997,(zp true [35,41] [32] 0 1 (by decide)),(zp false [30,51,57] [] 0 0 (by decide)),Z997⟩,⟨(R Z1515 u94 94),(zp true [14,31,41] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,17] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R (R Z3315 u120 120) u124 124),(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z161,(m.conC 5 (by decide)),(zp false [18,20,27] [] 0 0 (by decide)),Z161⟩,⟨Z1164,(R (R (zp true [7,25,38] [] 0 0 (by decide)) u72 72) u90 90),Z1164,Z1164⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R (zp true [21,26,59] [] 0 0 (by decide)) u86 86) u124 124),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨bk113.2.1.1.2.1,(zp false [23,63] [46] 0 1 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R u78 Z498 78),(m.conC 2 (by decide)),(zp false [20,39,51] [] 0 0 (by decide)),(R u78 Z498 78)⟩,⟨Z1292,(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),Z1292,Z1292⟩,⟨(R u109 (R u102 Z1918 102) 109),(zp true [22,38,62] [] 0 0 (by decide)),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u56 Z2849 56),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u16 Z796 16),(zp true [14,38] [32] 0 1 (by decide)),(zp false [24,51,57] [] 0 0 (by decide)),(R u16 Z796 16)⟩,⟨Z1417,(zp true [14,19,47] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨(R Z2206 u110 110),(zp true [26,47,62] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨bk109.2.2.2.2.1,(zp false [6,27,51] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z1018,(R (zp true [7,11,14] [] 0 0 (by decide)) u72 72),(zp false [51,54,63] [] 0 0 (by decide)),Z1018⟩,⟨Z1577,(R (zp true [19,21,22] [] 0 0 (by decide)) u86 86),Z1577,Z1577⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3384,(zp false [17,20,24] [] 0 0 (by decide)),Z3384,Z3384⟩⟩⟩,⟨⟨⟨bk1.2.2.2.1.1,(zb 35 2 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk1.2.2.2.1.1⟩,⟨Z1184,(R (zp true [7,28,47] [] 0 0 (by decide)) u72 72),Z1184,Z1184⟩,⟨(R Z1781 u66 66),(R (zp true [21,35,41] [] 0 0 (by decide)) u86 86),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z570 16),(zb 62 4 (by decide)),(zp false [23,24,63] [] 0 0 (by decide)),(R u16 Z570 16)⟩,⟨Z1316,(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),Z1316,Z1316⟩,⟨Z2021,(R (zp true [25,28,38] [] 0 0 (by decide)) u90 90),Z2021,Z2021⟩,⟨Z2893,(zp false [3,27,39] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R (R (R (R Z930 u66 66) u81 81) u86 86) u90 90),(R (zp true [21,62] [32] 0 1 (by decide)) u86 86),(zp false [27,51,53] [] 0 0 (by decide)),(R (R (R (R Z930 u66 66) u81 81) u86 86) u90 90)⟩,⟨Z1437,(zp true [14,22,28] [] 0 0 (by decide)),Z1437,Z1437⟩,⟨bk107.1.2.2.1.1,(zp true [28,41,47] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3232,(zp false [9,17,23] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨Z1034,(R (zp true [7,14,22] [] 0 0 (by decide)) u72 72),Z1034,Z1034⟩,⟨Z1593,(R (zp true [19,25,28] [] 0 0 (by decide)) u90 90),Z1593,Z1593⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,27] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3472,(zp false [17,23,51] [] 0 0 (by decide)),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 21 2 (by decide)),(zp false [17,27,57] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R (R (R Z1093 u69 69) u81 81) u86 86),(R (zp true [7,19,47] [] 0 0 (by decide)) u72 72),(R (R (R Z1093 u69 69) u81 81) u86 86),(R (R (R Z1093 u69 69) u81 81) u86 86)⟩,⟨Z1616,(zp true [19,38,62] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk49.1.2.1.2.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z360,(m.conC 4 (by decide)),(zp false [20,23,54] [] 0 0 (by decide)),Z360⟩,⟨Z1207,(R (R (zp true [7,47,59] [] 0 0 (by decide)) u72 72) u124 124),Z1207,Z1207⟩,⟨Z1851,(R (R (zp true [22,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1851,Z1851⟩,⟨(R u126 (R u102 Z2777 102) 126),(zp false [54,63] [46] 0 1 (by decide)),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,38] [32] 0 0 (by decide)) u72 72),(zp false [23,39,53] [] 0 0 (by decide)),bk45.1.1.1.2.2.1⟩,⟨Z1374,(zp true [11,28,47] [] 0 0 (by decide)),Z1374,Z1374⟩,⟨Z2058,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),Z2058,Z2058⟩,⟨bk43.2.2.2.2.1.2,(zp false [3,39,63] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z984 u81 81),(zp true [28,38] [32] 0 1 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R Z984 u81 81)⟩,⟨Z1489,(zp true [14,26,47] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk107.2.1.2.1.2.1,(zp true [35,41,47] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3271,(zp false [9,24,39] [] 0 0 (by decide)),Z3271,Z3271⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 26 5 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1151,(R (zp true [7,22,28] [] 0 0 (by decide)) u72 72),Z1151,Z1151⟩,⟨(R u16 Z1637 16),(R (R (zp true [21,25,28] [] 0 0 (by decide)) u86 86) u90 90),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2574,(zp false [23,27] [46] 0 1 (by decide)),Z2574,Z2574⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 53 2 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.1.1⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),(zp true [11,19,22] [] 0 0 (by decide)),(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨Z1880,(zp true [22,28,62] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R Z2836 u120 120),(zp false [3,17,39] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R Z773 u80 80),(zp true [11,38] [32] 0 1 (by decide)),(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),(R Z773 u80 80)⟩,⟨Z1401,(zp true [11,41,62] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [26,31,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3075,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z3075,Z3075⟩⟩,⟨⟨Z1001,(zp true [38,41] [32] 0 1 (by decide)),(zp false [30,57,63] [] 0 0 (by decide)),Z1001⟩,⟨Z1521,(zp true [14,35,38] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk109.2.1.1.2.1,(zp false [3,27] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3322,(zp false [9,39,51] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z166,(zb 31 5 (by decide)),(zp false [18,20,57] [] 0 0 (by decide)),Z166⟩,⟨Z1168,(R (R (zp true [7,25,62] [] 0 0 (by decide)) u72 72) u90 90),Z1168,Z1168⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [21,28,38] [] 0 0 (by decide)) u86 86),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨Z2626,(zp false [27,39] [46] 0 1 (by decide)),Z2626,Z2626⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(m.conC 8 (by decide)),(zp false [20,51,54] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R (zp true [11,21,59] [] 0 0 (by decide)) u86 86) u124 124),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u102 Z1975 102),(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u56 Z2853 56),(zp false [3,20,53] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [14,62] [32] 0 1 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1421,(R (R (zp true [14,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z1421,Z1421⟩,⟨bk43.1.2.2.2.1.1,(zp true [28,31,47] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u126 Z3186 126),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨Z1022,(R (R (zp true [7,11,25] [] 0 0 (by decide)) u72 72) u90 90),Z1022,Z1022⟩,⟨Z1581,(R (zp true [19,21,31] [] 0 0 (by decide)) u86 86),Z1581,Z1581⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [6,39] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3399,(zp false [17,20,33] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z310,(zb 38 1 (by decide)),(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),Z310⟩,⟨Z1188,(R (zp true [7,31,38] [] 0 0 (by decide)) u72 72),Z1188,Z1188⟩,⟨bk43.1.1.2.2.1.1,(R (zp true [21,38,41] [] 0 0 (by decide)) u86 86),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨(R (R Z2680 u120 120) u124 124),(zp false [30,51] [46] 0 1 (by decide)),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z579,(R (zp true [7,14] [32] 0 0 (by decide)) u72 72),(zp false [23,27,53] [] 0 0 (by decide)),Z579⟩,⟨Z1320,(R (zp true [11,25,38] [] 0 0 (by decide)) u90 90),Z1320,Z1320⟩,⟨Z2026,(R (zp true [25,28,62] [] 0 0 (by decide)) u90 90),Z2026,Z2026⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R (R (R (R Z934 u66 66) u81 81) u86 86) u90 90),(zp true [22,41] [32] 0 1 (by decide)),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),(R (R (R (R Z934 u66 66) u81 81) u86 86) u90 90)⟩,⟨Z1445,(zp true [14,22,47] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk107.1.2.1.2.2.2,(zp true [28,47,62] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3237,(zp false [9,17,30] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z1038,(R (zp true [7,14,31] [] 0 0 (by decide)) u72 72),Z1038,Z1038⟩,⟨Z1600,(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),Z1600,Z1600⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,33] [40] 1 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3493,(zp false [17,23,63] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(zb 23 0 (by decide)),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.2⟩,⟨Z1099,(R (R (R (zp true [7,21,25] [] 0 0 (by decide)) u72 72) u86 86) u90 90),Z1099,Z1099⟩,⟨Z1620,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),Z1620,Z1620⟩,⟨bk49.1.2.2.2.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z370 16),(zb 47 3 (by decide)),(zp false [20,24,63] [] 0 0 (by decide)),(R u16 Z370 16)⟩,⟨(R u56 Z1211 56),(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1858,(zp true [22,26,35] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R u56 Z2791 56),(zp false [3,6,39] [] 0 0 (by decide)),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,47] [32] 0 1 (by decide)) u72 72),(zp false [23,51,54] [] 0 0 (by decide)),bk109.1.1.1.2.1⟩,⟨Z1383,(zp true [11,31,47] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R u56 Z2068 56),(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨bk107.2.2.2.1.1,(zp false [6,9,17] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z989,(zp true [28,62] [32] 0 1 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z989⟩,⟨Z1504,(zp true [14,28,35] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨bk107.2.1.1.2.2.1,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u56 Z3281 56),(zp false [9,27,39] [] 0 0 (by decide)),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 28 1 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1155,(R (zp true [7,22,41] [] 0 0 (by decide)) u72 72),Z1155,Z1155⟩,⟨(R u16 Z1642 16),(R (R (zp true [21,25,47] [] 0 0 (by decide)) u86 86) u90 90),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk49.2.1.1.1.2.1,(zp false [23,30] [46] 0 1 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z475,(zb 55 2 (by decide)),(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),Z475⟩,⟨Z1254,(zp true [11,19,38] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z1884,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1884,Z1884⟩,⟨(R u56 Z2841 56),(zp false [3,18,20] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u16 Z782 16),(zp true [14,19] [32] 0 1 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R u16 Z782 16)⟩,⟨Z1409,(R (zp true [14,19,21] [] 0 0 (by decide)) u86 86),Z1409,Z1409⟩,⟨Z2177,(zp true [26,35,62] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z3105,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z1005,(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),(zp false [39,51,53] [] 0 0 (by decide)),Z1005⟩,⟨(R Z1541 u62 62),(zp true [14,35,62] [] 0 0 (by decide)),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨bk109.1.2.2.1.1,(zp false [3,51] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3335,(zp false [17,18,23] [] 0 0 (by decide)),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z177,(zb 33 2 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),Z177⟩,⟨Z1176,(R (zp true [7,26,41] [] 0 0 (by decide)) u72 72),Z1176,Z1176⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [21,28,62] [] 0 0 (by decide)) u86 86),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u56 Z2645 56),(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(m.conC 0 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),bk107.1.1.1.1.2.1⟩,⟨Z1308,(zp true [11,22,28] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨(R u102 (R u70 Z1985 70) 102),(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),(R u102 (R u70 Z1985 70) 102),(R u102 (R u70 Z1985 70) 102)⟩,⟨(R u56 Z2857 56),(zp false [3,23,33] [] 0 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z883,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z883⟩,⟨Z1426,(R (zp true [14,21,35] [] 0 0 (by decide)) u86 86),Z1426,Z1426⟩,⟨(R u43 Z2225 43),(zp true [28,35,41] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1026,(R (zp true [7,11,35] [] 0 0 (by decide)) u72 72),Z1026,Z1026⟩,⟨Z1585,(R (R (zp true [19,21,59] [] 0 0 (by decide)) u86 86) u124 124),Z1585,Z1585⟩,⟨(R u16 Z2451 16),(zp false [9,24] [46] 0 0 (by decide)),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3432,(zp false [17,20,54] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z324,(zb 38 5 (by decide)),(zp false [18,39,63] [] 0 0 (by decide)),Z324⟩,⟨Z1192,(R (zp true [7,31,62] [] 0 0 (by decide)) u72 72),Z1192,Z1192⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.2.1.2.1,(zp false [33,39] [46] 0 1 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z599,(R (zp true [7,22] [32] 0 0 (by decide)) u72 72),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z599⟩,⟨Z1324,(R (zp true [11,25,62] [] 0 0 (by decide)) u90 90),Z1324,Z1324⟩,⟨Z2038,(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),Z2038,Z2038⟩,⟨Z2942,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z958,(R (zp true [25,28] [32] 0 1 (by decide)) u90 90),(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),Z958⟩,⟨(R (R Z1462 u90 90) u124 124),(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨Z2242,(zp true [31,35,47] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3244,(zp false [9,17,57] [] 0 0 (by decide)),Z3244,Z3244⟩⟩,⟨⟨Z1042,(R (zp true [7,14,47] [] 0 0 (by decide)) u72 72),Z1042,Z1042⟩,⟨Z1604,(zp true [19,26,47] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,53] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3500,(zp false [17,24,33] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 19 2 (by decide)),(zp false [17,24,63] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z1064,(R (R (zp true [7,19,25] [] 0 0 (by decide)) u72 72) u90 90),Z1064,Z1064⟩,⟨Z1609,(zp true [19,31,47] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk113.1.2.1.1.1,(zp false [18,23] [46] 0 1 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z346,(zb 42 1 (by decide)),(zp false [20,23,27] [] 0 0 (by decide)),Z346⟩,⟨Z1197,(R (zp true [7,35,62] [] 0 0 (by decide)) u72 72),Z1197,Z1197⟩,⟨Z1833,(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),Z1833,Z1833⟩,⟨bk113.2.2.1.2.2.1,(zp false [39,54] [46] 0 1 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z612 u80 80),(R (zp true [7,26] [32] 0 1 (by decide)) u72 72),(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),(R Z612 u80 80)⟩,⟨Z1331,(zp true [11,26,47] [] 0 0 (by decide)),Z1331,Z1331⟩,⟨Z2047,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),Z2047,Z2047⟩,⟨Z2966,(zp false [3,30,53] [] 0 0 (by decide)),Z2966,Z2966⟩⟩,⟨⟨Z968,(R (R (zp true [25,59] [32] 0 1 (by decide)) u90 90) u124 124),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z968⟩,⟨Z1467,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1467,Z1467⟩,⟨bk43.2.1.2.2.2.1,(zp true [31,38,62] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3260,(zp false [9,20,30] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z88,(zb 24 2 (by decide)),(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),Z88⟩,⟨Z1108,(R (R (zp true [7,21,38] [] 0 0 (by decide)) u72 72) u86 86),Z1108,Z1108⟩,⟨Z1626,(R (zp true [21,22,35] [] 0 0 (by decide)) u86 86),Z1626,Z1626⟩,⟨bk113.1.2.1.2.2.2,(zp false [20,53] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z406,(zb 48 1 (by decide)),(zp false [20,27,51] [] 0 0 (by decide)),Z406⟩,⟨(R u56 Z1217 56),(zp true [11,14,31] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1867,(zp true [22,26,62] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2807,(zp false [3,17,18] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z724,(zp true [11,14] [32] 0 1 (by decide)),(zp false [23,54,63] [] 0 0 (by decide)),Z724⟩,⟨Z1390,(zp true [11,35,47] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨(R u102 Z2086 102),(zp true [26,28,47] [] 0 0 (by decide)),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R Z3047 u124 124),(zp false [6,17,27] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z994,(zp true [31,47] [32] 0 1 (by decide)),(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z994⟩,⟨Z1510,(zp true [14,28,62] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk45.1.2.2.1.2.2,(zp true [41,47,62] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u126 Z3294 126),(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨Z156,(zb 30 1 (by decide)),(zp false [17,53,63] [] 0 0 (by decide)),Z156⟩,⟨Z1161,(R (R (zp true [7,25,28] [] 0 0 (by decide)) u72 72) u90 90),Z1161,Z1161⟩,⟨Z1669,(R (zp true [21,26,38] [] 0 0 (by decide)) u86 86),Z1669,Z1669⟩,⟨bk113.2.1.2.1.2.1,(zp false [23,53] [46] 0 1 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R u78 Z486 78),(zb 57 1 (by decide)),(zp false [20,33,39] [] 0 0 (by decide)),(R u78 Z486 78)⟩,⟨Z1276,(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),Z1276,Z1276⟩,⟨Z1889,(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),Z1889,Z1889⟩,⟨(R u56 Z2846 56),(zp false [3,18,53] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u16 Z787 16),(zp true [14,31] [32] 0 0 (by decide)),(zp false [24,30,63] [] 0 0 (by decide)),(R u16 Z787 16)⟩,⟨Z1414,(zp true [14,19,35] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨(R Z2202 u110 110),(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨Z1015,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(zp false [39,53,63] [] 0 0 (by decide)),Z1015⟩,⟨Z1574,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1574,Z1574⟩,⟨(R (R u109 Z2328 109) u110 110),(zp false [6,20] [46] 0 1 (by decide)),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3357,(zp false [17,18,53] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(zb 34 5 (by decide)),(zp false [18,27,53] [] 0 0 (by decide)),(R Z191 u66 66)⟩,⟨Z1181,(R (zp true [7,28,35] [] 0 0 (by decide)) u72 72),Z1181,Z1181⟩,⟨Z1755,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u86 86) u124 124),Z1755,Z1755⟩,⟨Z2664,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z2664,Z2664⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 62 1 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk107.1.1.1.2.2.1⟩,⟨Z1313,(zp true [11,22,47] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨Z2017,(R (zp true [25,26,62] [] 0 0 (by decide)) u90 90),Z2017,Z2017⟩,⟨(R u56 Z2864 56),(zp false [3,24,39] [] 0 0 (by decide)),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z906,(R (zp true [21,38] [32] 0 1 (by decide)) u86 86),(zp false [27,33,53] [] 0 0 (by decide)),Z906⟩,⟨Z1433,(R (zp true [14,21,62] [] 0 0 (by decide)) u86 86),Z1433,Z1433⟩,⟨bk107.1.2.2.2.1.1,(zp true [28,38,47] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3220,(zp false [6,39,53] [] 0 0 (by decide)),Z3220,Z3220⟩⟩,⟨⟨Z1031,(R (zp true [7,11,62] [] 0 0 (by decide)) u72 72),Z1031,Z1031⟩,⟨Z1590,(zp true [19,22,47] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨(R (R Z2484 u80 80) u110 110),(zp false [17,23] [40] 1 0 (by decide)),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3463,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 20 2 (by decide)),(zp false [17,27,51] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨(R (R (R Z1089 u69 69) u81 81) u86 86),(R (zp true [7,19,35] [] 0 0 (by decide)) u72 72),(R (R (R Z1089 u69 69) u81 81) u86 86),(R (R (R Z1089 u69 69) u81 81) u86 86)⟩,⟨Z1613,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1613,Z1613⟩,⟨Z2522,(zp false [18,51] [46] 0 1 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),(zb 42 5 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),(R (R Z350 u69 69) u72 72)⟩,⟨Z1203,(R (zp true [7,41,47] [] 0 0 (by decide)) u72 72),Z1203,Z1203⟩,⟨Z1847,(R (zp true [22,25,38] [] 0 0 (by decide)) u90 90),Z1847,Z1847⟩,⟨Z2734,(zp false [39,63] [46] 0 1 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R Z616 u80 80),(R (zp true [7,31] [32] 0 1 (by decide)) u72 72),(zp false [23,33,51] [] 0 0 (by decide)),(R Z616 u80 80)⟩,⟨Z1362,(zp true [11,28,35] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R u56 Z2055 56),(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u126 Z2989 126),(zp false [3,39,53] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z979,(zp true [26,47] [32] 0 1 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z979⟩,⟨Z1481,(zp true [14,26,31] [] 0 0 (by decide)),Z1481,Z1481⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3264,(zp false [9,24,27] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 26 1 (by decide)),(zp false [17,30,63] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨Z1148,(R (R (zp true [7,21,62] [] 0 0 (by decide)) u72 72) u86 86),Z1148,Z1148⟩,⟨(R u16 Z1631 16),(R (R (zp true [21,22,59] [] 0 0 (by decide)) u86 86) u124 124),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.2.1.1.1.1,(zp false [20,63] [40] 1 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 51 0 (by decide)),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.2.2⟩,⟨(R u56 Z1221 56),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1876,(zp true [22,28,41] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2833,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2833,Z2833⟩⟩,⟨⟨Z764,(zp true [11,28] [32] 0 1 (by decide)),(zp false [24,27,54] [] 0 0 (by decide)),Z764⟩,⟨Z1397,(zp true [11,38,62] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp true [26,31,38] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z3070,(zp false [6,17,51] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨Z998,(zp true [35,47] [32] 0 1 (by decide)),(zp false [30,51,63] [] 0 0 (by decide)),Z998⟩,⟨(R Z1516 u94 94),(zp true [14,31,47] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk45.1.2.1.2.1,(zp false [3,18] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3317,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z162,(zb 31 0 (by decide)),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z162⟩,⟨Z1165,(R (R (zp true [7,25,41] [] 0 0 (by decide)) u72 72) u90 90),Z1165,Z1165⟩,⟨(R (R Z1675 u80 80) u94 94),(R (zp true [21,26,62] [] 0 0 (by decide)) u86 86),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(zb 59 0 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),(R (R Z509 u66 66) u90 90)⟩,⟨Z1293,(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),Z1293,Z1293⟩,⟨(R u109 (R u102 Z1924 102) 109),(zp true [22,41,47] [] 0 0 (by decide)),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u56 Z2850 56),(zp false [3,20,30] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z797 16),(zp true [14,41] [32] 0 1 (by decide)),(zp false [24,54,57] [] 0 0 (by decide)),(R u16 Z797 16)⟩,⟨Z1418,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1418,Z1418⟩,⟨bk43.1.2.2.2.2.2,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨bk109.2.2.1.2.2.1,(zp false [6,27,53] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z1019,(R (zp true [7,11,19] [] 0 0 (by decide)) u72 72),Z1019,Z1019⟩,⟨Z1578,(R (R (zp true [19,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z1578,Z1578⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3385,(zp false [17,20,27] [] 0 0 (by decide)),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z300,(zb 35 3 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z300⟩,⟨Z1185,(R (R (zp true [7,28,59] [] 0 0 (by decide)) u72 72) u124 124),Z1185,Z1185⟩,⟨Z1784,(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),Z1784,Z1784⟩,⟨(R Z2677 u120 120),(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u16 Z571 16),(zb 62 5 (by decide)),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R u16 Z571 16)⟩,⟨Z1317,(R (zp true [11,25,28] [] 0 0 (by decide)) u90 90),Z1317,Z1317⟩,⟨Z2022,(R (zp true [25,28,41] [] 0 0 (by decide)) u90 90),Z2022,Z2022⟩,⟨bk49.2.2.2.1.1,(zp false [3,27,51] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R (R (R Z931 u81 81) u86 86) u90 90),(R (zp true [22,25] [32] 0 1 (by decide)) u90 90),(zp false [27,53,54] [] 0 0 (by decide)),(R (R (R Z931 u81 81) u86 86) u90 90)⟩,⟨Z1438,(zp true [14,22,31] [] 0 0 (by decide)),Z1438,Z1438⟩,⟨bk107.2.1.1.1.2.2,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3234,(zp false [9,17,24] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨Z1035,(R (R (zp true [7,14,25] [] 0 0 (by decide)) u72 72) u90 90),Z1035,Z1035⟩,⟨Z1594,(R (zp true [19,25,31] [] 0 0 (by decide)) u90 90),Z1594,Z1594⟩,⟨bk49.1.1.1.2.1,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3488,(zp false [17,23,53] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 22 0 (by decide)),(zp false [17,27,63] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R (R Z1094 u69 69) u81 81),(R (R (zp true [7,19,59] [] 0 0 (by decide)) u72 72) u124 124),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1617,(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),Z1617,Z1617⟩,⟨bk49.1.2.1.2.1,(zp false [20,27] [40] 1 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R u16 Z361 16),(zb 47 0 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),(R u16 Z361 16)⟩,⟨(R u56 Z1208 56),(R (zp true [7,47,62] [] 0 0 (by decide)) u72 72),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1852,(R (zp true [22,25,62] [] 0 0 (by decide)) u90 90),Z1852,Z1852⟩,⟨Z2787,(zp false [3,6,17] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [7,38] [32] 0 1 (by decide)) u72 72),(zp false [23,39,54] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1377,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z1377,Z1377⟩,⟨(R u56 Z2059 56),(R (R (zp true [25,41,59] [] 0 0 (by decide)) u90 90) u124 124),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨bk43.2.2.2.1.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z985 u81 81),(zp true [28,41] [32] 0 1 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R Z985 u81 81)⟩,⟨Z1490,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1490,Z1490⟩,⟨bk107.2.1.2.1.1,(zp true [35,41,62] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u56 Z3272 56),(zp false [9,24,57] [] 0 0 (by decide)),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 27 1 (by decide)),(zp false [17,39,53] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1152,(R (zp true [7,22,31] [] 0 0 (by decide)) u72 72),Z1152,Z1152⟩,⟨Z1638,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u86 86) u90 90),Z1638,Z1638⟩,⟨Z2575,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2575,Z2575⟩⟩,⟨⟨Z455,(zb 53 5 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z455⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨Z1881,(zp true [22,31,35] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨(R Z2837 u120 120),(zp false [3,17,51] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R Z774 u80 80),(zp true [11,47] [32] 0 1 (by decide)),(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),(R Z774 u80 80)⟩,⟨Z1403,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1403,Z1403⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [26,35,41] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3076,(zp false [6,18,53] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨Z1002,(zp true [38,47] [32] 0 1 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),Z1002⟩,⟨Z1524,(zp true [14,35,41] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3325,(zp false [9,51,63] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z167,(m.conC 11 (by decide)),(zp false [18,20,63] [] 0 0 (by decide)),Z167⟩,⟨Z1172,(R (zp true [7,26,28] [] 0 0 (by decide)) u72 72),Z1172,Z1172⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [21,28,41] [] 0 0 (by decide)) u86 86),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨Z2628,(zp false [27,51] [46] 0 1 (by decide)),Z2628,Z2628⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 59 3 (by decide)),(zp false [20,51,57] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨(R (R Z1304 u81 81) u90 90),(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u102 (R u70 Z1976 70) 102),(zp true [22,47,62] [] 0 0 (by decide)),(R u102 (R u70 Z1976 70) 102),(R u102 (R u70 Z1976 70) 102)⟩,⟨(R u56 Z2854 56),(zp false [3,20,54] [] 0 0 (by decide)),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [19,25] [32] 0 0 (by decide)) u90 90),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1422,(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),Z1422,Z1422⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u126 Z3189 126),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z1023,(R (zp true [7,11,26] [] 0 0 (by decide)) u72 72),Z1023,Z1023⟩,⟨Z1582,(R (zp true [19,21,35] [] 0 0 (by decide)) u86 86),Z1582,Z1582⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [6,54] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3403,(zp false [17,20,39] [] 0 0 (by decide)),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z320,(zb 38 2 (by decide)),(zp false [18,30,53] [] 0 0 (by decide)),Z320⟩,⟨Z1189,(R (zp true [7,31,41] [] 0 0 (by decide)) u72 72),Z1189,Z1189⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [21,38,47] [] 0 0 (by decide)) u86 86),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨Z2681,(zp false [30,54] [40] 1 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [7,14] [32] 0 1 (by decide)) u72 72),(zp false [23,27,57] [] 0 0 (by decide)),(R u16 Z582 16)⟩,⟨Z1321,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),Z1321,Z1321⟩,⟨Z2029,(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),Z2029,Z2029⟩,⟨bk113.2.2.2.2.2.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨Z936,(zp true [22,47] [32] 0 1 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z936⟩,⟨Z1447,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1447,Z1447⟩,⟨bk107.1.2.1.2.2.1,(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3238,(zp false [9,17,39] [] 0 0 (by decide)),Z3238,Z3238⟩⟩,⟨⟨Z1039,(R (zp true [7,14,35] [] 0 0 (by decide)) u72 72),Z1039,Z1039⟩,⟨Z1601,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1601,Z1601⟩,⟨(R u49 Z2505 49),(zp false [17,39] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3495,(zp false [17,24,27] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(zb 23 1 (by decide)),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.1.1⟩,⟨Z1100,(R (R (zp true [7,21,26] [] 0 0 (by decide)) u72 72) u86 86),Z1100,Z1100⟩,⟨Z1621,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u86 86) u90 90),Z1621,Z1621⟩,⟨bk49.1.2.2.2.2.1,(zp false [20,30] [46] 0 1 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z371 16),(zb 47 4 (by decide)),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R u16 Z371 16)⟩,⟨Z1213,(zp true [11,14,22] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z1859,(zp true [22,26,38] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R u56 Z2795 56),(zp false [3,6,51] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [7,59] [32] 0 0 (by decide)) u72 72) u124 124),(zp false [23,51,63] [] 0 0 (by decide)),bk109.1.1.1.1.1⟩,⟨Z1385,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1385,Z1385⟩,⟨(R u56 Z2069 56),(R (R (zp true [25,59,62] [] 0 0 (by decide)) u90 90) u124 124),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z990,(zp true [31,35] [32] 0 1 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z990⟩,⟨Z1505,(zp true [14,28,38] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨(R Z2294 u124 124),(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u56 Z3282 56),(zp false [9,27,57] [] 0 0 (by decide)),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 29 0 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1156,(R (zp true [7,22,47] [] 0 0 (by decide)) u72 72),Z1156,Z1156⟩,⟨Z1647,(R (R (R (zp true [21,25,59] [] 0 0 (by decide)) u86 86) u90 90) u124 124),Z1647,Z1647⟩,⟨bk49.2.1.1.2.2.1,(zp false [23,39] [40] 1 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨(R Z480 u14 14),(zb 55 3 (by decide)),(zp false [20,30,33] [] 0 0 (by decide)),(R Z480 u14 14)⟩,⟨Z1255,(zp true [11,19,47] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z1885,(zp true [22,31,62] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u56 Z2842 56),(zp false [3,18,23] [] 0 0 (by decide)),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u16 Z783 16),(zp true [14,22] [32] 0 1 (by decide)),(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),(R u16 Z783 16)⟩,⟨Z1410,(zp true [14,19,22] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨Z2178,(zp true [26,38,41] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨bk45.2.2.2.2.1.2,(zp false [6,20,51] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z1006,(zp true [38,62] [32] 0 1 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z1006⟩,⟨(R (R Z1544 u14 14) u62 62),(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,53] [40] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3337,(zp false [17,18,27] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z187,(zb 33 4 (by decide)),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z187⟩,⟨Z1177,(R (zp true [7,26,47] [] 0 0 (by decide)) u72 72),Z1177,Z1177⟩,⟨Z1731,(R (zp true [21,31,35] [] 0 0 (by decide)) u86 86),Z1731,Z1731⟩,⟨(R u56 Z2646 56),(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(m.conC 1 (by decide)),(zp false [20,53,63] [] 0 0 (by decide)),bk107.1.1.1.1.2.2⟩,⟨Z1309,(zp true [11,22,31] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨(R u102 (R u70 Z1988 70) 102),(R (zp true [25,26,35] [] 0 0 (by decide)) u90 90),(R u102 (R u70 Z1988 70) 102),(R u102 (R u70 Z1988 70) 102)⟩,⟨(R u56 Z2858 56),(zp false [3,23,39] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z894,(R (R (zp true [21,25] [32] 0 1 (by decide)) u86 86) u90 90),(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z894⟩,⟨Z1428,(R (zp true [14,21,38] [] 0 0 (by decide)) u86 86),Z1428,Z1428⟩,⟨bk107.1.2.2.2.2.1,(zp true [28,35,47] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1027,(R (zp true [7,11,38] [] 0 0 (by decide)) u72 72),Z1027,Z1027⟩,⟨Z1586,(R (zp true [19,21,62] [] 0 0 (by decide)) u86 86),Z1586,Z1586⟩,⟨(R u16 Z2455 16),(zp false [17,18] [40] 1 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3434,(zp false [17,20,57] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z325,(zb 41 0 (by decide)),(zp false [18,51,53] [] 0 0 (by decide)),Z325⟩,⟨Z1193,(R (zp true [7,35,38] [] 0 0 (by decide)) u72 72),Z1193,Z1193⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [21,41,62] [] 0 0 (by decide)) u86 86),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.2.1.2.1,(zp false [33,57] [46] 0 1 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z605,(R (zp true [7,22] [32] 0 1 (by decide)) u72 72),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z605⟩,⟨Z1325,(zp true [11,26,28] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2041,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u124 124),Z2041,Z2041⟩,⟨Z2946,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z959,(R (zp true [25,31] [32] 0 1 (by decide)) u90 90),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z959⟩,⟨(R (R Z1463 u90 90) u124 124),(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk43.2.1.2.1.2.2,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3246,(zp false [9,17,63] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨Z1044,(R (R (zp true [7,14,59] [] 0 0 (by decide)) u72 72) u124 124),Z1044,Z1044⟩,⟨Z1605,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1605,Z1605⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,53] [46] 0 1 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3501,(zp false [17,24,39] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 19 3 (by decide)),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.1⟩,⟨Z1065,(R (zp true [7,19,26] [] 0 0 (by decide)) u72 72),Z1065,Z1065⟩,⟨Z1610,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1610,Z1610⟩,⟨bk113.1.1.2.2.2.2,(zp false [18,27] [46] 0 1 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(zb 42 2 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R (R Z347 u69 69) u72 72)⟩,⟨Z1199,(R (zp true [7,38,41] [] 0 0 (by decide)) u72 72),Z1199,Z1199⟩,⟨Z1837,(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),Z1837,Z1837⟩,⟨bk113.2.1.2.2.2.2,(zp false [39,57] [40] 1 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [7,28] [32] 0 0 (by decide)) u72 72),(zp false [23,30,51] [] 0 0 (by decide)),(R Z613 u80 80)⟩,⟨Z1333,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1333,Z1333⟩,⟨Z2048,(R (R (zp true [25,35,59] [] 0 0 (by decide)) u90 90) u124 124),Z2048,Z2048⟩,⟨(R Z2968 u62 62),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z969,(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z969⟩,⟨Z1468,(R (R (zp true [14,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1468,Z1468⟩,⟨bk43.2.1.2.2.2.2,(zp true [31,41,47] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3261,(zp false [9,23,24] [] 0 0 (by decide)),Z3261,Z3261⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 24 3 (by decide)),(zp false [17,30,51] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1110,(R (R (zp true [7,21,41] [] 0 0 (by decide)) u72 72) u86 86),Z1110,Z1110⟩,⟨Z1627,(R (zp true [21,22,38] [] 0 0 (by decide)) u86 86),Z1627,Z1627⟩,⟨bk113.1.2.1.2.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 48 2 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1218,(zp true [11,14,35] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z1869,(zp true [22,28,31] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨Z2828,(zp false [3,17,20] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R u16 Z730 16),(R (zp true [11,21] [32] 0 1 (by decide)) u86 86),(zp false [23,57,63] [] 0 0 (by decide)),(R u16 Z730 16)⟩,⟨Z1391,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z1391,Z1391⟩,⟨(R (R Z2100 u72 72) u120 120),(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨Z3063,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z3063,Z3063⟩⟩,⟨⟨Z995,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(zp false [30,33,53] [] 0 0 (by decide)),Z995⟩,⟨(R Z1513 u94 94),(zp true [14,31,35] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk45.1.2.2.1.1,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3300,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z159,(zb 30 2 (by decide)),(zp false [17,54,57] [] 0 0 (by decide)),Z159⟩,⟨Z1162,(R (R (zp true [7,25,31] [] 0 0 (by decide)) u72 72) u90 90),Z1162,Z1162⟩,⟨(R (R Z1672 u80 80) u94 94),(R (zp true [21,26,41] [] 0 0 (by decide)) u86 86),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk113.2.1.2.1.1,(zp false [23,54] [40] 1 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z489,(zb 57 3 (by decide)),(zp false [20,33,51] [] 0 0 (by decide)),Z489⟩,⟨Z1278,(R (zp true [11,21,28] [] 0 0 (by decide)) u86 86),Z1278,Z1278⟩,⟨Z1890,(zp true [22,35,62] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R u56 Z2847 56),(zp false [3,20,23] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u16 Z794 16),(zp true [14,31] [32] 0 1 (by decide)),(zp false [24,39,51] [] 0 0 (by decide)),(R u16 Z794 16)⟩,⟨Z1415,(zp true [14,19,38] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨(R Z2203 u110 110),(zp true [26,41,62] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨bk109.2.2.2.2.2.2,(zp false [6,24,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z1016,(zp true [47,62] [32] 0 1 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),Z1016⟩,⟨Z1575,(zp true [14,47,62] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk45.2.2.1.1.2.1,(zp false [6,23] [40] 1 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3359,(zp false [17,18,54] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(zb 35 0 (by decide)),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R (R Z193 u66 66) u72 72)⟩,⟨Z1182,(R (zp true [7,28,38] [] 0 0 (by decide)) u72 72),Z1182,Z1182⟩,⟨(R Z1756 u38 38),(R (zp true [21,31,62] [] 0 0 (by decide)) u86 86),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2670,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z2670,Z2670⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 62 2 (by decide)),(zp false [23,24,39] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨Z1314,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z1314,Z1314⟩,⟨Z2018,(R (zp true [25,28,31] [] 0 0 (by decide)) u90 90),Z2018,Z2018⟩,⟨(R u56 Z2865 56),(zp false [3,24,51] [] 0 0 (by decide)),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z907,(R (zp true [21,41] [32] 0 1 (by decide)) u86 86),(zp false [27,39,53] [] 0 0 (by decide)),Z907⟩,⟨Z1434,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z1434,Z1434⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [28,38,59] [] 0 0 (by decide)) u124 124),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3226,(zp false [6,51,54] [] 0 0 (by decide)),Z3226,Z3226⟩⟩,⟨⟨Z1032,(R (zp true [7,14,19] [] 0 0 (by decide)) u72 72),Z1032,Z1032⟩,⟨Z1591,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1591,Z1591⟩,⟨(R (R Z2485 u80 80) u110 110),(zp false [17,23] [46] 0 1 (by decide)),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3464,(zp false [17,23,30] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 20 3 (by decide)),(zp false [17,27,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R (R Z1090 u81 81) u86 86),(R (zp true [7,19,38] [] 0 0 (by decide)) u72 72),(R (R Z1090 u81 81) u86 86),(R (R Z1090 u81 81) u86 86)⟩,⟨Z1614,(zp true [19,38,47] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk49.1.2.1.2.2.2,(zp false [20,23] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z358 16),(zb 44 1 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),(R u16 Z358 16)⟩,⟨(R u56 Z1205 56),(R (R (zp true [7,41,59] [] 0 0 (by decide)) u72 72) u124 124),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1849,(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),Z1849,Z1849⟩,⟨(R (R Z2759 u38 38) u62 62),(zp false [53,57] [46] 0 1 (by decide)),(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨(R Z617 u80 80),(R (zp true [7,35] [32] 0 0 (by decide)) u72 72),(zp false [23,33,53] [] 0 0 (by decide)),(R Z617 u80 80)⟩,⟨Z1365,(zp true [11,28,38] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2056,(R (R (zp true [25,38,59] [] 0 0 (by decide)) u90 90) u124 124),Z2056,Z2056⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [3,39,54] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z980,(zp true [28,31] [32] 0 1 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z980⟩,⟨Z1487,(zp true [14,26,35] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk43.2.2.1.1.1,(zp true [35,38,47] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u56 Z3269 56),(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 26 2 (by decide)),(zp false [17,33,39] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1149,(R (R (zp true [7,22,25] [] 0 0 (by decide)) u72 72) u90 90),Z1149,Z1149⟩,⟨(R u16 Z1633 16),(R (zp true [21,22,62] [] 0 0 (by decide)) u86 86),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.2.2.2.2.2,(zp false [20,63] [46] 0 1 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 51 4 (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.1.2⟩,⟨Z1222,(zp true [11,14,62] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨Z1877,(zp true [22,28,47] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R Z2834 u120 120),(zp false [3,17,30] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z767,(zp true [11,31] [32] 0 1 (by decide)),(zp false [24,27,57] [] 0 0 (by decide)),Z767⟩,⟨Z1399,(zp true [11,41,47] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [26,31,47] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3073,(zp false [6,17,53] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨Z999,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),(zp false [30,53,54] [] 0 0 (by decide)),Z999⟩,⟨(R Z1517 u94 94),(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,20] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3319,(zp false [9,30,53] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z164,(zb 31 2 (by decide)),(zp false [18,20,33] [] 0 0 (by decide)),Z164⟩,⟨Z1166,(R (R (zp true [7,25,47] [] 0 0 (by decide)) u72 72) u90 90),Z1166,Z1166⟩,⟨(R (R Z1677 u80 80) u94 94),(R (zp true [21,28,31] [] 0 0 (by decide)) u86 86),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk113.2.1.1.2.2.2,(zp false [24,51] [40] 1 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z512,(zb 59 1 (by decide)),(zp false [20,39,63] [] 0 0 (by decide)),Z512⟩,⟨Z1299,(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),Z1299,Z1299⟩,⟨(R u102 Z1972 102),(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u56 Z2851 56),(zp false [3,20,39] [] 0 0 (by decide)),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u16 (R Z800 u14 14) 16),(zp true [14,47] [32] 0 1 (by decide)),(zp false [24,57,63] [] 0 0 (by decide)),(R u16 (R Z800 u14 14) 16)⟩,⟨Z1419,(zp true [14,19,62] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk43.1.2.2.2.1.2,(zp true [28,31,35] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk109.2.2.1.2.1,(zp false [6,27,54] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z1020,(R (R (zp true [7,11,21] [] 0 0 (by decide)) u72 72) u86 86),Z1020,Z1020⟩,⟨Z1579,(R (zp true [19,21,26] [] 0 0 (by decide)) u86 86),Z1579,Z1579⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [6,30] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3388,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z308,(zb 35 4 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z308⟩,⟨Z1186,(R (zp true [7,28,62] [] 0 0 (by decide)) u72 72),Z1186,Z1186⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [21,35,59] [] 0 0 (by decide)) u86 86) u124 124),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2678 u124 124),(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [7,11] [32] 0 0 (by decide)) u72 72),(zp false [23,27,30] [] 0 0 (by decide)),(R u16 Z576 16)⟩,⟨Z1318,(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),Z1318,Z1318⟩,⟨Z2023,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z2023,Z2023⟩,⟨Z2916,(zp false [3,27,53] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u86 86),(zp true [22,31] [32] 0 0 (by decide)),(zp false [27,53,57] [] 0 0 (by decide)),(R (R (R Z932 u66 66) u81 81) u86 86)⟩,⟨Z1439,(zp true [14,22,35] [] 0 0 (by decide)),Z1439,Z1439⟩,⟨bk107.2.1.1.2.1.1,(zp true [28,41,62] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3235,(zp false [9,17,27] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨Z1036,(R (zp true [7,14,26] [] 0 0 (by decide)) u72 72),Z1036,Z1036⟩,⟨Z1597,(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),Z1597,Z1597⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3489,(zp false [17,23,54] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(zb 22 3 (by decide)),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨Z1096,(R (zp true [7,19,62] [] 0 0 (by decide)) u72 72),Z1096,Z1096⟩,⟨Z1618,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1618,Z1618⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z362 16),(zb 47 1 (by decide)),(zp false [20,23,63] [] 0 0 (by decide)),(R u16 Z362 16)⟩,⟨Z1209,(R (R (zp true [7,59,62] [] 0 0 (by decide)) u72 72) u124 124),Z1209,Z1209⟩,⟨Z1853,(zp true [22,26,28] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u56 Z2789 56),(zp false [3,6,20] [] 0 0 (by decide)),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [7,41] [32] 0 1 (by decide)) u72 72),(zp false [23,39,63] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1381,(zp true [11,28,62] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨(R u56 Z2066 56),(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨bk43.2.2.2.1.1,(zp false [3,51,63] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨(R Z986 u81 81),(zp true [28,47] [32] 0 1 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R Z986 u81 81)⟩,⟨Z1492,(zp true [14,26,62] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk107.2.1.2.2.2.1,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u56 Z3273 56),(zp false [9,24,63] [] 0 0 (by decide)),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 27 3 (by decide)),(zp false [17,39,57] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1153,(R (zp true [7,22,35] [] 0 0 (by decide)) u72 72),Z1153,Z1153⟩,⟨(R u16 Z1639 16),(R (R (zp true [21,25,35] [] 0 0 (by decide)) u86 86) u90 90),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z459,(m.conC 3 (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z459⟩,⟨(R (R Z1252 u72 72) u120 120),(zp true [11,19,31] [] 0 0 (by decide)),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z1882,(zp true [22,31,38] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R Z2838 u120 120),(zp false [3,17,53] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),(R Z775 u80 80)⟩,⟨Z1407,(zp true [11,47,62] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨Z2155,(zp true [26,35,47] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z3077,(zp false [6,18,54] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨Z1003,(R (zp true [38,59] [16] 0 0 (by decide)) u124 124),(zp false [33,39,53] [] 0 0 (by decide)),Z1003⟩,⟨Z1530,(zp true [14,35,47] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨bk109.2.1.1.1.2,(zp false [3,39] [40] 1 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3326,(zp false [9,53,54] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z175,(zb 33 0 (by decide)),(zp false [18,23,27] [] 0 0 (by decide)),Z175⟩,⟨Z1173,(R (zp true [7,26,31] [] 0 0 (by decide)) u72 72),Z1173,Z1173⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [21,28,47] [] 0 0 (by decide)) u86 86),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u56 Z2633 56),(zp false [27,54] [46] 0 1 (by decide)),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 59 4 (by decide)),(zp false [20,51,63] [] 0 0 (by decide)),bk107.1.1.1.2.1.1⟩,⟨(R (R Z1305 u81 81) u90 90),(R (zp true [11,22,25] [] 0 0 (by decide)) u90 90),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u102 (R u70 Z1979 70) 102),(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),(R u102 (R u70 Z1979 70) 102),(R u102 (R u70 Z1979 70) 102)⟩,⟨(R u56 Z2855 56),(zp false [3,20,57] [] 0 0 (by decide)),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [19,38] [32] 0 1 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1423,(R (zp true [14,21,28] [] 0 0 (by decide)) u86 86),Z1423,Z1423⟩,⟨bk43.1.2.1.2.2.1,(zp true [28,31,62] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u126 Z3195 126),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z1024,(R (zp true [7,11,28] [] 0 0 (by decide)) u72 72),Z1024,Z1024⟩,⟨Z1583,(R (zp true [19,21,41] [] 0 0 (by decide)) u86 86),Z1583,Z1583⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [6,63] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3417,(zp false [17,20,51] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z321,(zb 38 3 (by decide)),(zp false [18,33,53] [] 0 0 (by decide)),Z321⟩,⟨Z1190,(R (zp true [7,31,47] [] 0 0 (by decide)) u72 72),Z1190,Z1190⟩,⟨Z1807,(R (R (zp true [21,38,59] [] 0 0 (by decide)) u86 86) u124 124),Z1807,Z1807⟩,⟨bk49.2.2.1.1.1,(zp false [30,54] [46] 0 1 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨Z589,(R (zp true [7,19] [32] 0 1 (by decide)) u72 72),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z589⟩,⟨Z1322,(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),Z1322,Z1322⟩,⟨Z2032,(R (zp true [25,31,38] [] 0 0 (by decide)) u90 90),Z2032,Z2032⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z941,(zp true [22,62] [32] 0 1 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z941⟩,⟨Z1456,(zp true [14,22,62] [] 0 0 (by decide)),Z1456,Z1456⟩,⟨bk107.2.1.1.2.1.2,(zp true [31,35,38] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3239,(zp false [9,17,53] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨Z1040,(R (zp true [7,14,38] [] 0 0 (by decide)) u72 72),Z1040,Z1040⟩,⟨Z1602,(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),Z1602,Z1602⟩,⟨bk113.1.1.1.2.1,(zp false [17,39] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3496,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.2.2,(zb 23 2 (by decide)),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.2⟩,⟨Z1102,(R (R (zp true [7,21,28] [] 0 0 (by decide)) u72 72) u86 86),Z1102,Z1102⟩,⟨Z1622,(R (zp true [21,22,26] [] 0 0 (by decide)) u86 86),Z1622,Z1622⟩,⟨bk49.1.2.1.1.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z372,(m.conC 10 (by decide)),(zp false [20,27,30] [] 0 0 (by decide)),Z372⟩,⟨(R u56 Z1214 56),(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1862,(zp true [22,26,41] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R u56 Z2796 56),(zp false [3,6,53] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [7,59] [32] 0 1 (by decide)) u72 72) u124 124),(zp false [23,53,54] [] 0 0 (by decide)),bk109.1.1.1.2.2.2⟩,⟨Z1387,(zp true [11,31,62] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨(R u102 Z2076 102),(zp true [26,28,31] [] 0 0 (by decide)),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨bk107.2.2.2.2.2.2,(zp false [6,9,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z991,(zp true [31,38] [32] 0 0 (by decide)),(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z991⟩,⟨Z1506,(zp true [14,28,41] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk45.1.2.2.2.2.2,(zp true [38,41,62] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3283,(zp false [9,27,63] [] 0 0 (by decide)),Z3283,Z3283⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 29 2 (by decide)),(zp false [17,51,63] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1158,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u72 72) u124 124),Z1158,Z1158⟩,⟨Z1656,(R (R (zp true [21,25,62] [] 0 0 (by decide)) u86 86) u90 90),Z1656,Z1656⟩,⟨bk49.2.1.1.1.1,(zp false [23,39] [46] 0 1 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z483,(m.conC 9 (by decide)),(zp false [20,30,39] [] 0 0 (by decide)),Z483⟩,⟨Z1266,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z1266,Z1266⟩,⟨Z1886,(zp true [22,35,38] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R u56 Z2843 56),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),(R u16 Z784 16)⟩,⟨Z1411,(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),Z1411,Z1411⟩,⟨Z2179,(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),Z2179,Z2179⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(zp false [6,20,53] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨Z1007,(zp true [41,47] [32] 0 1 (by decide)),(zp false [39,51,57] [] 0 0 (by decide)),Z1007⟩,⟨(R (R Z1545 u14 14) u62 62),(zp true [14,38,62] [] 0 0 (by decide)),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨bk109.1.2.1.2.1,(zp false [3,53] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3339,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),(zb 33 5 (by decide)),(zp false [18,24,63] [] 0 0 (by decide)),(R (R Z188 u66 66) u72 72)⟩,⟨Z1178,(R (R (zp true [7,26,59] [] 0 0 (by decide)) u72 72) u124 124),Z1178,Z1178⟩,⟨Z1745,(R (zp true [21,31,38] [] 0 0 (by decide)) u86 86),Z1745,Z1745⟩,⟨(R u56 Z2647 56),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨bk107.1.1.2.1.1,(m.conC 7 (by decide)),(zp false [20,54,63] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨Z1310,(zp true [11,22,35] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨(R (R u102 Z1990 102) u110 110),(R (zp true [25,26,38] [] 0 0 (by decide)) u90 90),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R u56 Z2859 56),(zp false [3,23,51] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z898,(R (zp true [21,28] [32] 0 1 (by decide)) u86 86),(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),Z898⟩,⟨Z1429,(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),Z1429,Z1429⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z1028,(R (zp true [7,11,41] [] 0 0 (by decide)) u72 72),Z1028,Z1028⟩,⟨Z1587,(R (zp true [19,22,25] [] 0 0 (by decide)) u90 90),Z1587,Z1587⟩,⟨Z2456,(zp false [17,18] [46] 0 1 (by decide)),Z2456,Z2456⟩,⟨Z3437,(zp false [17,20,63] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z343,(zb 41 1 (by decide)),(zp false [18,51,63] [] 0 0 (by decide)),Z343⟩,⟨Z1194,(R (zp true [7,35,41] [] 0 0 (by decide)) u72 72),Z1194,Z1194⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [21,47,59] [] 0 0 (by decide)) u86 86) u124 124),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.1,(zp false [33,63] [40] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z606,(R (R (zp true [7,25] [32] 0 0 (by decide)) u72 72) u90 90),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z606⟩,⟨Z1326,(zp true [11,26,31] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨Z2043,(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),Z2043,Z2043⟩,⟨Z2949,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z2949,Z2949⟩⟩,⟨⟨Z960,(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z960⟩,⟨(R Z1464 u124 124),(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk43.2.1.2.1.2.1,(zp true [31,35,62] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3252,(zp false [9,18,53] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨Z1051,(R (zp true [7,14,62] [] 0 0 (by decide)) u72 72),Z1051,Z1051⟩,⟨Z1606,(zp true [19,28,47] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,63] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3503,(zp false [17,24,51] [] 0 0 (by decide)),Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
