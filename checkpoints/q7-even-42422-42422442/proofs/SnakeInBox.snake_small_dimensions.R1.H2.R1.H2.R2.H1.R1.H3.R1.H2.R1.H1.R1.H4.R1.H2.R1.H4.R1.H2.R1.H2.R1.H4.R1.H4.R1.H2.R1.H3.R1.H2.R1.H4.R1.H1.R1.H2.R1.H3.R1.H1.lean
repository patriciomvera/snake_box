import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s31548 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178813) (lf 57349) (lf 57349)) (node (lf 352291) (lf 7084387480700872769566) (lf 352291) (lf 352291)) (node (lf 35738356244535) (lf 122607358967856) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892515) (lf 882782498147827724) (lf 1892515) (lf 1892515))) (node (node (lf 10268778631) (lf 3195253) (lf 10268778631) (lf 10268778631)) (node (lf 102815948431499) (lf 13825065006) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893181639) (lf 950360688256548912) (lf 13893181639) (lf 13893181639)) (node (lf 1925227) (lf 765703206855852070) (lf 1925227) (lf 1925227))) (node (node (lf 9346855575561) (lf 12885450816) (lf 9346855575561) (lf 9346855575561)) (node (lf 91277957943850287122169870) (lf 9150593972437638709312) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 999912930287337614) (lf 1099009165123027054) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028083) (lf 1071946878650122276) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6715326495144419672198) (lf 9150593946049359642640) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 1099000913752653832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901705) (lf 6051171644292049518604) (lf 8120901705) (lf 8120901705)) (node (lf 3252619) (lf 828759092486406192) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597575) (lf 3424585) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 9150539910550412492830) (lf 11611185285) (lf 11611185285)) (node (lf 105565935583390) (lf 1004400584444756004) (lf 105565935583390) (lf 105565935583390)) (node (lf 7852564517) (lf 738668408241160206) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403029131) (lf 1116999919636250640) (lf 10403029131) (lf 10403029131)) (node (lf 59926403964941) (lf 7600959378354602573878) (lf 59926403964941) (lf 59926403964941)) (node (lf 110514274869385) (lf 116010422599730) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788191944845590604) (lf 828759099197292592) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 88520417992845) (lf 13826023502) (lf 88520417992845) (lf 88520417992845)) (node (lf 12953460909) (lf 136352864600136) (lf 12953460909) (lf 12953460909)) (node (lf 12396644407632368042000) (lf 87970057519112) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16712130803) (lf 8707655927592038826022) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959676955) (lf 918817891967942680) (lf 3959676955) (lf 3959676955)) (node (lf 12953526455) (lf 950363984375562252) (lf 12953526455) (lf 12953526455)) (node (lf 680011) (lf 6272631652368769122316) (lf 680011) (lf 680011)) (node (lf 3457297) (lf 8707718983484380266544) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 15637733541) (lf 7822257251347178405932) (lf 15637733541) (lf 15637733541)) (node (lf 106115691323553) (lf 122606687060006) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047274535) (lf 792711603769704462) (lf 7047274535) (lf 7047274535))) (node (node (lf 11610988683) (lf 1008913529518686238) (lf 11610988683) (lf 11610988683)) (node (lf 130303739125901) (lf 7822284280641524072506) (lf 130303739125901) (lf 130303739125901)) (node (lf 8634004080183119200394) (lf 1071979319209607224) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127590605) (lf 130852622024764) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7748434236364146507923) (lf 9150296708473952649232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308920467) (lf 9298276022413756923988) (lf 16308920467) (lf 16308920467)) (node (lf 972894631594852500) (lf 765686708812726280) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1121531562716496056) (lf 8560081977201117233194) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10335977612) (lf 7822284261949826400280) (lf 10335977612) (lf 10335977612)) (node (lf 1531963) (lf 950352989393338382) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 765688906493804556) (lf 6241820749) (lf 6241820749)) (node (lf 3178789) (lf 1098979471933276216) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 10134560903) (lf 10134560903)) (node (lf 15637880969) (lf 864793387331960878) (lf 15637880969) (lf 15637880969)) (node (lf 97926681115941660810297348) (lf 950363986388828202) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1621361843598295112) (lf 855761999895183374) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 81604190059559036492267526) (lf 13087719478) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189316623) (lf 9298276008120105762874) (lf 26941189316623) (lf 26941189316623)) (node (lf 129756131049668) (lf 116011630723140) (lf 129756131049668) (lf 129756131049668)) (node (lf 130857723297968) (lf 6789194542823244169252) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 14295408773) (lf 9297996761853464100880) (lf 14295408773) (lf 14295408773)) (node (lf 1098979476094877844) (lf 1004396184519131144) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1728663) (lf 1044909887320457224) (lf 1728663) (lf 1728663)) (node (lf 68727329366077) (lf 1071950177185005610) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8191210140077751713934) (lf 9150593950447406153752) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 855786745484361882) (lf 950352989795991572) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 843877) (lf 8781442889593360089100) (lf 843877) (lf 843877)) (node (lf 3178801) (lf 1099005860212703292) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 155655) (lf 3326269) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 7527136360068471586846) (lf 1400995) (lf 1400995)) (node (lf 35738356211743) (lf 122608298491966) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990851) (lf 9003056020057410568204) (lf 1990851) (lf 1990851))) (node (node (lf 10268778629) (lf 3252619) (lf 10268778629) (lf 10268778629)) (node (lf 8633913990596238000266) (lf 15033172014) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893165191) (lf 1004407182319927344) (lf 13893165191) (lf 13893165191)) (node (lf 7449960491) (lf 792727003643379754) (lf 7449960491) (lf 7449960491))) (node (node (lf 44531361898505) (lf 1008916280780783688) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416622097) (lf 138551351017536) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535523156041) (lf 630578718649188360) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662549) (lf 1044925280483409956) (lf 16443662549) (lf 16443662549))) (node (node (lf 10330573011789929414664) (lf 136349106503696) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1515577) (lf 950349690724188172) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 639588116927201292) (lf 14564368585) (lf 14564368585)) (node (lf 3178761) (lf 8707691961886615994416) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3457357) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109418018) (lf 9298167906335885885470) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 35738356260921) (lf 122606553006116) (lf 35738356260921) (lf 35738356260921)) (node (lf 15638241477) (lf 747675607495917582) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 107212584632344) (lf 11476787339) (lf 11476787339)) (node (lf 33538393350157) (lf 9298077847537477845046) (lf 33538393350157) (lf 33538393350157)) (node (lf 972888033719779464) (lf 1044951123972915250) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13429788191944442740780) (lf 1071953479075741744) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 97317584773263) (lf 1117015865977405536) (lf 97317584773263) (lf 97317584773263)) (node (lf 1450129) (lf 113263388508236) (lf 1450129) (lf 1450129)) (node (lf 1728707) (lf 738665109706276872) (lf 1728707) (lf 1728707)) (node (lf 16577781943) (lf 91264834306086) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269899) (lf 7379517368183718068248) (lf 1269899) (lf 1269899)) (node (lf 16711622839) (lf 116007872626700) (lf 16711622839) (lf 16711622839)) (node (lf 2056415) (lf 7010501415318493364236) (lf 2056415) (lf 2056415)) (node (lf 3277077) (lf 8781713125362212110384) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 13221568645) (lf 13221568645)) (node (lf 12416508041) (lf 109962706092076) (lf 12416508041) (lf 12416508041)) (node (lf 106115624272032) (lf 122606687223846) (lf 106115624272032) (lf 106115624272032)) (node (lf 15638257863) (lf 8560081961807954444302) (lf 15638257863) (lf 15638257863))) (node (node (lf 11611021453) (lf 13087522846) (lf 11611021453) (lf 11611021453)) (node (lf 130303739076749) (lf 8265042167208377647162) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 14965932092) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 6272640672762163413028) (lf 1957999) (lf 1957999))) (node (node (lf 1243006692703223812) (lf 7084324422609508073488) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416606357) (lf 136354475212896) (lf 12416606357) (lf 12416606357)) (node (lf 729159) (lf 792708305234821128) (lf 729159) (lf 729159)) (node (lf 16980599027) (lf 801734196187250730) (lf 16980599027) (lf 16980599027))) (node (node (lf 10551960965571011592206) (lf 105563317338136) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 33539064487963) (lf 1004400582968360974) (lf 33539064487963) (lf 33539064487963)) (node (lf 778319) (lf 8560054939110678544396) (lf 778319) (lf 778319)) (node (lf 3309861) (lf 1062953972912341052) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3342697) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279761125512) (lf 927847081589604398) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 125908377215173) (lf 116009885892650) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835915977) (lf 765699907515662356) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 87420906365063) (lf 954870335869190202) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026184060943) (lf 9150485886046581620800) (lf 61026184060943) (lf 61026184060943)) (node (lf 129756131000460) (lf 1062972120760156228) (lf 129756131000460) (lf 129756131000460)) (node (lf 1990771) (lf 8560081973902582349860) (lf 1990771) (lf 1990771))) (node (node (lf 1677910023) (lf 9150449830861283524624) (lf 1677910023) (lf 1677910023)) (node (lf 31339772796967) (lf 1004403881100640264) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023623) (lf 7231979435594699227144) (lf 2023623) (lf 2023623)) (node (lf 16980590828) (lf 8707718980185845383210) (lf 16980590828) (lf 16980590828))) (node (node (lf 15100813471) (lf 138548666662936) (lf 15100813471) (lf 15100813471)) (node (lf 1126002723126591642) (lf 1004407180440879124) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 942183) (lf 828739301277106188) (lf 942183) (lf 942183)) (node (lf 3195187) (lf 8560172060188781084734) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 1315106069726666786) (lf 109961766567966) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 34638576082975) (lf 129757338665068) (lf 34638576082975) (lf 34638576082975)) (node (lf 7315726437) (lf 747685508603494414) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490069641) (lf 3219847) (lf 13490069641) (lf 13490069641)) (node (lf 33538393350187) (lf 7084387493895012302902) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729796874309) (lf 1044951123838697520) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 855777398426681386) (lf 15906726059) (lf 15906726059))) (node (node (lf 44533509398541) (lf 927853686511222860) (lf 44533509398541) (lf 44533509398541)) (node (lf 1369121227842879504) (lf 112163608428616) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 44535523123217) (lf 6272532570977943535624) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712114405) (lf 8781713118765142343716) (lf 16712114405) (lf 16712114405))) (node (node (lf 101715631349897) (lf 7084261376612771282968) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524816023577) (lf 950352989259120652) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711950553) (lf 6272559594774731063308) (lf 16711950553) (lf 16711950553)) (node (lf 3178765) (lf 96762392444976) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 1409359877) (lf 1409359877)) (node (lf 12282290311) (lf 138549069316126) (lf 12282290311) (lf 12282290311)) (node (lf 4362592313) (lf 1071979317867429924) (lf 4362592313) (lf 4362592313)) (node (lf 15906676901) (lf 765690006005432334) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 819744752982736926) (lf 1155085) (lf 1155085)) (node (lf 59927477723173) (lf 9298167919530025418806) (lf 59927477723173) (lf 59927477723173)) (node (lf 1044953874296242312) (lf 116010825252920) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104127639757) (lf 101165807665208) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 792713258540826760) (lf 1135043458626453624) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11289920815357227327522) (lf 136353133035596) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 64327135043605) (lf 6494001586253917896712) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131065) (lf 855775194034716710) (lf 8121131065) (lf 8121131065))) (node (node (lf 12550627475) (lf 7084387477402337886232) (lf 12550627475) (lf 12550627475)) (node (lf 16711688377) (lf 1062965519932293132) (lf 16711688377) (lf 16711688377)) (node (lf 1728667) (lf 9002749775282748817420) (lf 1728667) (lf 1728667)) (node (lf 3424537) (lf 1062947375842558002) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 11074183301) (lf 11074183301)) (node (lf 11879620745) (lf 116559775957036) (lf 11879620745) (lf 11879620745)) (node (lf 581699) (lf 1062972118746890278) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 7010591488410552565774) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758472325) (lf 13087637548) (lf 13758472325) (lf 13758472325)) (node (lf 1062946280693907596) (lf 9298077849736501100602) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344827885064449117683724) (lf 130856849883196) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911055) (lf 6789167521225479897124) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220755) (lf 918813493921431568) (lf 1220755) (lf 1220755)) (node (lf 16443138197) (lf 1004379691844468744) (lf 16443138197) (lf 16443138197)) (node (lf 103367511432038938879508502) (lf 801715505831755784) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846250171) (lf 8560118005998136262698) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521357615247) (lf 7600977376260437671960) (lf 88521357615247) (lf 88521357615247)) (node (lf 94905178124557991190806554) (lf 1004407180038225934) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1826975) (lf 6567833600744187363340) (lf 1826975) (lf 1826975)) (node (lf 3227943) (lf 1044942872669356092) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40133852274697) (lf 3309933) (lf 40133852274697) (lf 40133852274697)) (node (lf 32438747504683) (lf 12885426222) (lf 32438747504683) (lf 32438747504683)) (node (lf 7822338331541218279556) (lf 1062965521945559082) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908965) (lf 765693304540315668) (lf 1908965) (lf 1908965))) (node (node (lf 113810124955783) (lf 954870336271843392) (lf 113810124955783) (lf 113810124955783)) (node (lf 34637770743823) (lf 9150503900445091135552) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929465414) (lf 1062977069569114216) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577880243) (lf 8560118002699601379364) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671562903) (lf 109960827043856) (lf 10671562903) (lf 10671562903)) (node (lf 105015777091751) (lf 116007604191240) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 882780299124572168) (lf 1777753) (lf 1777753)) (node (lf 8389599297) (lf 1062942977796210730) (lf 8389599297) (lf 8389599297))) (node (node (lf 15100813465) (lf 1008893184392413214) (lf 15100813465) (lf 15100813465)) (node (lf 68723570860077) (lf 1062965520469164052) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892581) (lf 855760899175579660) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 1062957271447371844) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 1417381) (lf 112160789856286) (lf 1417381) (lf 1417381)) (node (lf 106115691372703) (lf 765702102982148132) (lf 106115691372703) (lf 106115691372703)) (node (lf 7852630117) (lf 1071944681774759950) (lf 7852630117) (lf 7852630117))) (node (node (lf 1006739467) (lf 878301992559493136) (lf 1006739467) (lf 1006739467)) (node (lf 24741897609229) (lf 9150449851752004452406) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485877828) (lf 1071972721602969648) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16846250155) (lf 1062942981286101034) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389090457605750796) (lf 1135019269370642508) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12953460909) (lf 9150593976835685220424) (lf 12953460909) (lf 12953460909)) (node (lf 53331750395921) (lf 639585919246123016) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980549845) (lf 8707628905994274553894) (lf 16980549845) (lf 16980549845))) (node (node (lf 7969822186296669536392) (lf 86871619387416) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526455) (lf 950357387305697292) (lf 12953526455) (lf 12953526455)) (node (lf 16711884953) (lf 765699906978791436) (lf 16711884953) (lf 16711884953)) (node (lf 3326221) (lf 1098975073886765104) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483134469) (lf 3293521) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 1116987273641312300) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362543153) (lf 1004399485067329574) (lf 4362543153) (lf 4362543153)) (node (lf 1892455) (lf 8707628892800135020558) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 900827138461597726) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 138550679928886) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772262603) (lf 122607895183416) (lf 15772262603) (lf 15772262603)) (node (lf 15906676909) (lf 107762877497404) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 16913031292) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 136353267253326) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771141) (lf 6494019600652427411464) (lf 134704738771141) (lf 134704738771141)) (node (lf 1121531563521933528) (lf 792726996932493354) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10403094669) (lf 102264782405656) (lf 10403094669) (lf 10403094669)) (node (lf 12953526425) (lf 1099000914021089292) (lf 12953526425) (lf 12953526425)) (node (lf 1126021966727823514) (lf 8781397853597086302220) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3440927) (lf 101160438956088) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3162467) (lf 1006706695) (lf 1006706695)) (node (lf 15637717129) (lf 138550008840236) (lf 15637717129) (lf 15637717129)) (node (lf 1613893) (lf 950357389318963242) (lf 1613893) (lf 1613893)) (node (lf 1621361843598311524) (lf 1044913185855340558) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 25840603766799) (lf 1597486) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637904994347) (lf 116560715481146) (lf 34637904994347) (lf 34637904994347)) (node (lf 130305886871749) (lf 1062972120357503038) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040927409) (lf 8560054952304818077732) (lf 16040927409) (lf 16040927409))) (node (node (lf 14295441557) (lf 1134986279256440848) (lf 14295441557) (lf 14295441557)) (node (lf 16443023509) (lf 1004392885984198664) (lf 16443023509) (lf 16443023509)) (node (lf 2023641) (lf 828737103596027912) (lf 2023641) (lf 2023641)) (node (lf 8389566573) (lf 882798990016872490) (lf 8389566573) (lf 8389566573))) (node (node (lf 105014031999119) (lf 8265096191712208519192) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015911211163) (lf 1062965520066510862) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101313240) (lf 7231916387398939181068) (lf 15101313240) (lf 15101313240)) (node (lf 3162411) (lf 129749620490300) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205143287027277830) (lf 3285391) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90067113590792198824411146) (lf 1117004865827602478) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1630279) (lf 1098994318964588586) (lf 1630279) (lf 1630279)) (node (lf 16712016073) (lf 765702107344224292) (lf 16712016073) (lf 16712016073))) (node (node (lf 927828394321764490) (lf 1116999922857476160) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 61027123585063) (lf 113262583201856) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644899552838074382) (lf 1099005867393450088) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727597867093) (lf 882795691481989156) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159251) (lf 9150512881256066826256) (lf 12282159251) (lf 12282159251)) (node (lf 105015642742935) (lf 1062965519663857672) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385241) (lf 1071931485487497224) (lf 5973385241) (lf 5973385241)) (node (lf 3187075) (lf 9003074050948594499626) (lf 3187075) (lf 3187075))) (node (node (lf 106113677861009) (lf 7084369466302363254814) (lf 106113677861009) (lf 106113677861009)) (node (lf 1423205656265465914) (lf 122606687879206) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1876131) (lf 1062926485121630220) (lf 1876131) (lf 1876131)) (lf 3277113))))) (node (node (node (node (node (lf 90117) (lf 3195197) (lf 90117) (lf 90117)) (node (lf 417827) (lf 8264979101420431556638) (lf 417827) (lf 417827)) (node (lf 35738356244527) (lf 122607895838776) (lf 35738356244527) (lf 35738356244527)) (node (lf 1990891) (lf 1044912086343876620) (lf 1990891) (lf 1990891))) (node (node (lf 13490004103) (lf 3277173) (lf 13490004103) (lf 13490004103)) (node (lf 837764100167843978) (lf 1117009263874179118) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15503794375) (lf 1004403883784994864) (lf 15503794375) (lf 15503794375)) (node (lf 7449976939) (lf 792724804620124198) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854093) (lf 13087801408) (lf 26939175854093) (lf 26939175854093)) (node (lf 1450033) (lf 123158187999296) (lf 1450033) (lf 1450033)) (node (lf 1071978770998050958) (lf 5239505895649074839560) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136905641320661) (lf 1098968476816998436) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1253401) (lf 9298167898639304491024) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 1004380791624548364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973286937) (lf 6124958620587021942796) (lf 5973286937) (lf 5973286937)) (node (lf 3285391) (lf 7010591507102250238000) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 3457353) (lf 1204363) (lf 1204363)) (node (lf 15369347237) (lf 9298113863140357341214) (lf 15369347237) (lf 15369347237)) (node (lf 105565935550622) (lf 116009483075620) (lf 105565935550622) (lf 105565935550622)) (node (lf 6778560549) (lf 8707601871202370748430) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476770955) (lf 1135014318145765392) (lf 11476770955) (lf 11476770955)) (node (lf 33538393350181) (lf 8265042165009354391606) (lf 33538393350181) (lf 33538393350181)) (node (lf 119310502109321) (lf 122607492366386) (lf 119310502109321) (lf 119310502109321)) (node (lf 13429788191944845590572) (lf 96767761154096) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 97316511015053) (lf 1008922877850550356) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879686289) (lf 138551887888456) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 1062937482117349384) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 828753594928267302) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959644171) (lf 927825091356901400) (lf 3959644171) (lf 3959644171)) (node (lf 106115288719513) (lf 1004407179904008204) (lf 106115288719513) (lf 106115288719513)) (node (lf 614427) (lf 6493992581253686394892) (lf 614427) (lf 614427)) (node (lf 3522833) (lf 9002866888664269963312) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9463472261) (lf 3408215) (lf 9463472261) (lf 9463472261)) (node (lf 12416589991) (lf 9150422824656682041388) (lf 12416589991) (lf 12416589991)) (node (lf 106115288670369) (lf 1004407181648838694) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449927719) (lf 7010555459613533536270) (lf 7449927719) (lf 7449927719))) (node (node (lf 13758472331) (lf 1116999920575774750) (lf 13758472331) (lf 13758472331)) (node (lf 97318390243469) (lf 9150449853951027707962) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 122608297689148) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 134151156957244) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1220629) (lf 9297870661063897497616) (lf 1220629) (lf 1220629)) (node (lf 133603213631667) (lf 136353669906516) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098997070630109332) (lf 8560054936911655288840) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1121530463204868280) (lf 8707655929791062081578) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10738630796) (lf 8265006119719660945432) (lf 10738630796) (lf 10738630796)) (node (lf 34638710399027) (lf 1004396184921784334) (lf 34638710399027) (lf 34638710399027)) (node (lf 8389369941) (lf 7010528436916257636364) (lf 8389369941) (lf 8389369941)) (node (lf 3195173) (lf 882809985133166652) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3228009) (lf 11208302727) (lf 11208302727)) (node (lf 828759099600830600) (lf 1116994970222805038) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 97926681115943859833552900) (lf 1004407181917274154) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712016103) (lf 8560145012202737745934) (lf 16712016103) (lf 16712016103))) (node (node (lf 81605370723237347941498886) (lf 864793393975787578) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 61026184060967) (lf 136351925076026) (lf 61026184060967) (lf 61026184060967)) (node (lf 112713499443340) (lf 122608700489796) (lf 112713499443340) (lf 112713499443340)) (node (lf 15973843120) (lf 792723698397610020) (lf 15973843120) (lf 15973843120))) (node (node (lf 1745045) (lf 102264245534736) (lf 1745045) (lf 1745045)) (node (lf 134152365310100) (lf 1004399483054063624) (lf 134152365310100) (lf 134152365310100)) (node (lf 1827015) (lf 1062924286098374664) (lf 1827015) (lf 1827015)) (node (lf 139105067245805) (lf 1098971775351881770) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10805829785) (lf 9298167903037351002136) (lf 10805829785) (lf 10805829785)) (node (lf 1126004372998078634) (lf 1004396185324437524) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 876645) (lf 9002803818478277361676) (lf 876645) (lf 876645)) (node (lf 3211569) (lf 1071986461069115452) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 548871) (lf 548871)) (node (lf 1466531) (lf 7600923336363444011038) (lf 1466531) (lf 1466531)) (node (lf 35738356146207) (lf 14966587472) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990819) (lf 9003074034455920082956) (lf 1990819) (lf 1990819))) (node (node (lf 110511187370117) (lf 3424633) (lf 110511187370117) (lf 110511187370117)) (node (lf 1053944578863022218) (lf 1135043453861691438) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15503777927) (lf 950367285326413872) (lf 15503777927) (lf 15503777927)) (node (lf 16040960235) (lf 801734202898137130) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398543) (lf 1135017070347386952) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416605713) (lf 8265060189303468556360) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412365) (lf 630578719991365640) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104933028069) (lf 1062939679261327396) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330573028832560988180) (lf 138548129792016) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953558553) (lf 1004392886252634124) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711885013) (lf 639588118269378572) (lf 16711885013) (lf 16711885013)) (node (lf 3227913) (lf 9002839867066505691184) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 123155906297886) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 35738356260913) (lf 1044957720103157796) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638241445) (lf 8707610878401625505806) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 10939990040) (lf 13624270987) (lf 13624270987)) (node (lf 59927477755949) (lf 112162400469046) (lf 59927477755949) (lf 59927477755949)) (node (lf 1044945627757707400) (lf 1062965522482430002) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16980484331) (lf 1098975076840013872) (lf 16980484331) (lf 16980484331))) (node (node (lf 88520417976457) (lf 1135030264486920288) (lf 88520417976457) (lf 88520417976457)) (node (lf 12953460881) (lf 116561923440716) (lf 12953460881) (lf 12953460881)) (node (lf 1990867) (lf 738665111048454152) (lf 1990867) (lf 1990867)) (node (lf 2039929) (lf 1044926379994873894) (lf 2039929) (lf 2039929))) (node (node (lf 1532059) (lf 8264961083723387158552) (lf 1532059) (lf 1532059)) (node (lf 136901614297241) (lf 122604942393356) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826971) (lf 738667310071709708) (lf 1826971) (lf 1826971)) (node (lf 3293461) (lf 9003074054247129382960) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (node (lf 15637880999) (lf 112161729380396) (lf 15637880999) (lf 15637880999)) (node (lf 106115624206496) (lf 1044951123167608870) (lf 106115624206496) (lf 106115624206496)) (node (lf 15638257831) (lf 8707655914397899292686) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758505101) (lf 878304193461829676) (lf 13758505101) (lf 13758505101)) (node (lf 792728653582860428) (lf 9298059835337991585850) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 59928551661581) (lf 127557509644348) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648378493627318318) (lf 747687702123823140) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10182981044251920580612) (lf 94567664025616) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16443187379) (lf 138553498501216) (lf 16443187379) (lf 16443187379)) (node (lf 729111) (lf 7010555456314998652936) (lf 729111) (lf 729111)) (node (lf 16980599019) (lf 8707664936990316838954) (lf 16980599019) (lf 16980599019))) (node (node (lf 10551960982613777399830) (lf 7822320290746845429784) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 67624059232307) (lf 1004403881503293454) (lf 67624059232307) (lf 67624059232307)) (node (lf 778271) (lf 8707628891700623392780) (lf 778271) (lf 778271)) (node (lf 3326245) (lf 1071961172301299772) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3195245) (lf 13355835527) (lf 13355835527)) (node (lf 1044936280432230536) (lf 1008911876090232878) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 117111478853765) (lf 122606955659306) (lf 117111478853765) (lf 117111478853765)) (node (lf 16712016103) (lf 87970862825492) (lf 16712016103) (lf 16712016103))) (node (node (lf 113809185431687) (lf 1135009371618508858) (lf 113809185431687) (lf 113809185431687)) (node (lf 34637770743847) (lf 9298059838636526469184) (lf 34637770743847) (lf 34637770743847)) (node (lf 1695823) (lf 1098994320709419076) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 8707655926492527198244) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691192343) (lf 9298023783451228373008) (lf 3691192343) (lf 3691192343)) (node (lf 34638441930791) (lf 116007604027400) (lf 34638441930791) (lf 34638441930791)) (node (lf 1630359) (lf 855758701360300040) (lf 1630359) (lf 1630359)) (node (lf 139105000128748) (lf 882798990822244394) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 106113677910169) (lf 94568603549726) (lf 106113677910169) (lf 106113677910169)) (node (lf 9224227823600260169882) (lf 1004410478975811604) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 8560117989505461846028) (lf 942187) (lf 942187)) (node (lf 3227955) (lf 1044939574134571070) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 10773348923200854310916) (lf 7600977379558972555294) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 34638307647519) (lf 130856850292846) (lf 34638307647519) (lf 34638307647519)) (node (lf 7852597349) (lf 765699907113009166) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490135177) (lf 3416479) (lf 13490135177) (lf 13490135177)) (node (lf 26941055131661) (lf 9297996782744185028662) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120437257) (lf 1044957720908464176) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846282987) (lf 882798996190953514) (lf 16846282987) (lf 16846282987))) (node (node (lf 44533509398537) (lf 954875284275494988) (lf 44533509398537) (lf 44533509398537)) (node (lf 11215908654132681342992) (lf 8265069196502723313736) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750412305) (lf 6493893499862860808200) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712114389) (lf 9003074047650059616292) (lf 16712114389) (lf 16712114389))) (node (node (lf 6789122479188201341064) (lf 7600770210677578252312) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1405158271937331224) (lf 1004396184787566604) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 15101272217) (lf 6493920523659648335884) (lf 15101272217) (lf 15101272217)) (node (lf 3195149) (lf 1044931877553012784) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3539279) (lf 2483101701) (lf 2483101701)) (node (lf 15503646887) (lf 819749693805674540) (lf 15503646887) (lf 15503646887)) (node (lf 35738222010417) (lf 1099000915631702052) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443547845) (lf 7010528438015769264142) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217707533) (lf 878301993499017246) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403915789) (lf 123157516910646) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663051) (lf 122607895019576) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 855785095008075832) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 792721505079378060) (lf 16644333688) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11289920813158002606098) (lf 138552156323916) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102762974726248130400632900) (lf 747672308961034248) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528306077753) (lf 8781713119864653971494) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627467) (lf 7379535382582227583000) (lf 12550627467) (lf 12550627467)) (node (lf 1515673) (lf 1062972117002059788) (lf 1515673) (lf 1515673)) (node (lf 2056395) (lf 6272640659568023879692) (lf 2056395) (lf 2056395)) (node (lf 3473689) (lf 8707718984583891894322) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 13221666949) (lf 13221666949)) (node (lf 15637815461) (lf 9150593961442522431532) (lf 15637815461) (lf 15637815461)) (node (lf 1614019) (lf 1071979318001647654) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 855761998687207438) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13758734477) (lf 107215269134382) (lf 13758734477) (lf 13758734477)) (node (lf 1062944631225090188) (lf 112162668904506) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947084) (lf 134154579509308) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407344877774) (lf 765702100633337892) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14295408787) (lf 927820693310390288) (lf 14295408787) (lf 14295408787)) (node (lf 12416491669) (lf 1004380791356112904) (lf 12416491669) (lf 12416491669)) (node (lf 1777875) (lf 828737102253850632) (lf 1777875) (lf 1777875)) (node (lf 1135045111048913082) (lf 8707691958588081111082) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 88521357582479) (lf 9298077831044803428376) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015911276715) (lf 1004410478573158414) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843297) (lf 6789194529629104635916) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 1062957271447273532) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9739988966106397196292) (lf 3342701) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 13422362670) (lf 58827831877675) (lf 58827831877675)) (node (lf 8412634141899923931268) (lf 1062972119015325738) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899593) (lf 792714902304587796) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 711647915559436422) (lf 1008911880586788928) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 61027123585067) (lf 9298077853035035983936) (lf 61027123585067) (lf 61027123585067)) (node (lf 100948774286038799349235726) (lf 1062977070374420584) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846315699) (lf 8707691955289546227748) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893319) (lf 9150503874056812068880) (lf 10268893319) (lf 10268893319)) (node (lf 105015642841255) (lf 122604673957896) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288981) (lf 8707745983091911983112) (lf 6510288981) (lf 6510288981)) (node (lf 8389402689) (lf 8707908131370195288106) (lf 8389402689) (lf 8389402689))) (node (node (lf 12953329809) (lf 1116979577059917854) (lf 12953329809) (lf 12953329809)) (node (lf 68723839311917) (lf 1062972117538930708) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925349) (lf 882782497342455820) (lf 1925349) (lf 1925349)) (node (lf 3178809) (lf 8707908145663846449220) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 1138823) (lf 1138823)) (node (lf 11611185285) (lf 9150512888952648220702) (lf 11611185285) (lf 11611185285)) (node (lf 105015911309471) (lf 1004396186398179364) (lf 105015911309471) (lf 105015911309471)) (node (lf 7315693637) (lf 6272631653468280750094) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885787659) (lf 878307490117713936) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964965) (lf 9298023804341949300790) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135164195684672269221896) (lf 1071979318672736304) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15772246187) (lf 1071950180540858410) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389090457605750792) (lf 13691543628) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11879686289) (lf 9298167929425630068808) (lf 11879686289) (lf 11879686289)) (node (lf 53331750363153) (lf 666607517010395144) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298276040563618513108) (lf 792724797909237798) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7969822190145161576584) (lf 7822194189957278826520) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515703) (lf 950360685840629772) (lf 1515703) (lf 1515703)) (node (lf 9150593986187708924056) (lf 792721504743063564) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3162383) (lf 7231979457584931782704) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 4630618117) (lf 4630618117)) (node (lf 11879637157) (lf 1135001672419229740) (lf 11879637157) (lf 11879637157)) (node (lf 11806208975238779568176) (lf 1004400584578973734) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449944167) (lf 9002776797980024717326) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797121270128132100) (lf 918841536971112478) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130304007577771) (lf 7379562422871689527354) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980235) (lf 1044951124375568440) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 10738073660) (lf 16980484301) (lf 16980484301))) (node (node (lf 3422724115) (lf 9297843639466133225488) (lf 3422724115) (lf 3422724115)) (node (lf 16308953267) (lf 138552290541646) (lf 16308953267) (lf 16308953267)) (node (lf 119311307415701) (lf 765686707470549000) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531563521933496) (lf 7010555475006696325162) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10805747853) (lf 7379562404179991855128) (lf 10805747853) (lf 10805747853)) (node (lf 16711688377) (lf 122606285078542) (lf 16711688377) (lf 16711688377)) (node (lf 6510321749) (lf 6494019602851450667020) (lf 6510321749) (lf 6510321749)) (node (lf 3473695) (lf 1044936275599523896) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 2617319431) (lf 2617319431)) (node (lf 12416589961) (lf 837769590141796398) (lf 12416589961) (lf 12416589961)) (node (lf 46734412161093) (lf 950360687853895722) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621353597059760200) (lf 1062927584633257998) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 43432789811215) (lf 864791194952532022) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941189349391) (lf 9150593969139103825978) (lf 26941189349391) (lf 26941189349391)) (node (lf 112713566560397) (lf 1071979319612260414) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906709681) (lf 8707628904894762926116) (lf 15906709681) (lf 15906709681))) (node (node (lf 10268876933) (lf 9664053264) (lf 10268876933) (lf 10268876933)) (node (lf 101167016476820) (lf 950350789967396872) (lf 101167016476820) (lf 101167016476820)) (node (lf 1777815) (lf 855758700152324104) (lf 1777815) (lf 1777815)) (node (lf 8389566525) (lf 93463857561642) (lf 8389566525) (lf 8389566525))) (node (node (lf 8191075032088930599054) (lf 9150539907251877609496) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 138001528610987) (lf 1062972117136277518) (lf 138001528610987) (lf 138001528610987)) (node (lf 123709958062240) (lf 792710505600253964) (lf 123709958062240) (lf 123709958062240)) (node (lf 3195179) (lf 130849266335804) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205143287027277828) (lf 3342703) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 90068884532267570048622626) (lf 13690830894) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 5302198343) (lf 1099000916034355242) (lf 5302198343) (lf 5302198343)) (node (lf 2040041) (lf 792723705108496420) (lf 2040041) (lf 2040041))) (node (node (lf 927828394321764486) (lf 1135012670153392192) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 61026049777679) (lf 8265096213702441074752) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717199) (lf 1071986467847127148) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724936103172250681444) (lf 90165322678308) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10671546503) (lf 9298086833846011674640) (lf 10671546503) (lf 10671546503)) (node (lf 135802505322663) (lf 1062972116733624328) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288969) (lf 1098953083654373384) (lf 6510288969) (lf 6510288969)) (node (lf 3195139) (lf 6789203556619568693296) (lf 3195139) (lf 3195139))) (node (node (lf 8265006124671624741008) (lf 7379517371482252951582) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1423205656064114732) (lf 116009886548010) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1925351) (lf 1071933684510588940) (lf 1925351) (lf 1925351)) (lf 3309881))))) (node (node (node (node (node (lf 155653) (lf 3244349) (lf 155653) (lf 155653)) (node (lf 1351843) (lf 102265185058846) (lf 1351843) (lf 1351843)) (node (lf 35738356244511) (lf 14161281084) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925315) (lf 1062926485121794060) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432581) (lf 3309941) (lf 84122371432581) (lf 84122371432581)) (node (lf 1053944578930204834) (lf 1117015860944044078) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13490512007) (lf 116010288382000) (lf 13490512007) (lf 13490512007)) (node (lf 7315742795) (lf 91270203015206) (lf 7315742795) (lf 7315742795))) (node (node (lf 44531361898509) (lf 918844288233209928) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416622125) (lf 9298276011418640646208) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071978770998018190) (lf 6272523563778688778248) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712114419) (lf 8707718976887310499876) (lf 16712114419) (lf 16712114419))) (node (node (lf 31337759285257) (lf 123154966773776) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 1004384090159480844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901657) (lf 6272532573176966791180) (lf 8120901657) (lf 8120901657)) (node (lf 3318163) (lf 7231952435987167510576) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 3375437) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 116558836432926) (lf 1368103) (lf 1368103)) (node (lf 105015844192414) (lf 122606552842276) (lf 105015844192414) (lf 105015844192414)) (node (lf 15906709733) (lf 6272640660667535507470) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624254603) (lf 10939924496) (lf 13624254603) (lf 13624254603)) (node (lf 26941055082509) (lf 9298059833138968330294) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 950367285460631602) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429720636300764741676) (lf 882802294725836848) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 88520417992841) (lf 14228414548) (lf 88520417992841) (lf 88520417992841)) (node (lf 12953460881) (lf 8265069198701746569292) (lf 12953460881) (lf 12953460881)) (node (lf 696403) (lf 6272631650169745866760) (lf 696403) (lf 696403)) (node (lf 16712130743) (lf 855775192826740774) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302683) (lf 1134990677302951960) (lf 1302683) (lf 1302683)) (node (lf 136902151184567) (lf 950367282910494732) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608356753915930) (lf 6789140486433576091660) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178773) (lf 8707908134668730171440) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 11879637129) (lf 102266124582956) (lf 11879637129) (lf 11879637129)) (node (lf 869299194036617376) (lf 950367284655325222) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16040927463) (lf 7231916388498450808846) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731940485) (lf 1134996726899245086) (lf 9731940485) (lf 9731940485)) (node (lf 130304007577765) (lf 9298023806540972556346) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162629) (lf 116011630624828) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 882809991307231294) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46730922074131) (lf 86871082516496) (lf 46730922074131) (lf 46730922074131)) (node (lf 8929061901273685835922) (lf 138552693194836) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098995421161226388) (lf 8707628889501600137224) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056315) (lf 8781442906086034505770) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 9150449835259330035736) (lf 1302559) (lf 1302559)) (node (lf 34638710399019) (lf 950356287928270862) (lf 34638710399019) (lf 34638710399019)) (node (lf 8389369933) (lf 7231889365801174908940) (lf 8389369933) (lf 8389369933)) (node (lf 3227941) (lf 104458973855804) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355786375) (lf 3260777) (lf 13355786375) (lf 13355786375)) (node (lf 1044936280432230564) (lf 12482723886) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 117111747322053) (lf 950367284923760682) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257865) (lf 882783597659455502) (lf 15638257865) (lf 15638257865))) (node (node (lf 81605370723245044522893318) (lf 900827140340645946) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 34637904994319) (lf 138550948364346) (lf 34637904994319) (lf 34637904994319)) (node (lf 129756131049612) (lf 1044951125180874820) (lf 129756131049612) (lf 129756131049612)) (node (lf 15973810352) (lf 7010555471708161441828) (lf 15973810352) (lf 15973810352))) (node (node (lf 14295408773) (lf 7600923328666862616592) (lf 14295408773) (lf 14295408773)) (node (lf 134152767963284) (lf 950357387037261832) (lf 134152767963284) (lf 134152767963284)) (node (lf 2023647) (lf 1071931485487333384) (lf 2023647) (lf 2023647)) (node (lf 139105000128748) (lf 855777393057972266) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10805829777) (lf 123155503644696) (lf 10805829777) (lf 10805829777)) (node (lf 1126004372998078618) (lf 1004399483859370004) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 942181) (lf 801717703512834060) (lf 942181) (lf 942181)) (node (lf 3244337) (lf 1099008059235991612) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3506497) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 7822284265248361283614) (lf 1351717) (lf 1351717)) (node (lf 34638576148527) (lf 127558315409512) (lf 34638576148527) (lf 34638576148527)) (node (lf 8929278100447367282850) (lf 6272559595874242691086) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10268844169) (lf 3449251) (lf 10268844169) (lf 10268844169)) (node (lf 1417261) (lf 16643981358) (lf 1417261) (lf 1417261)) (node (lf 8486430125394151096454) (lf 1004410480854859824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 828755800662409258) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175837705) (lf 13423108168) (lf 26939175837705) (lf 26939175837705)) (node (lf 11215908654132681342992) (lf 9150503904843137646664) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535523155985) (lf 720654014831771656) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104933028053) (lf 8707908128071660404772) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10330573028832560988168) (lf 711652307095502872) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 66524816023607) (lf 950350790235832332) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564368537) (lf 8707502790911056789516) (lf 14564368537) (lf 14564368537)) (node (lf 3293449) (lf 855780690384879664) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3408207) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 9298275992726942973982) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362592317) (lf 1062965521542905892) (lf 4362592317) (lf 4362592317)) (node (lf 16443613413) (lf 6494019603950962294798) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476885643) (lf 13087473688) (lf 11476885643) (lf 11476885643)) (node (lf 59926672416781) (lf 113261912113206) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262138234951729288) (lf 1071979318806954034) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726093) (lf 97867272781874) (lf 15906726093) (lf 15906726093))) (node (node (lf 97316510998665) (lf 15033720928) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466419) (lf 123158993305676) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 8707601867903835865096) (lf 1728659) (lf 1728659)) (node (lf 8121147497) (lf 1062940778772791334) (lf 8121147497) (lf 8121147497))) (node (node (lf 10671579283) (lf 9297978751853001097240) (lf 10671579283) (lf 10671579283)) (node (lf 1581241) (lf 1044951121422778380) (lf 1581241) (lf 1581241)) (node (lf 1728715) (lf 8560027917512914272268) (lf 1728715) (lf 1728715)) (node (lf 3375385) (lf 828760191998033970) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 11074117765) (lf 11074117765)) (node (lf 15637733513) (lf 113261241024556) (lf 15637733513) (lf 15637733513)) (node (lf 106115221553312) (lf 1044957720237375526) (lf 106115221553312) (lf 106115221553312)) (node (lf 16577847527) (lf 9002803819577788989454) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552868493) (lf 878307491996762156) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693907620) (lf 109963645616186) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939109294114947140) (lf 129756532932668) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503516619794991923246) (lf 6494019616045590200356) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1243039678052057092) (lf 864770297587679248) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12013838485) (lf 138555109113976) (lf 12013838485) (lf 12013838485)) (node (lf 680007) (lf 792708306576998408) (lf 680007) (lf 680007)) (node (lf 16980598971) (lf 828755793951522858) (lf 16980598971) (lf 16980598971))) (node (node (lf 10551960982613777399822) (lf 9150485864056349065240) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638576115755) (lf 116008006680590) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843423) (lf 8781415867995595816972) (lf 1843423) (lf 1843423)) (node (lf 3162407) (lf 1098982770468175932) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936280432214152) (lf 1116998268757737518) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 125908377247941) (lf 1044951123436044330) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257865) (lf 1062937482922655764) (lf 15638257865) (lf 15638257865))) (node (node (lf 113810124972175) (lf 12483584058) (lf 113810124972175) (lf 113810124972175)) (node (lf 25841409253391) (lf 109964048269376) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523139599) (lf 1099000917779185732) (lf 44535523139599) (lf 44535523139599)) (node (lf 16846332147) (lf 9002803831672416895012) (lf 16846332147) (lf 16846332147))) (node (node (lf 3691241495) (lf 105562780467216) (lf 3691241495) (lf 3691241495)) (node (lf 34638307680295) (lf 122604673794056) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023575) (lf 8560145008904202862600) (lf 2023575) (lf 2023575)) (node (lf 16980541676) (lf 8560172049193664806954) (lf 16980541676) (lf 16980541676))) (node (node (lf 10805780625) (lf 864777994169073694) (lf 10805780625) (lf 10805780625)) (node (lf 35738222026797) (lf 122605479264276) (lf 35738222026797) (lf 35738222026797)) (node (lf 942147) (lf 8707691942095406694412) (lf 942147) (lf 942147)) (node (lf 3277107) (lf 1071961172301447230) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (node (lf 1315106069256880132) (lf 9150503881753393463326) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 106115691405495) (lf 1004393987374891044) (lf 106115691405495) (lf 106115691405495)) (node (lf 7047258181) (lf 792721504877281294) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379382255801213173892) (lf 3383707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416811) (lf 102266795671606) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729259970569) (lf 1062965522348212272) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 93469226434602) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035244958226898321416) (lf 1008918479804039244) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1369129474381430800) (lf 113263120072776) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 53331750395977) (lf 6789041405042750504968) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664461525) (lf 6494019617145101828134) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7969714099905612644488) (lf 7822131139562495524888) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1405189058732695606) (lf 950356287794053132) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 16711885001) (lf 666609714691473420) (lf 16711885001) (lf 16711885001)) (node (lf 3244301) (lf 1062946276330930224) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3211601) (lf 4630585349) (lf 4630585349)) (node (lf 15503515783) (lf 837764092583591980) (lf 15503515783) (lf 15503515783)) (node (lf 4362575929) (lf 950352991003951142) (lf 4362575929) (lf 4362575929)) (node (lf 16443547813) (lf 7231889366900686536718) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887652990688889487364) (lf 878304192522305566) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59927477723149) (lf 9298276005921082507318) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302231115) (lf 1004407182856798264) (lf 5302231115) (lf 5302231115)) (node (lf 16980484325) (lf 1062950677867495480) (lf 16980484325) (lf 16980484325))) (node (node (lf 792721505079378056) (lf 16644595832) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 11289920815357025861650) (lf 116562057658446) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 102762089264516544363790356) (lf 7010510420318724866056) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121032761) (lf 6567833617236861780010) (lf 8121032761) (lf 8121032761))) (node (node (lf 10805797013) (lf 8264979098121896673304) (lf 10805797013) (lf 10805797013)) (node (lf 2039993) (lf 1071979316256817164) (lf 2039993) (lf 2039993)) (node (lf 1663131) (lf 6494001588452941152268) (lf 1663131) (lf 1663131)) (node (lf 3359007) (lf 1062947375842721842) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 12416491657) (lf 123156845821996) (lf 12416491657) (lf 12416491657)) (node (lf 1630403) (lf 950356289807319082) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 882783596854083598) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 123158389325870) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693858444) (lf 113262180548666) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100344827939107644646129676) (lf 134155384815676) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040960233) (lf 7010528450110397169700) (lf 16040960233) (lf 16040960233))) (node (node (lf 10268876933) (lf 1008885487811018768) (lf 10268876933) (lf 10268876933)) (node (lf 16443187365) (lf 1004384089891045384) (lf 16443187365) (lf 16443187365)) (node (lf 1827033) (lf 7010591485112017682440) (lf 1827033) (lf 1827033)) (node (lf 2072701) (lf 9002839863767970807850) (lf 2072701) (lf 2072701))) (node (node (lf 105014166282391) (lf 112160387203096) (lf 105014166282391) (lf 105014166282391)) (node (lf 105015911276699) (lf 122605076611086) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321745) (lf 792710504258076684) (lf 6510321745) (lf 6510321745)) (node (lf 3309863) (lf 1071964470836232252) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205138888510980100) (lf 3162479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831894059) (lf 927853678659469358) (lf 58827831894059) (lf 58827831894059)) (node (lf 8412670170696942895236) (lf 1071972721200316458) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712016101) (lf 855765297222090772) (lf 16712016101) (lf 16712016101))) (node (node (lf 7600770206283894702214) (lf 1008913531800387648) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 61026049810447) (lf 112163071557696) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465358) (lf 1071984269629177960) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224480056519836713138) (lf 9002839860469435924516) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282175639) (lf 9298077826646756917264) (lf 12282175639) (lf 12282175639)) (node (lf 105015642841239) (lf 1044951121154342920) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385289) (lf 1044909887320621064) (lf 5973385289) (lf 5973385289)) (node (lf 8120967233) (lf 9003056036550084984874) (lf 8120967233) (lf 8120967233))) (node (node (lf 15100813457) (lf 1134993975837835294) (lf 15100813457) (lf 15100813457)) (node (lf 1423172670715281452) (lf 116009483894820) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1990885) (lf 76971183144972) (lf 1990885) (lf 1990885)) (node (lf 3211577) (lf 1062977062656868432) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 1204359) (lf 1204359)) (node (lf 1351813) (lf 9298086841542593069086) (lf 1351813) (lf 1351813)) (node (lf 105565935583414) (lf 950356289404665892) (lf 105565935583414) (lf 105565935583414)) (node (lf 7315693605) (lf 6493992582353198022670) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885804043) (lf 918841536031588368) (lf 2885804043) (lf 2885804043)) (node (lf 33538124898317) (lf 105565330604086) (lf 33538124898317) (lf 33538124898317)) (node (lf 99135754527527676485877768) (lf 1098994319367241776) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941613) (lf 1098971778305130538) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457605734408) (lf 13691805772) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1450157) (lf 123158724870216) (lf 1450157) (lf 1450157)) (node (lf 12396644407632502292552) (lf 765699906710355976) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2023543) (lf 7010555472807673069606) (lf 2023543) (lf 2023543))) (node (node (lf 7969822190145161560200) (lf 8264916047727113371672) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416639129) (lf 116007872462860) (lf 12416639129) (lf 12416639129)) (node (lf 761931) (lf 87970325954572) (lf 761931) (lf 761931)) (node (lf 3293455) (lf 855780691592855600) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (node (lf 12416508069) (lf 11543101484) (lf 12416508069) (lf 12416508069)) (node (lf 106115691389105) (lf 1004403883113906214) (lf 106115691389105) (lf 106115691389105)) (node (lf 7986815079) (lf 6567833601843698991118) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887797121270329483268) (lf 954870333990141982) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 95119232770189) (lf 7527136375461634375738) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772278987) (lf 1062965522885083192) (lf 15772278987) (lf 15772278987)) (node (lf 16980484269) (lf 127554087092284) (lf 16980484269) (lf 16980484269))) (node (node (lf 10134659219) (lf 83572547584016) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 9150593983432754987092) (lf 12550824083) (lf 12550824083)) (node (lf 134704470204565) (lf 7010528434717234380808) (lf 134704470204565) (lf 134704470204565)) (node (lf 1121531563521802424) (lf 7231916403891613597738) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10738679956) (lf 7527136356769936703512) (lf 10738679956) (lf 10738679956)) (node (lf 136902151184537) (lf 1004392886386851854) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510321741) (lf 6567806579146423091212) (lf 6510321741) (lf 6510321741)) (node (lf 3490079) (lf 1062950674377441336) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617368583) (lf 3342691) (lf 2617368583) (lf 2617368583)) (node (lf 15637881009) (lf 864791188308672558) (lf 15637881009) (lf 15637881009)) (node (lf 55531042086981) (lf 116009885728810) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196222757368004680) (lf 1071934784022216718) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 43433863553039) (lf 900827140072210486) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026184060971) (lf 9298167921729048674362) (lf 61026184060971) (lf 61026184060971)) (node (lf 130305886871693) (lf 1098982770468347966) (lf 130305886871693) (lf 130305886871693)) (node (lf 15973843176) (lf 8781415881189735350308) (lf 15973843176) (lf 15973843176))) (node (node (lf 14295441557) (lf 9297978747454954586128) (lf 14295441557) (lf 14295441557)) (node (lf 134152768077988) (lf 1004393985495842824) (lf 134152768077988) (lf 134152768077988)) (node (lf 1728711) (lf 882780298319200264) (lf 1728711) (lf 1728711)) (node (lf 8389500989) (lf 1044928579018129450) (lf 8389500989) (lf 8389500989))) (node (node (lf 8191210140627843104918) (lf 9298113859841822457880) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 102816351084699) (lf 1071979316391034894) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709958062240) (lf 8560081960708442816524) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244331) (lf 1062977062656868412) (lf 3244331) (lf 3244331)))) (node (node (node (lf 84122371432583) (lf 3482023) (lf 84122371432583) (lf 84122371432583)) (node (lf 90068884478223274941366282) (lf 1117005965339246638) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302181895) (lf 950357389721616432) (lf 5302181895) (lf 5302181895)) (node (lf 1908937) (lf 90170691387428) (lf 1908937) (lf 1908937))) (node (node (lf 927828394254614662) (lf 12885426211) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 61027123585039) (lf 9298113881832055013440) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405532684431) (lf 1099008065611399276) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724936101522781798484) (lf 1044925280483246116) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282224791) (lf 113259361976336) (lf 12282224791) (lf 12282224791)) (node (lf 7010591510958326464662) (lf 1071979315988381704) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967257) (lf 8707908112678497615880) (lf 8120967257) (lf 8120967257)) (node (lf 3219847) (lf 801737494722134064) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 8264961087021922041886) (lf 303139) (lf 303139)) (node (lf 1423205656265465900) (lf 122606956314666) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1990887) (lf 1098955282677465100) (lf 1990887) (lf 1990887)) (lf 3326265))))) (node (node (node (node (node (lf 90119) (lf 3277117) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 7379562407478526738462) (lf 1368227) (lf 1368227)) (node (lf 35738356211759) (lf 14966587452) (lf 35738356211759) (lf 35738356211759)) (node (lf 1925283) (lf 8707908114877520871436) (lf 1925283) (lf 1925283))) (node (node (lf 9731907717) (lf 3342709) (lf 9731907717) (lf 9731907717)) (node (lf 1053936882281627786) (lf 1135030259721961518) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15503843527) (lf 122607358148656) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 1071947981517602854) (lf 7315742763) (lf 7315742763))) (node (node (lf 26939175854089) (lf 927851487487967304) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941189365777) (lf 136352327729216) (lf 26941189365777) (lf 26941189365777)) (node (lf 8781650092016033906830) (lf 6493884492663606050824) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549875) (lf 882795692287361060) (lf 16980549875) (lf 16980549875))) (node (node (lf 10330428896601853558792) (lf 9298275985030361579536) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653868811560468630) (lf 122606285062156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 6493893502061884063756) (lf 15101272277) (lf 15101272277)) (node (lf 3350935) (lf 8560118009296671146032) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3391821) (lf 1597579) (lf 1597579)) (node (lf 10846928735012479320070) (lf 9150593953745941037086) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1581121) (lf 1004407181514620964) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 6494001589552452780046) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403045515) (lf 13087408144) (lf 10403045515) (lf 10403045515)) (node (lf 59926672416805) (lf 109963377180726) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874296258756) (lf 1004410480989077554) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 110016824868412175078228012) (lf 1062946279820984368) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 97316511015049) (lf 14228676692) (lf 97316511015049) (lf 97316511015049)) (node (lf 1581233) (lf 9150512914241415659596) (lf 1581233) (lf 1581233)) (node (lf 1745107) (lf 6493992579054663139336) (lf 1745107) (lf 1745107)) (node (lf 16577880247) (lf 882796790993616934) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269907) (lf 10200924184) (lf 1269907) (lf 1269907)) (node (lf 12416639129) (lf 1004410478438940684) (lf 12416639129) (lf 12416639129)) (node (lf 1827019) (lf 738667308729532428) (lf 1827019) (lf 1827019)) (node (lf 3195157) (lf 9003056039848619868208) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 11074084997) (lf 11074084997)) (node (lf 15637815463) (lf 105564659515436) (lf 15637815463) (lf 15637815463)) (node (lf 106115624272048) (lf 1004410480183771174) (lf 106115624272048) (lf 106115624272048)) (node (lf 16577798375) (lf 792711605111881742) (lf 16577798375) (lf 16577798375))) (node (node (lf 95117487743109) (lf 1135014319085289502) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577741) (lf 105565599039546) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 122608700391484) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298226494919463764140) (lf 1062953976402378814) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46730922074117) (lf 774698303832293392) (lf 46730922074117) (lf 46730922074117)) (node (lf 12416606373) (lf 9298276029010826690656) (lf 12416606373) (lf 12416606373)) (node (lf 729171) (lf 8781415865796572561416) (lf 729171) (lf 729171)) (node (lf 8389615675) (lf 9002803834970951778346) (lf 8389615675) (lf 8389615675))) (node (node (lf 34636696870935) (lf 9298023787849274884120) (lf 34636696870935) (lf 34636696870935)) (node (lf 33539064487979) (lf 1004399483456716814) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 765688907835981836) (lf 794719) (lf 794719)) (node (lf 3260709) (lf 1044939574134423612) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134610055) (lf 3309929) (lf 10134610055) (lf 10134610055)) (node (lf 1044931881714614408) (lf 900825483422728238) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 125907840344261) (lf 1004410480452206634) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908967) (lf 8781713106670514438158) (lf 1908967) (lf 1908967))) (node (node (lf 113809185431691) (lf 918841538850160698) (lf 113809185431691) (lf 113809185431691)) (node (lf 61027123601455) (lf 8265042170506912530496) (lf 61027123601455) (lf 61027123601455)) (node (lf 1062962225558880396) (lf 1062965523690389572) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15839592624) (lf 792723699739787300) (lf 15839592624) (lf 15839592624))) (node (node (lf 2080579607) (lf 8265006115321614434320) (lf 2080579607) (lf 2080579607)) (node (lf 1499191) (lf 950360685572194312) (lf 1499191) (lf 1499191)) (node (lf 1826967) (lf 1098953083654209544) (lf 1826967) (lf 1826967)) (node (lf 16980590836) (lf 8560145027595900534826) (lf 16980590836) (lf 16980590836))) (node (node (lf 12953329823) (lf 136349643374616) (lf 12953329823) (lf 12953329823)) (node (lf 1126004372998013082) (lf 116008409333780) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 876647) (lf 801717704855011340) (lf 876647) (lf 876647)) (node (lf 3162419) (lf 882809985938522174) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315075282931302404) (lf 105563719991326) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 34638576148511) (lf 129756533358700) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876069) (lf 6493920524759159963662) (lf 1876069) (lf 1876069))) (node (node (lf 110511187435657) (lf 3187075) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131685) (lf 16912449582) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646665) (lf 122607358312496) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 93469226270762) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361882121) (lf 13423370312) (lf 44531361882121) (lf 44531361882121)) (node (lf 1369129474381430828) (lf 9298077857433082495048) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 53331750412361) (lf 6051171642093026263048) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980582645) (lf 9003056033251550101540) (lf 16980582645) (lf 16980582645))) (node (node (lf 10330573028832560971784) (lf 6862900447727854010392) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 66524279136281) (lf 1004393985764278284) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101272265) (lf 8781289767206029213708) (lf 15101272265) (lf 15101272265)) (node (lf 3326217) (lf 882802288551755824) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3440975) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 136350046027806) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356228145) (lf 1062972118612672548) (lf 35738356228145) (lf 35738356228145)) (node (lf 15906676933) (lf 6789167509130851991566) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 107212987285534) (lf 13624500363) (lf 13624500363)) (node (lf 33538124849165) (lf 9150593966940080570422) (lf 33538124849165) (lf 33538124849165)) (node (lf 1044953874296258696) (lf 1098994319501459506) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906726061) (lf 855781796473192498) (lf 15906726061) (lf 15906726061))) (node (node (lf 97317584773261) (lf 15033983072) (lf 97317584773261) (lf 97317584773261)) (node (lf 11289668611578869858322) (lf 9298276018015710412876) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1744981) (lf 6272640657369000624136) (lf 1744981) (lf 1744981)) (node (lf 8121131113) (lf 1071947978161750054) (lf 8121131113) (lf 8121131113))) (node (node (lf 12550660251) (lf 100065759117336) (lf 12550660251) (lf 12550660251)) (node (lf 12953526425) (lf 1044957718492545036) (lf 12953526425) (lf 12953526425)) (node (lf 2056403) (lf 8707601870102859120652) (lf 2056403) (lf 2056403)) (node (lf 3408153) (lf 97861904072754) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (node (lf 12416589989) (lf 8265096202707324796972) (lf 12416589989) (lf 12416589989)) (node (lf 565315) (lf 1062965521677123622) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 828740400788733966) (lf 16040911047) (lf 16040911047))) (node (node (lf 11610988677) (lf 11544059948) (lf 11610988677) (lf 11610988677)) (node (lf 8707655931444491223180) (lf 7600977394952135344186) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344237589254090412032012) (lf 129757338239036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943823) (lf 6567806592340562624548) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268876947) (lf 900799095143514128) (lf 10268876947) (lf 10268876947)) (node (lf 16443138213) (lf 116009886015530) (lf 16443138213) (lf 16443138213)) (node (lf 581655) (lf 8781442887394336833544) (lf 581655) (lf 581655)) (node (lf 16846315707) (lf 7010591503803715354666) (lf 16846315707) (lf 16846315707))) (node (node (lf 10551960982613777367054) (lf 109961363914776) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 94905178124558541550600218) (lf 122605076447246) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 9002776796880513089548) (lf 1827023) (lf 1827023)) (node (lf 3211559) (lf 107757508788284) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3260781) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 1135012667535654958) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167502018) (lf 1044957720505810986) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16712016101) (lf 6494019607249497178132) (lf 16712016101) (lf 16712016101))) (node (node (lf 113810124955787) (lf 13087752250) (lf 113810124955787) (lf 113810124955787)) (node (lf 61026049810471) (lf 7600977398250670227520) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806735) (lf 129756532932688) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443662515) (lf 828752495416639524) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893331) (lf 9298059812248247402512) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730989123407757334) (lf 1004407179635572744) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002143725928598) (lf 8781505937789120135176) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8389599329) (lf 1044928579018293290) (lf 8389599329) (lf 8389599329))) (node (node (lf 12953329817) (lf 918821190502826014) (lf 12953329817) (lf 12953329817)) (node (lf 68723839311931) (lf 1044957719029415956) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 9002839847275296391180) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326259) (lf 8707908142365311565886) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 9298077834343338311710) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691405471) (lf 950352990869733412) (lf 106115691405471) (lf 106115691405471)) (node (lf 7047258149) (lf 87970460336142) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3211649) (lf 1138699) (lf 1138699)) (node (lf 33538124898341) (lf 8265006136212335362102) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729796874249) (lf 1062972119417978928) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 1044928582776586282) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389073414974177288) (lf 1117004870861127756) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1369129474381414416) (lf 116561655005256) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 44535388905489) (lf 639585917903945736) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980549861) (lf 765703200144965670) (lf 16980549861) (lf 16980549861))) (node (node (lf 7969822190145161576596) (lf 9297870665461944008728) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1405189058732695576) (lf 1004399483322499084) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 14564270233) (lf 738678309214519308) (lf 14564270233) (lf 14564270233)) (node (lf 3293453) (lf 1071953475719888944) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3244369) (lf 1409392645) (lf 1409392645)) (node (lf 127005875298439) (lf 864785690750468140) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362575921) (lf 1004396186532397094) (lf 4362575921) (lf 4362575921)) (node (lf 15369543845) (lf 8560054940210190172174) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797105876965343236) (lf 878307491057238046) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318390292645) (lf 136351656640566) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214411) (lf 950367285863284792) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 104464342564924) (lf 15906676941) (lf 15906676941))) (node (node (lf 792721505079361672) (lf 16912769148) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12550856883) (lf 123159127523406) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400632852) (lf 747672310303211528) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643491687329514818043960) (lf 6789194546121779052586) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10805797005) (lf 9150422813661565763608) (lf 10805797005) (lf 10805797005)) (node (lf 16711622809) (lf 1098994316951322636) (lf 16711622809) (lf 16711622809)) (node (lf 2056347) (lf 747674507984289804) (lf 2056347) (lf 2056347)) (node (lf 3408159) (lf 855785088431390776) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3539297) (lf 1105927) (lf 1105927)) (node (lf 15637880997) (lf 136350985551916) (lf 15637880997) (lf 15637880997)) (node (lf 1663171) (lf 1004399485335765034) (lf 1663171) (lf 1663171)) (node (lf 66527500738633) (lf 78070694772750) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1171471) (lf 1335342) (lf 1171471) (lf 1171471)) (node (lf 26941189349415) (lf 9298113878533520130106) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114897932) (lf 1044957721847988286) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960177) (lf 765702101975515172) (lf 16040960177) (lf 16040960177))) (node (node (lf 1253525) (lf 1116971880478523408) (lf 1253525) (lf 1253525)) (node (lf 16443187349) (lf 122606285029384) (lf 16443187349) (lf 16443187349)) (node (lf 1777863) (lf 7231952413996934955016) (lf 1777863) (lf 1777863)) (node (lf 8389615677) (lf 855777391849996330) (lf 8389615677) (lf 8389615677))) (node (node (lf 105014166282383) (lf 113259898847256) (lf 105014166282383) (lf 105014166282383)) (node (lf 138001528610995) (lf 1044957718626762766) (lf 138001528610995) (lf 138001528610995)) (node (lf 12986944728738600517712) (lf 7010555458514021908492) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326247) (lf 127550328799292) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205143286557491204) (lf 3244399) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 58827026554891) (lf 1008918473160097838) (lf 58827026554891) (lf 58827026554891)) (node (lf 8412670172895966150788) (lf 1071979318270083114) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241481) (lf 1062930883168141332) (lf 15638241481) (lf 15638241481))) (node (node (lf 927820697673220230) (lf 1116998271643877440) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 34637770711055) (lf 7822347334334842257472) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929432590) (lf 1099005866588143720) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007157) (lf 855774093315112996) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 112159850332176) (lf 10671546515) (lf 10671546515)) (node (lf 135802505322675) (lf 1044957718224109576) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901717) (lf 1062924286098538504) (lf 8120901717) (lf 8120901717)) (node (lf 1729450434685042752) (lf 8781713122063677227050) (lf 1729450434685042752) (lf 1729450434685042752))) (node (node (lf 15101075617) (lf 10603577374) (lf 15101075617) (lf 15101075617)) (node (lf 11658900736126696767532) (lf 122606553661476) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1876163) (lf 1044912086343712780) (lf 1876163) (lf 1876163)) (lf 3227961)))) (node (node (node (node (lf 1335431) (lf 3408201) (lf 1335431) (lf 1335431)) (node (lf 1876133) (lf 113260301500446) (lf 1876133) (lf 1876133)) (node (lf 864796144299327646) (lf 1004399484933111844) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7852564549) (lf 6789140487533087719438) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 1008913528579162128) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723179) (lf 7527172402059630149686) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135754527527676485861384) (lf 1099000916437008432) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 68726792233005) (lf 801737501433020464) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 79724190736521) (lf 13825761358) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751766673) (lf 9298276015816687157320) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396644407632502259728) (lf 828750301493657608) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147447) (lf 792724799251415078) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 94568200896536) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 122604942229516) (lf 16711622839) (lf 16711622839)) (node (lf 761883) (lf 1062937482385784844) (lf 761883) (lf 761883)) (node (lf 3375377) (lf 8560145030894435418160) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 4630683653) (lf 4630683653)) (node (lf 11208532105) (lf 100067101294636) (lf 11208532105) (lf 11208532105)) (node (lf 106115691389089) (lf 116009617293350) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047274567) (lf 6789194530728616263694) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731940491) (lf 1008895937332641822) (lf 9731940491) (lf 9731940491)) (node (lf 130303739125925) (lf 7600923351756606799930) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893197963) (lf 1071972722139840568) (lf 13893197963) (lf 13893197963)) (node (lf 15906480301) (lf 129753110380604) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013707411) (lf 7084261372214724771856) (lf 12013707411) (lf 12013707411)) (node (lf 16308986035) (lf 123159530176596) (lf 16308986035) (lf 16308986035)) (node (lf 1098997070630109380) (lf 7231889363602151653384) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9187586568371679461560) (lf 792726998274670634) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10738679948) (lf 7600923333064909127704) (lf 10738679948) (lf 10738679948)) (node (lf 16711622809) (lf 1004393985898496014) (lf 16711622809) (lf 16711622809)) (node (lf 8389402717) (lf 6789167508031340363788) (lf 8389402717) (lf 8389402717)) (node (lf 3522847) (lf 1071957873766400056) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 9597689991) (lf 9597689991)) (node (lf 15637815433) (lf 12214255662) (lf 15637815433) (lf 15637815433)) (node (lf 97926681079912863791333380) (lf 122606955495466) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1621361843598311496) (lf 7231979438893234110478) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 43433863667727) (lf 1008913531129298998) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637904994343) (lf 123157785346106) (lf 34637904994343) (lf 34637904994343)) (node (lf 130305886822541) (lf 1099000917376532542) (lf 130305886822541) (lf 130305886822541)) (node (lf 130857723297968) (lf 9002776810074652622884) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1220741) (lf 100065222246416) (lf 1220741) (lf 1220741)) (node (lf 134152768077972) (lf 950352988990685192) (lf 134152768077972) (lf 134152768077972)) (node (lf 2023635) (lf 74772159889416) (lf 2023635) (lf 2023635)) (node (lf 8389369917) (lf 1062942977796046890) (lf 8389369917) (lf 8389369917))) (node (node (lf 8191210140627843104910) (lf 116558433779736) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 138001260109995) (lf 1098994317085540366) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101313184) (lf 8707655913298387664908) (lf 15101313184) (lf 15101313184)) (node (lf 3457327) (lf 1071984262045827132) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9731907719) (lf 3178869) (lf 9731907719) (lf 9731907719)) (node (lf 90068884532266470469812234) (lf 1135020364117164078) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 98531217785703672605851654) (lf 1004400585250062384) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016073) (lf 1062939682751217700) (lf 16712016073) (lf 16712016073))) (node (node (lf 1187857) (lf 12886237248) (lf 1187857) (lf 1187857)) (node (lf 91276186993368266130636814) (lf 116561118134336) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071978770998051014) (lf 1099008066416705644) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724936103172250566740) (lf 1062939679261163556) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12282159239) (lf 116557896908816) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 1098994316682887176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288921) (lf 9003074032256896827400) (lf 6510288921) (lf 6510288921)) (node (lf 3227907) (lf 8707664940288851722288) (lf 3227907) (lf 3227907))) (node (node (lf 319523) (lf 100066161770526) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 116010289201200) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 8707718963693170966540) (lf 1892547) (lf 1892547)) (lf 3391803))))))
set_option maxRecDepth 524288 in
private def p31548 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x216c3f387791002421410286130dd617bc3408287057e357c6bb876107f5421614681d91a9a08146af82a905220aac6858d411aee028c2585083840a0a1a840c8811122218218ad063062941fe29785311ae211de22984df08ed136626c85b8a0fb223c3f3507b868e354283cc5b309c9221637e814d0f0a221283bc45308ed41d639886fa902b2054441c879110541ce3c0880507f941c6351830f10d641be44887e290e71e1c439506d911e1f323e8c7810fa121762f7878710b9123622a806b09fa193c246506b8d1a41a634785b8a0cf35046a6902f05b20dcc6b55065861e418e3e6888f0fc14186306802b046e1834015872920bf05fc1c2504f8fc20c4269ec48f0cbd1dee44887da83b308ec0ec46e9878e357a2f6c3c51abd12c6348828683b307646af422182760cba0ecc1d91ad61ba46bd822107860d3c6a84221844207643bd8d410dd235ec69e8d37049e35640ec8d6b06d61ba46bd81ff209e346c0548d1904a60d3c02e8d751aa212c409d85eca0bb1e0c3f64d3d840a0a0c814834f16e306ac1f247ab850e1a5c6bc477b849e35640ec8d6b1a6e0dac3748d7b03fe413c68d82eb078a094c1a78d751aa2190409d82290bdb4154197427781360a741fa827920b220020ecc6e91af61eac6af8d7703b2350414f86871a6e07fc8278d1b049e3564129834f1aea3544320861102760da41e3832f0fd21fac3be87810f9e1f74114827704fd07663748d7b0f56357c69b81ff209e346c110824f1ab2081469e8253069e35d46a8813b06d2076404b80a901463464685805d006e12c43e7877d0ef61fa400785ed0665076668d8d51027619040ff8b7116e60a1c14186050d361a5c1e083d91af20cbc3f4877d0f9e08a425882fb00ae346401581410ad6076427f80fc9a7b35dc02680551a1635c427484cb056a292a3d5cd5f0442093c6ac820516e22dcc36d8d751a7a1cd43d58d410d220a1414383d907b640ea3d5c6e91af634dc0ff904f1a36093c6ac834f1aa204ec1b483c7065e0e543f3888f0fe51ba669b87ab0dd2094c6ba46e99abe1d6c1278d590e66184c32086e90cb1416e22980550c6e11ca82bc45300aa18dc23a46e98442093c6ac87330c26415c6a8904f1a360814430877d100621ac44086ff0df614bc29885eb0dd235c422980550c6e11dc261905b0d4235da82dcd5f06ce137c6858d3d07f20ff41e0829d068a3504011869105111eae69b904f1a36093c6ac82531aea184c39986410f5614bc2988d7108a6015431b8475091e197443287830ff234f41ca47ab84a635d41278d590e66184c6af8d3d072a1fd43be88810eb61bfa3c2c7850f55416644787d8a0af093c6ac836903fe1bac8278d1b02760ccc3f3877910be094c6ba86130e66190432c504f84a60d341ac8d751abe35446bd86130eb6413a82ac7cf20a722443f4504f8dd6080c1278d590476094c69b8d7506d21ccc37d887f0ef21f343f384b1209b0024199503f80360a1a438c4bb09c90b1680d81c0844340fc6b88637058a35dc6af82c31a160adc6a0822101361a1c146904d1a36413c6a8834f1af618646bd87611a3600dc04d8687051a2dc482986a7017621c43cbc84b0f2d414e22984c308e611dc828c5890a85413e01b8453013608041e3813b04fe1f643bc87910f4a02ec0a684c30a5e11da826c68704020d4c1a683591ab235446bd83c70c321d84375827f0fb21f743bc8781100221fc3f583f70df60e34198503f8586342c15b8d4101360b146bb86870402357c146861b099600ec8268d51078e09fc81f87d8a09b00ec227834d069e346c6bd85310176118c825c79510272224409503f8ef240fa824c09b054202ea13bc09d1a32026c68581230586025c02680d50986190417782771af21b5c6bb86a510d61df443086590e6a1cbc6ac904786aa35ea822c86d208722243e250418d3602bc144503f8f2202ea6b7c697050d176e2c385da9a9f080402e82ed0455351e3cf80fb912a1ed207cc0f9003603ea69ecd5f086a356269ac05b0c8208aa698cd311a6a352c1798d4e9a6b0b7416c8d6e9a6334e46a382e71a7934be6988d2f1a720b7c69e4d31a07e34d416c8d30a07f0bac16b8d4aa07b15542a981a9207702bc2dc50398dde189c38d50378da2183281ac5550aa6029c05585b8a06702a4348828aa063194434586d2946b0a441e38a34904721f4411502f9a6e353416b8d4081d303a4646502d8b9a16442ee500f8b9a403a646c1a503b5322e6468c8b0add2e865d08ba30add40ae1e983450c060a2a814c699050d409e2118c26a04b0fa4811c7510e9e1832810c483090a08e2258c641045912ae25885570955407e229853d0c6611da4c9c0d913251a5634a86930b7140762cb81989327263406e8992a037069c0d4802aa033213c330c8931079197e33085e10cbd133e25a84cea02f12fc2835015840a081c13450138b1e1762808c5cf0902403e25b85008bb317342ec500d896e1382805c697051540263da88950f5920d6394860c833b0a0c14381ab0d321a6c2dc4193833a156c0c943e38926117c2908811112220d21f0c3e30b6e0f82803c6870d4540160bb81ad03c11b0e35886c10c191ace35986c30c19400e0d781dca003024c2564fff876606627fec1a503b93fee05080a50b713fe610082f3078a09ea7fbc1fd0425) (ReplayFast.packedGroup 6 0x19e43735089866e0e02843c74d210b1aec3b450838e4a05f419b839f070141fe0ab81bca0f7106c0be900282ab19e4372414f82aa053c01550738b9a1772838c481095d41be2e584050342072a40fc893103d419e29b818b107b20f444987aea0cb20f444987b68e031c04385860ca0ab01bc08d45db8b9a176a826c57f0bad084e0208212a08f16242a0503f88ca1502817c3910b0a0632730c2db1cc135be0518d6e8f9b01d43e6888f0f11407e309872f0cb13fe6025802a9af71a4405182c1051135e683787c2928f0dac32189468dd3192c3744d598e6a19626a8c0ad0b7135363288697207e08e268cc3671a3134de34688629a371a441424a438d120bd404e827c8fb7017417681fd0fb608ac2f085e70422232c52147db83fa1f343e7888f11221f043ed82110bc6290a3e2d0730f89201e43c88069a3307f430b873504220e543e188910fe9290e04e82ed04f928ee0eb842294731d741fb4a378f5221e43e34a358b2a19fc39f494984160dcc1a2902b0bfa006c11c494783fa0be411448cd81520a1a465d0590f81205e4258816910f41b43e0486389ba16e23f4c483095d1f6626d85b88f57190432e47878572028c14146a78d0e1a9a3c1c2b905111e06242802a8efb113c298846084f30b6c04e82788ef31a247fc46f18416006c01182390bfa0d122f6c1fd0c4208421bdc099020602d213cc1fd051e09e213bc5890add09d601c820f83fa083a10bc1fd0c2e085a0ecc053203d002e10c85ed04ee08f46ac800b1a8207646a686f104ea0b643bc8d6b20ce357c219837a8de31bc46af47438f0e221a378c1d91a9a09dc11e8d59086609dc2f685e70bc609046ba823d1ab242140ec8d4d061e1f943c0873510c619622f6c277048235d43d5863b1af2357c3c185ed069e35ac378837307821de43be473b8e7615643a147ab9abe09dc1208d75047a356484281d91a9a10cc3c1834f1af6184c39985ed1ad60dcc3bc830f0cb21f943c9c88910c51bc613b83730ef208f46ac82411aea35ec3999085040a194451c8239003a0d14378873a8ef309dc0058d4103b2353410287788bdb002c6a081d91a9a0b642f6877c8f0707646a68277047a3564219800b1a8235441e3877d05b20dec6b5477d83b2353413b823d1ab210cc0058d410402421413d89490fb10dee10f821d04ee09040058d41210a07646a6820505ba0b6c6bc8d190ca201a411c837b0efa1b9c84288cb04ee194410f82411aea08f46ac82050d16183439a8a430e0a1cea3bec415119a40940d8c1b3036200aa3bcc2dd05b635e468c86510dd301a411c427784ee0d1c6a882190dd21f743c087eb04ee002c0ec902f0f061eaa374cd3704ee095c6ba8641001607648178d41210a1ba4100827b04f217ac003800d0456415419a4277801607648178d371a8208048428d5904ee1de46a8836904521f3c3be87db0fd2357c1e387e70bd609ea3bcc1d91ab235344a38277001607648178d371a8242146af834f1af61e4c6bb86870ec228d43bc880107f91e4e0ec826b0daa35e40ec8d4d001640bc6ac8793210a350469b82770d12252451ac2010f9a1f64115800704f91e4e0ec84391a991bf6448879284ef086410e8d5f04ee076469b85e71ab2002c8178d41040242146a684330dfa09f40039065044d25263bc87e1061d1bf60ec8d4d1ab210cc13b8d37001640bc6a082010fb21f6c3bc877d0fe61f3c1ca8227000e28dc6a8834f0e6235ea13bc20503b209ac3158d370c8635e431c85e70bc23564005902f210a35341b48d51069e357c6bd843304ee00a41a0860d0d1635dc3b0907084ef002c0ec902f1ab209ac31585e10bce17a469b82051292346c1b48d511abe0d3c6bd827707820d9c84283450de61d6c3b38a3a84ef07646a6843300163504100908504ee09ec68587d90ef2200443f83f7146a41fc3ad86fc8f070f043c14a37801607648178d371a82080484285e70bd2190413e8d750fb61f7412b877d0f0235643e787eb06d241341134a358ec235da4a4c34d06a635441b48d588f57002c6a081d91a9a0d1c6af8a351aa1002e0ec8d4d001635643d589478866357a3d5c219210a07646a682050f5635ac51b8d37208e006c05180a91a1604c468c8103128e25241748d790d2e194414284150471411e51b8d37048208640ec8205050e1a4434b86e0946f1eac6b58219001635641028a3706d235441e982830f5635ac0058d59146e0da46a883d306ce08641028023068a180c1424a37843242140ec8d4d146e028c0548d0b0262346408182e1128d28de3d58d6b043242140ec8d4d040a0a0c14386971af20b8c51b84151465216e03482870bf608e23d5c219210a07646a687ab014602a468581311a32040c17289468f571eac3bc87cd10b60864841485b801635640ec8d4d0d221a5c6bc86e105ce090469b81ff06d6190c11447ab843242140ec8d4d040a1f8442d830f05ce1eaa42dd08503b2353405180a91a16346417287ed82060c323f3c1ff06d20cc2005c7e70d2e002a3f3c25703b2002c34886e08017002c10c83c1040a0a12005d07b00161e0e11e8d3703fe0d541a98d7b1a361bac09d8334801708f469b81d91a9a081400582e105c634646bc80a90d2e0864143400ba08e08f469b87e90efa1f3c0ff82571aea1904115805d1a3202a400587ed0f06)) (q (ReplayFast.packedGroup 6 0x129a890c04309c505e60bc9120a273030c89c51478f7220bc44651458e1a1db28a1c04301aa006c04a51418b12436289fc69509f6130289ec4810a0144ee4108766a27312ec271513782d60e3c0c6513588f613ca899c00b04d944c625c85b8911f05fc447512f8b221762896c5570bb144ae83b862f0c661daa894c6bb0dcd449e07d81cea24b20a441f481f82c61c6a24cc499103e13320bbc1770055448e2ad8c8ca2430ce40a0511f908a196288ec63308e5442e25b84fea1933fdc6bc8316a16312d427950ad8b4613ca84fc1770281419e3288238912b22542a243cb8796169282fc83d031140de118905ea057161c2ec44f1896a13c2813c5690e81353602984729a3718a42374949843e087483b4895a0b60d92449c481094d2246316862f0e7215a4253488f82f200aa3b2c6630ec922362e490ac91171a2c81b43e3889e0f8a444c1e522150676104819c83f307e486448818afe419a43ec20b205521ee2e890268b8f171c85842138c46084a43cc5cd213d21d61e9894890d7081c68d485b8412216a434c2091a351e0e104878290b308246a64221840608820e6c5cb0399089e0ff82268667080c199433184060cc219ac20306690cbe101832e845707fc115422f83fe08ba114c1ff045109f6100827c84ff080413f427b840209ea22fc44f08bd1186227846088c7113c231421183fa0842279c5c909e514de29285368a67149429941c98b9607220e7c5cb039d13e62e484f889ef172427b44f18b9213c227ac5c909e908560fe8214801f2224007478b91121e2a3fbc8890fed212e44888809023224440848039122200a3d3c8910f4d1f0e44887c290932244435482990fa20a23d0c87d0f4115464468550908f2234445481b9126206a413c893104d169644a85a49017202c43d4845901621a240cc80b103111fe425847e9073212c41c479d90961e723c6c84b0f191fe643c87f88f5321e43d445ef911e17ba421c88f10e91e6e447879a8bdf21642f745a5908e169240dc8490b49154642285508eff210c2a8447f903611fa007c77f001d446e320822d83fe08b288cc16d0397172c0e551178afe175e2e385d6a1d7166487550478a4e411a374c2070dd1290e1008a42919b08244664d6f841235ba074c5d101d132362e88c8ca06708248195021840e4082814c2092051405e2e79016a0170824805446f88a611ba23ac45308e91bd629586f4828314b40a04239840e08e2141c2090505151629385448a83149c2a044c188ae1302238c45308e111ce22984728a03173c280428b84120a2a142c20905090a261048288850f082414345038b9e140a27fc5cf09fd14162e785048a0f173c2834d2b801634aa1a2c20b06893ff62e88ffc83b717440ed41df8ba2077a0f0c41b03c107760f381dc9af708246bd504184124102802c5d120090656015814f02de06522efc5cd03ea177a88ac04909c5444e39e873b19321c843b25111819606fa887c0b1023942de38790b70e75150e2c585428ce71654387873d0e761d9c3918673104144360d083ff21e9150e29381630a85442e2e880e9017e047c0158177191942b60e485a309e5150e3898542a09b15fc2e3818d215a4132884c4b709c9441e2ca86790e7144163878c990ece440e88088208e2b05ac1b744698a4e1c5423450d98a4e058c86c51018d6a1c5c3b650ff837a06fc0a8815f017e00aa87ec5cf090215ba87dc7ff0f6d43e637b873aa1ef11ec267849b103f207c41350f58b96059c0e550f38f620632410c74b0e921832406c88d10411ef635a90f288771ef4406843aa1e71aac30650f194ae1dd452a47eb91121faa877c6bb0ed943b6392870f073e1cf2875c72507561d02874c3b70e75439e34e8768901f163440750e59056207229ac5250a69438e23d849ca1c320ac3cf50bb8b1642ea86fc20506b9203e38c837e8f47203c3d1482b912a20aa258c74d0e1e1d9a0c7c2090961061e0c7854b030d42ee29390baa07f149c81f4c998e46198c39c453f978a326417a8c5488d311a429f50bb8e1a150a3efc87d0fbd42a6384860c86ff149c85d416582ca42a20f0c5d102fa06bc0f0437d86fa15b41bf50dd82ce215286dc5250df214da86cc7190a8541ee2e8907aa1af05d41ce8157032d17762e685dca1ab17342ef4085810a01f401550d386561132828c52720a11ffe44987fea1a3149422d8532a19f010c06a45dd8b261772866c1ab212a432e1ab81bca193055c1d790bda17a064c09681c2a18f06ac0de4841912a21042a8483190fa20c2862c0cb0d761392861c0710319430638c8766a17f0ebc0c950bd875e113285dc15d0a8507760d281dca17314ac2dc50b78cc61d9485ac7490ecd42ce392873c8ecb19bc30686ab0e961d92801c5d1200542c62bd851b0bad400e20b90028f7f203c3df50af8b6e1d9a3f8c88d0fe142b642887b1911a1ec2855c7230e421832854c153005542563a68766a0cf171c0d085d7109a22540b3841120cd1ed684a87b4a14f0bd47cb50a58a4e150a851c0cb096e138a850c5270a7d427e0fa85dca13b40240c5506f82ce41ba84dc7050e22183284cc33707c9425e2cc8196a12b225442650678f6a072a0eec5d1083205f40ee40e982f603a242ac5790a4a419a406c8551019424e39290918b2a423e33c8740a11b05bc0b9802aa117) (ReplayFast.packedGroup 6 0x37e477f82991ebd3ebe7d7829d055e3b6a7d7cdcb052e36ba6f3cfaf1bce0ad47da41d185423f62053c1d1014e03ca945c71706b93b9679d8ee5052e3e32944c3ad250f0c6422346a18c221a828c6c57323194a161939283875a111a940c7351bd149fe3d18856a40f15cc903527d9df637d41528f90a4f70acc76952798d2e0a1293bc08924eb020401551a18ca24682939c1e724b513d627a92718b3a175a937c1e7089549b66fe872f1bed11fe33e907088a3114431f847f10ce196a935c1ab0381487690e884e8b431eec41887b90b96036c23d85510b4213ca934c1ab037d1ace3598768a4cf19f4257503f8b1240fa932c589095d498e0a0802aa4c30a1c34b86910dc5497e1708e86a4bb012c0278540a4b706940df5259810e01fc0154889813e03da099c133026a031444452578cb6495642287caa4a719f437252518b661382927c1af03bd49261929248a46f024491b524b83ce492a926c0cf0055427e40c845e835b06b484f524b834a06f2924c1f30895491e3628768a193185c86452458cb601d4921c78d10cd49061838dd4a47f1af43b4417782f605da91ec5770b02272a91dc58500de44da91cc06f095147162e0845b238945fe23d917e8f2b410c3ca52378cfa12aa91ac71f157148ce572876f15bd48c635e82d4a45748ac91992311e720abc6dd5233851e0a941518dc0a4630a5c14c8dd4a45748ac7718da3053a3b32915d22b1b420aa4769522f851e0a9c1518f5ea45b0a5c14d8f94a4570a4c1488da6a4533e646f1829d1e8d489e55b922514c6103c4f952258826103450250dd8b764372910c57d244142760b3909d21e9488e0299076a2ff01c48bf52218aee16144ec46498b8214da323c6490c8e15ba90fc9db0afe2cf290ec82709a547de31391f68f8b1f14108521b8d761af406a52198ba2109290bc16b0315485622d8534a4271c7c559521187ca40a41f0520f8582063a906c16b213a4772823c31905a91dee0fb90d488d71dec3f1416188d60584823520b8cf20ec4848873b0ad21c4425791f5a3ea129a904c6bb2019481e3da91e6a40b1aec2705203882a4762900c5950cf2129a8ffc64b047145e63db875b22f142ce0098094874b0e9485951fd815200aa42dc0a910b547ee20a8446a3ef18943b64a338d2e0a1a4cdca4703ee291c4cd8a32a39b47dc3b64a4f8d761b8a4cdc99b14aa267c5288a4f239a47ec90085bb23fe421435d85b30eda138437b84590a6647f441d5201909a47f607d83ad064e111c1ff90f5034229128fdd1cd0e9a421484a87690d5647fc42680fb23f60ffc8fe51ffa3ce146452551fd82ce073c06c8a3ca3f706ac1f283e706a207048fcc0a3050d47de36d873aa3eb012483b51f388ae16e28f7d1ef14a947c631a871a9467295451991efa3d229628f6c3ad04d547a63b78a56a3b30e848ec505f87fe111a519c99f148e47345288a4720be28cc8f48a54a3d7116427151e9a3d2293c2dd8a49148a146c4408a3ca3d30e9420a91d9864e111a519ca47239a29445238a4f14aa291c2dd8a490a3601c42e383bb109a215c07d87a302ce291c8f48a33088e0ffc8ec4a33860628cc08d51e982ce477451e505f948e417c849c3a52125417e52391cd14a2266c52a81670b2a291c2dd867920be0ec4848873b0ad21bdc25384590a6620ec07d8a45223228fa82fc6790b2a06ac1d890910e7615a437b84a7095e18cc024806f20ee417c0a181c109be0c9c37351e78b76175a8f2c0fb109a171a8f1c55709fd19d633a873aa3c3116c7e751df8c8a189c30651dd882603640e750898ab6156420a9088a3b710440e646778cda19dc30651d9839e28ce06c8a32a3af18b48eac68b0c19474e33b8467094d474600980c30589462606d918909e9473e08b81c90162067c0e051cd83ce27aa8e5c0db022d34de06d81c8949f07cc4a5499d8972138c27081b71a6d266e4ce899b0afe293a4cec5790ae6267240cc8190f9547263178472a38f036c89a51c58a66449426b51c38b82133c8928532a317462c0e451c18c6611ba8dfc84d0bad46f68c081c0a37715a425751b9890213fa8dbc4b50b4946d60278470a36716641df91ab0ada065a8d8c5b509c9444e2cc83bf222546be02791ad8c6611d2278c47b09e146ae2cc867b23530efc3a051a781d600aa8d2c67b21d1428e06590a3096e468e23a862f09c946860348238a33f406c0de519d88f645a2899c4910caa1254899519b8f6a175a8ccc599077e06628cbc5190bad21c635d80c310e1465606180f2a3270d6c81c8364a32320c4429518da31a14da8c7c535231b198442785d6a317153c27950e7a1ce134a88cc40f034244620cac173032946262d181c8a30f018c13251858e9a1da28c1c67b0e7546060278472a2ff059c06d8189228f1ec48a3517d81e232328bdc09f01a945e63308536a2c319ec8b0517788f6036c8bb9146a0bf417c29b5177901a12728bac54f031945ce2d984e6a2e308cc3948652a2df012404a511fa23e1ff28b6c70f0e7545ae02f8094a2d3036c44651678e260ed439e516590621eea8b1c8210b7145861da873aa2bf0ed43a0515da056456e80991598d76421488085b309ca455e270804f08e94556319876c907b20f40c351538e4e0cec37a51519ff603528a7c60d229b12f436784fea297011404a514988b2))) (q (q (ReplayFast.packedGroup 6 0x2e9c2e785d1062203fc3f588cb98d62dcc3448a4304fa2f5404b92b48fd7173c2e685190a1a145c58947dd8ac6155419ac67d094d00b63f5868918cd001e002804f09be18bc23b8473091e001c5f1802c800b083c0028210805b2e9c317804f09be11cc016868908ee1f043e390590f5209f400187dd02c62d52003cba7091e2f8c01686890066001c465820e805b00b419a4be38c2e18ec92b8210800f2e9c019820f0f8e1f243d4878d000d2f4e31d865a974f173c2e882dd05c60ba461b8bc3170301a404f80fc800f001c016cc6b02260c42003c48f0a5e09f4016800700ea044c0b18bec8fd7173c2e88c6705ba290c13e8bd3012e001c43d92b1188d1f7602784df08ee11cc297833505ba00b219acb61094a31ba016c27d001a0532002c6210c2e188c2f285e30c1e00b40018005006600f45d382dd04fa1f743f58b81198e2fac6768351194e0f1c19a4b8189be11cc5aa81d919f24a645c04b5596aa12945f74bb983fa0a343f287e120864164109820f0422000c019803d0c1e178c30b86210c3a2dec1608ba705ba09f25d3cc6717c631ec26f853d24452dee5bd8cf2970b0ce4365828d173e2fcc5c2820f0f861f8c21b8be4970b18845dc8617175e188c5d38033007a2d449678b8497cb173c2e88be497e72e7c2e785d104221f0c3f1843717cb0c3c18b82e901fe4b1219cc6cb051a158c2b285670aaa0ce45f28bf30f821f2c8368873200e0aec15c8b9f17662e8430e8ce9171e210c6458bb499d30ae42e88ce9170601749608bb5259a2ebc190911b06ce108a960c05d05f621ea674c5cf0ba233a2803c6cb17ca2fcc3e5887306720a349608ba318c6330c1638cd90c3a1d7480352c1864230aa647c61d19171a0c3514c2b8ba230ac2114be58d96086414685cf0ba22e5c5f282cd18ae322c3e087cb20da41644228c8f1936290c5e3809f01fa01a402b8c3905de21ea647c5cf0ba21b5434590310da6324c61c86390c2e196c64787db092e2f1c5b18c9f823e03e25f2c339172e1b2c10c828d0582325c30e82110f8241f46448c870ba2327c213842308420d9c5f24c9f992e187410887c7100e321c3bc8c970c3a08443e58873190e4a6c34086a38eba1a8a5f2c3c107a631fc110833117ca1bac64f8357086a320a3bcc3c114710ce610c85ab0b520ffc19c83e707ca0cdc3bc8b972582297c2e792d108122a0453883ad19060dac61c92b310862f1c64d84ef191d4b462e889f6a58317449608413080e283c1d68c8306d630e49598843178e0bf464d52c18ba24b044ff52cb875a0992960c5cf0ba22ab406f8bc7258230023bcc2bb05721de496592d10816411c54e52d1a59617444ff52cb8ba2104c20392d28ef3174452f89f708124b2a19cc2190ef20ce415d82b925a24b54532840b208e2b1a96ad2d10ba22812968d2d10ba227dc20192d3a08e283a968c40508224b2e8238a7086731de4365828d172e321c1608c970c3a08443e087c720da1fe405182090516402c2fd86030c0a326c9658c3925662f1c17e8339003a08c41a28c7f0786299219cc3ff0aca159c11c836707360e04641833908520e4c015804300962d8c0c28be4a597173c2e8864305f208ac02b805d01fa2f1a3bcc6cb04320a342e7831d172e321c1668c57078a322c3e090590ef2326c8188c3905d62992645c1fd0ac615942b385550426083c2f68c8b007a327c26f81d917c933a618d80f897e707f41468213041e0844019803d0c2e188430e92cb16f60b1c5d38b51170a4b3c5dc4b7b96f62fcc67f8ce9259f14f495052cb99e60b1c5d752b9824603e243dc64304551b2e10c86cb18362e2c2e785d1019203e443d8bbd063221dc16d8c1e90f7306c2e785d101f22ef443b82f1184e21ec615d2bb084121de2e785d113ee2a0406d895a9087173c42146cb84322e2c15c8c1f058230bc61280a3051a173c43b92b3177a4b2c61586cb1862210e34b92b88d97173c2e8868305d218ec4fb8a810d96036c421904ea5974acc5de82b9183e173c9668c3105d22a042778c2890ef307c60a92cb259a30c434182e310ed4b362e786970c8a1b4a965cc15183e09941d6839b10f610ac16f8a7090ef173c2e886430d9621dc42187d10fc208ac188805700ba03fc07a8bbca59302a480552c786b20702962c0f917054b0e2d581c0a583048407c52bb8b5616a495d52bf87fe0f9a95ec7410e7a198c84d51e78ae6479a95dc33707d14ae632886d2a56f21143eb52b580be03d2959c5cf0ba202a4958c06901f94abe2cc8740816f00ec22f904b016d411634882bb11991a9630e92ad208a1a92956c0391fed4aae82d8473009209b2831c05d0c820b84188906304554aa60f781c2a54f11ec28784f2a54b162c38690a0a5471b4424384fe88db12dc35b846d09c14a862528629009211d28e5c50d239547162ba91c4a53f034c0e0529d9baa3b8c1598f94a5370a1414580a305a91f9e37587e6a533012431484a508e54a5e0f783af08914a560ac8540a2ab18bc8aa52939dda0abc6f14ee99dd23d7477e828f1f253ba6774829105463b62774cee9052e3d02948d2911dfa37dc1528f92a5234a446ee82a31b594a4615782a91dd14a3e9478efb053237d2947c29d052e36aa946cf5b1b8e0abc76b527b86ca04fc1a24fb59f6a49ec6e0829b1b4d49ee150927a9f6b) (ReplayFast.packedGroup 6 0x2d5c400831b0596082416a86910b7e2dbc3b78b0696df240c1da835b06ba050c37b871321362bfc335918d04da143c0488aec96bb19ec3a0400d800a02c42d585a916ae20040068b5d07ca0c6c35183fa91971bac37d46a38ba21a8c54a840513fd1a8e2e88401081228121fdc6a3191100361cd8b5707f615942b3800d07010fee14680050432308413a87c90f2e00e405883fb100316ac5b081c087f703fc65180b501322f24094843718fd00362e8842107820d9c5ab8219000a02c414685ab0b9a232c1ce81fb038203fc1ab8b6f001a30cc375833120fa20043ad83fa801b00e413a87c10f9241f43cb832f001a02d25b7cc2519aa09d437587c120fa0cc2465cc2b16ae0864002828d0aca159c1ad838325662d8407f8b6f184a2f3c01c82750132232c3e44b6f96c20c6c5b4c435086e320a5b0c5cd0ba2055c0fd4b5d8ba2108a5abc0050b5602c40df4b55980e17441cd842d084630225a8cc07086a300a51cc5ab0b5215942b385d107ca0e0c21148cb8f2e02d243dccb30872321a3bcc5d108411b2e02d887a8673103c563427b85fa0be45e392b3187109e617482e317a24acc621402d8822283a003c5d10816100c50240058d96086414685cf06720c0c002802d0066083c3e087cb0f8641b482c88450fc609e400382d5176a1a4436a8baf0c2e1b4c31c842b1755001e10c86cb06720014016828d0066083c3e0906d20b21f0c3f182790f8e201c2e785d10582028c003827b01fe0c2408380f917b62f745e78779201509ee1468339000a00b43658033041e1f0483687c30fc6086482c827900de0c0c13d8843259a099a3f5c05b04591f762e687db8eea1dc45a546a3886e330a215c4970cb509ee1468339000a00b43658033041e1f0c3f18cd1062e1744213842b0866336c21180c90fd509e6037830303fa0a3416682cb04f21f6c3ee827b0bcf1b54133427b8ba23344629805b044e08ac1b385e704f60f041e286a319b51f762e785d117020c44083811317a91f6e2e78c770daa31bc69a9031186d09e62e785d10fb6027c07e80f900d204845fc82d717f900b6002833906061b2c10c85cf0ba200b416682cb04f21f6c04f85ed01fa2d8403482d716b91f6e2e785eb20621f6c5e182d7177d1f6e16d82e1186d17ae63b82db17b909e614685eb18ee33445be828d0bda2f743ed8c530ba2093467a861704221f043e190590fc609e41e083c7078a32b466d83730d47107c213830e8bdb173c2e88c9e8bd7173c2e886d50bd631bc5bb85ed193e2f5a2f6c6d50b9e1f6c8188c4c8bd7173c30b82110f861f8c2f58b610bda2d4c3ed903116b917b62e785d1062203fc07c45eb8b9e174464f861704221f0c3f1830f0c2e08443e187e3062203fc5b4402d800a0ce4365828d005a0b045da8b510daa2ebc30b82110f8241b42f585ed10862e3a2f6c5cf0ba21904115805700ba2e0c05480fc8bd7173c2e89031171e0b845c180a90fb900b6002833906061b2c10c828d05aa028c2f687c10f8e1f2c3e1906d20fa201c43987e3005a232c2f58b7d164a2f741708c530606093436f45eb8146173c2e888430bd62d741708b5301f204845ab45eba0160f0434b85cf0da618e44218b2516aa2efc62882e50c3a310c1e98c3b14720cc42f586a2947317441b38423084e28e25aac3c105c20b7c5e883d317922d541168009065d2d562e8836706d2108c1d68bca964b173c2e887dc9197173c2e88cd116da210c62082e1179e1f7602f80fc805b0a343ee828d061e0a342e785d1084e00b44658ccf19a2330c30e869710861b4c2118211188218e41b387c120da08a2465c5d1084e15942b38433164a108421183d30fd6210c1cd83828fd717342e88cc116de304a016c4270b9a17442158a4316aa2db2002c3390d960a342e785d1170a2ee400282c1005a232c3ee80f90fd52d565aa8c0696df0e740fd4b258b9a17446048b6f16aa32d23f5c28d0d960ce45c28bb9000a0b0401688cb0b9a174459287dd0fd60c3c2138beb086617b43e0906d25822dca2f6c1fd0426083c10885ed007a185c30e8b7a97d7333c5e7861d25822f96443821096d32da45e7810b19912da621385cd0ba210cc5b4810b16e72eec5aa8bca96d317342e88c0b19722d560c881fa8fd70a3419c86cb170a2ee400282c1005a232c59285d10fd60c3c6208427085610cc6218b1318792c962e88b6d061e109c215843316de2da4589c39b08451fae14686cb06722e145dc8005058200b4465830f0622086419c8b85000a174421387eb021609245218cc9086632d4601842107a606ec1ad4a43885610bc65947eb979e10ac3f548cb85c60ba44658bdb179e187434182110f9621cc35148cb8b9e174407c92b3023e2d72016c2c117720a342e785d1005a0b8c17482e70fd6232c07c80ff062d232e019820f0f9621cc5ed8c8f179d1fae2e884270fd62f3c5df8bd10866108c1b88bca8fd7173c2e880f902424acc5fc402d851a2ee4003c7dd0b9e17441878311020e10dc07c8bce800b1b2c19c8b8517720c0c10c828d059a00143e087c920da416440b8007005a2e9c2e785d1062203fc083811317aa027c07a805700d221ec62447dd81fe0c42016c28d005a01043118bb90fba0a343f5845f051a1fac5d385cf0b9a0c4407f88cb0a22146c35f8b249197173c2e888ca8fd7)) (q (ReplayFast.packedGroup 6 0x301c1548b8686e31cf40068a42864b0a745d142fd8b5616a417e832507fe0f9c193879a864b0dc417e83cb185611042e785d117760c9407c43cb8b9e17445e880f9025230221b8c3cb05fa1a8c400837105ea318c43a8c2a90031a8c1e582fd0b521b5c5d787691002317c6318c730eba30ac50e832b131520061768801053e310411d8c2490031b5c628823b185d0dc663b8cd105da0a5c1b846a3850221dc1958a70879700141408327148d0bf619382fc86e330c411d8c5286371a5c46642fd863600141b883cb1ade1a8c1408c0918262eec17e8a7087970dc418d85a90b560f2c1f288010dae00143488287004e0cfc10485630aca2d4431882530c1a08ec3294801800a0a0452385a90aca15543c38347069e00343b5873d14850f2e0028281148e1e6c1428ba319861a4415a8cd886e30ca410480050b9a159c2e88555100207ec5b080a3076606641418287008602045d38b84863717441e5844108420c6c1b88b6914710dc61e5844106361744210823b06e20d6c1948b60943b173c2e880d9103f037450e478796a62e7c5c582b117651a8e2e785d125710f2e1e5824f064e2dda1e5c5d116e60f2c211839b16490f2e5b98209000a173c2b185650ace17442aa843d064a03e41e58787103e0f4c3a0835b04be01b43514b738aca155412182470e820f2c40fc209000a16a40518787241e0a1c1e987690be6180c1ad881f06b92d46002828116e6291a351c2090146012c143860502a200aa140c6a305022d425dac5ab0b52174421183e70fbb028c90742818d460a043ee46f18ac6159c2e8806d0462108a19dc20b04120fa2140c33b0d46109c140812f16c215542b385cd0ba207ec0cc825106b60cdc1058ba7000a16ac2d4842307ce028c14386050de12ebe5d78c5f0536333a5d7c297056231ca5d5c1ff1a692e9e2d58567067a0502351c33b07360ed414084270b5616a42e8842307ca0f9c1a580a3241e1dac3514ba1866e108a1b8c5ab0b5217441b883e4971f495432c4b858c0a00aa51bc28f18490cee2e8842708420cea378c281084e17342b385d10aaa2d840fd8199008649d21fdcccf190e0a9c612433b884e0cec3cd8cc286770fec378833b18111bc61fd8427146e30221fdc281084e17342e886f1146e0ecc0fd812f07f52dee155829116f528de1cd80068de30a0421385650b9a159c2e885550de204bc0fd8b610306066451b8007170709141c24a378de215942b3824504be0e1466b825117d2309c1b2835b007a1bbc1a286170272085451b81489703028c1414b7d8eea2b7a5bdccd91af6318a5bbc5d104762c942114b73970e2fdc1578c0696df04a407c437186e2108a5b4c5d116252d8e5b18b97173e0a8c5c54b6396e6307c1548c2485032d8c2d585a916d20a045b74b73854a0abc6434b6f884e1744351839f08452da62d581c1084e00142d585a90ac615942b3855506ae0d241a9876707ca1a8c1cf80071742330c66f8c270eb60abc52c428185021d9a5b1c7dd0796109c194880096b3068487a4b5396a60acc1578cce96af196492a82148de31bc4644843919692d563e4878d00e52d4e61282b5185d21ee9198ae08fbb2da443d46a38b9a1f74521877316910ce64a2840512c5001e2e886a3000e0ce450745e58bca0cca13ec68704f9001e0038a9c964b15942b3838507060c6c6154a4396121f745a6479b8ba2001c3cd802d805a29c2469c0c9037d21d62208bfc8fdb0d1c1f2479b958e001e003879a8fc329a406d894c8f3729942e8840513ed1e2e3b98a888bd716ac2d4909885030d5c0e0427b974e17aa006c00d19aa1d64667400d8eba1d6c67f400591a60034213800501620a3410c904706320eb4165827b0f361e2c13a87cb0f8621143f1828117ba2f2c5e387ed17ae21d418682e30fc209345df487582222f523f6c6170c7635623f0cbc7084e2d4c086831685030a043c582750f921e5c04c80390b9e174405a80d901ba287a140c78b04ea1f0c3f187c90f2e1f1c40387c120da00e421388750fda4b046418c8718720a041268c9307ea0f0468c92188f17307c6188bbd05d21e2a3cdd2b301522c94131478b9862307c21380990fda040c3f287e10fc61f443c5879b0dfa4b0460a8a4316b200bc02c80750172038c2848c289487093437248d3a512003243ac8751935221e080805900e521d66188bdd04ea35e43f6437b869a0d3c852428185022f1c5a9810d06190a0604c837b016a04045b1407f910e4b02006c00d000a02c410c828105960c6c03f83fb16ae1bc65218c870852320a18dc5d107a61082140c07f000a02c41408c2b063620046038c0916aa0cee2148c0285030014058828106362002140c2bb00fe0864002828d0b9e16a45fb8c1104ea18743e588450502304c34b92cd0da6303431c86590ed21f72140c2750f9621cc608861d1916301a03fc31d000a02c410c82d505961a44006820b0b5606fc0e0815f02a220045ab827b00fe098c136887525661894325827911a6183419d833f0de20a2a03fc5d1024a01fc481802b05021084538827984f22dba13dc6d51086099213cc27905ce09ea13cc27919112dbe5ee8cdb05ca326a5abc5ab069207021e5c5ab037d003600685cd16060014058821916ae200418d800d16de48c458443c987920f2a5b7c00d0b9e2be400280b10432) (ReplayFast.packedGroup 6 0x1346268859d09ad3f3656f840f15653ece2ac855b07053d2e10c90469ce715dc86d4e6d864211326f1c5590ab60e02663c55b0ab20e0c6218cc69af31bb43a94d3581b613ca68ccd191d69348e2f986030e35346673681851a4533fe15c8cda99f318cc027907699eb059c69b437586ee0dd42b74ced8aaa16e2674c62d0c5e151266fc3f11369121624284ae99b7028c06a40e781ce469a66ccadf08222a22653d051194d335e07d8c2099ab18b438d4cd1859a1d2c94d4cc98f420452663c231005532e665c826c995b10445ac495d954a01c44ae47278e4e182c6564cc38d5e1832660c6f1043232e68c38094994726e46518411134d32d60d38178994724f44dc8ca3134d077e06c8307023104f60d28ffd03be027c09e4cb3a28209e42554b8383de055c85f444597061112656c48121fa0fec4474895a14a162444a4ca7a0b615122c6c20506b50dfe2c6837e9947068464fc0d90399326e80d90fe992f059c0a18185239d0f3e13883ce91a706ac4694c938812101454a440188022812647c011002603ca645c58f20e1322625a80db039245942794c83880a059c5ac9009205d31fe2c390d898f73bac6138f4298ef3de47f282971e2531ce0678c6f82be070a635ce5b1c460a5c71c4c67835203040df4c638736314e10c826298a331447b48fb3078e3f22628cc511ebe0f0c7a54c51879a0f147d84c4d929209b2624cb250b1a44741bf41958ab60652623cde30a62364a621c20b040e0e0a620cf8f1f3214c47394c3d9cea3f0c2988fcc987712140364401880a100261cc4af095218a483b4c37834e082c1a28609203501ee29285c1103501e603c800100f522ce1b2835b0dde0d12458c8b1116600aa619c8c5118e00aa618c3b3032530be0de81511ff206fa615c163037905ee2e09214827b05ec09e802a880310044ff46a585661a92448c62511211cde2c2873697670eec5d946f1875a1bc2614c5bb2319309e147922c984b488490f4c2182da477260fc585226d0f2e31983ca9837161491e4c1581520a0a109c399211107f60fe821290d70aec4354c138ae616ec8c74c0982e23022608c5870a8117760f885dc88d3162423440e983ca03a2606c74d2181302e0d281e30379159e19b821f043a159a604c1eb200509de29382769807149c5fcc5b917ef02ac89f4bf386ca0d6c377871a8e6f1c7c1c7873690a7146426b885323cd2fbe0d785d116a52fb622981630a812fae25a92a697d303241684bdd8e1e1db25edc1f321a52f5e2bf857912452f460f9815721792f2e22984570196138a5e4c1ef0bb92f0e2c390a0977f1d4c2dc4bbd81921af40df8bb98b6e1da25dad28f25192ece193867b04d52e9e1d68ba3864e11325c5c5b703792e1e1068fb505623eba5c2c3d90b712dee28b91c496ef4a6c1664b738b2e114c22a867d20012da68fd823896c3115c294878296a71d342dc49119f1e395416d8f58920f28745a88905920a142c28a8906920b2444287890496a3114c22b9204964b163494a4a43834a16e251cc5bd0a1612d490e91e690a720a4429408f88a611540478597095128de4818775126928762298455240121de2cc90ec90eb094c1ae48438b161502400c5990a52115439281750add1e6e0b883bd212d072e90381ca8f071d340d585b88ef31f741f446f184320c6413646a3923a243c22d89268bd70a9c14d82b31f023d346f480a30f05159e1be8231046606c481183e48a7b08641ae43fb81ce12fc28043cb8a7a11d2140c6450d261832002c3fb000e0bf4226800505fa0fec00381ef089909ee13d8c5719360bd45e34005800a159c14085a90aca15544cd916721820f2c52c456785fa2d8c19287dd08ef11dc2b38c5f0546306a2b3c291146d11de6438c1f052e315a1fdc3ad000d0f2e2e691e914a90dc6008801b01a90c961fd832505460ac464b4325983e0aac6174279809e18bc23b400785fa00141408a47000e2d8c13c8c87183e0a5c1588c570fba325a13cc2fd000a0a04523800716c609e461282910556306c3ee8c2e84f30bf40028281148e001c5b182a3051e0fec3ee8c5e801b173c2e68b0315f2142c57a4007850216ac2b185cd0ace1744102821d0796001c1d9834706a608f412a81fb0282070409080bf00da1a8a003c5ab0b52174400680072576108c1f34007801a0f2c19292c3000a0a0452382fd0ef209e40038cc318c60a446444279843a081414085ab0aca17342b385d10aaa0e1481b8179120608fc0158199017e07ea006c00d000a0c945c092c2801b0f2c19292c30146087410282fd050216ac2d485630b9a159c2e88555174e0dc41f285eb069e1bc40cc81fb0242240c015806d10862ed413c876b001a29ba378c21d040a0a042e685d1025607ec04086a286e30f2c19292c3043a08145d3828101460dc4351c90300550dc62e685670ba215541b881fb010206621b8c12b02421bc2192c34d06e200141408a470b5616a42b2856707d21a8c3bc8381000e330c1928c6286e30d64002879b10d20dc23cdc5650b520d341ac86f5043e08142d585d107ca0dc4348879b004e183451c823308450dc62d4876b0aca15541b8479b800a063a1e5c0050502291c17e8c01180e0f2c14882ab17fa1f7460846a3800a0a0452382fd0b5616a41f48c2b0aca159c1c0800719122dec66143cb9802)))) (q (q (q (ReplayFast.packedGroup 6 0x16742ea850f09c225c422c903f12fe1494299883b01f6169427681c88b3b059c4b181a10afa167406f895a8b3b07243dd80fb106221342eb91e70b3a25fc953903f12e148768428977231716f4285905f9102256a527c36f03de15f428980db231626e40b3921d20be1aec83c80b1149e07242cf85d7109a20ac193918924771b24371505f8afa059c06d851320be2b4a90ec513210a1da4569869d0d7a16f425a8a45232f175c059921ca317036c1b781ef001a06848cb918b0d7641e40588a4f242b07240b38ca2949f15f428987bb09ea1e8436481190606293a8c5c57d0342127406d85132315465e2be81a1093a036c2899085231727540b381c901f621348f38ce988d22caa24ec5130b7a175c42680fb10561272236c5bd232d0dbe00687750ede15f41b7898b161207bc4f48ce9167611b459985bd0a32175c42887b1064e462c0378071164619f423f84ab0dce162496883ad00aa09b2236c5cf0ede1dd45848939126e06ac25b92a321722c8c28d807123161ec442891e7168a149c2369214a317307c9018ab8a17312dc95185cf0902453485486b708ce4032854c60d204642e282fc5bd0bae417c4264ce98a26059c3b78775161215f496c859f0bae213407d882b064e46248ce86c925ad26962cf85d6893b12d406d918a86df0dbc2de8ce903de00343b785d3131627a4919851911022a3a1b7cce903de00343b7857d0ba6262c4f492331666059c0d0836f24764b6459d84b708da4a8c4d28b2300e212743dc8b5908222a3a24ec939126e20343d8818d03121cd40a1849d093e11e422c914d2152151296cc1670ede15f406d81c90f7603ec27a8831109a1b2488b859d064e4a9c96bd253164548ee289851b16762c8c91ac4b7134b119481f81bb09c50dbe0d081ef0ede27a40b3800d13162d141b789a5039643761ff91d8934b1dbc3ba85130a362cec59184b70902404427f80d70d922a3c4d284110f761f7c193867d0dce1afc4cd8301860e09c4180436f8ede2d140d08167157248d41c79119081e1ee40e587b10fe2146c60f836f164601bc86e51db839246242cf882b234f213488b49a5834207340e4841102ce269227ac7bb01f620c442684f4a0bf03ec19383ad20be073a86ec2250cfa0c9c8f650c581b2476a674c76f0eea2c22006c7750ede07cc0068b0888df058c93543b3825e1b9a006c00d03e611ba006c4c308d207b43ba81f31392003454e816711fe1cac51b8aff22020ecc2d9874d10422b1c0d0840f0396142c9518af8876707cc3ba81ed1392003454e838f15fe440447f872b146e1d9c3b486f70e0e1a7435590dd0c1a050c1d9926b0162048451c8af911162b5e243850487671bdc3ba89c915fe23fc3958a37158e103c88c83b30f6e1ee457686610f6248ec96b400d83e6003423747798a6614dc22c81430e4f469c271446f8eea1dbc5848af5218a16cc842400d83e607b43ba876f09862c244e484690ede1dd4584800d0e9a1da435586bd212a18b40d588ff0e5628dc2618aff0e4e0e2439a8337000e1c1c56b83e908de1834576903b0cce116c67247278ede1dd458490950dee1d343b490dd02861de493544698e32058c860876d0b6e33a2006c77514e21dd4563876f161223fc3958a370b7a130c4408515001a142c5768af9090245342348726a5af1bdc38385770c1a116441ac66509551c9e261839b15ad11a624083fb0a4e16242348161111e1c9c41a8276876716f42be85150bae213442780fb0cc241444e08b59158102261d98088a5ab035c8ed52d3816204da968c62f20ed4b3e0d5833aa5170a6c74749ab871a0e444d543cb80a60f2a405c80b0fad11be82d928b08dd4b362a0911d21494b160b68409039d4b0e1d98268a577055c0e14c9b880a2b325f1c2a317c531be64d80c518dd30ee1188c3aa573082c10483e0a56b1afc19182d4a56711ec284849aa3471044538511582ae4aa2626c5b5222a406a56bc0910cfa48dc1948c4c95a3017c0154acb95962b5c568415ba346138a044c08902b6064a958cd47023529fe53f80db12b14a567fd84c0a51f01a407944f18a1213c2739c5c31ce54a362328b24a51315742dc509d8722427293dc6bf01a61392828c45b0aef15dc2e0853298932c94624815920a149d6049847ea4bb0af466d523d851a454280ec62f08dd0e9e0ba8093074e40724d1c0d9134548c638b87070c19268e06d89a2a45b1a6c260521f8a1a133a90cc3090231485681185b8a41f3f3c2658df4a40f050c0e051c78a2e12d48e348d383ea234a900c587214944962c7848109511e0622a87808ef31d340d583370ef1135689284d4a3eb116460850078b0e497480351e98902163c8fa8c8aa21b03ec8864ad788b62b5a8eec5cb096a036c2868c890392153440d87b6a07740ec0ce407b896a01ea8decbab00b61f325d0c3e917420f9a8d3c5b50381463e0648d6e97d30c8c5f4518d812212ba8c3c5b70381331e88e8cc70a81459e328826a977f18243028457177d459613186e904d944fe00880d4a26f116c72250ff813e436e02f80f2a1b30eb473650d383ee113285fc01b035243fa85ed27b06b9426604f80f2a0a3013c0e04ce98a8a414467491bca11332e4041826ca06f058c44a50078b0e429488e8c10a00302bc1454ffd8d220a227fcc20504120b2a26bc3a104d9) (ReplayFast.packedGroup 6 0x71406c80db11ae14f454051c5864e4712109c57f038a174c0fd81ab001a26245a68213126616fc49a8ab7151a308407d884d0bae171c2898b2121722ce25a0c5bf0b762d02852c58b214914d629a8c4d08b216b42d984e917421afc81d44d382ce215c3d188510f62213407d84d3031914f62e784b72546468c8f590a90cde1adc39d863309c1084e20a8399042614f28d1c7510d9e468a8f5c021004e11540798500a15b20ac07d80db0a9f073c0e6854f2159473e0b381cea38b0ec422351a38b9e12dc944910aa32f036490c512b809e44aa8c5c04d24b9462620581cea29308641ad513d873609b2548c41115211b1636282d2a20714a48f950f58616046286ed1f106b543167f28f63052a3e6281bd14919691636105858c996b16ec2994bed896e140a2fbc5cf096e4a8c80686b70d5a42a22b3c51301b6473a29ec33707c208240d583e50e9e159c2fb802717da40a438d853c8acf0cdc1be81ab07ca159c119835d06b6408c31681bb20f125ee06f897a992f137427f4c4d828606ec8f58534989320444304aab8a264622526c151196916761cc903689a7325c0c444c1989a07021d3c1a121890dbe25b91b8801b0dbc00687750afa1cac2608a3711fe25b41d3874d035642143b48af50d3a1af435a86ab0b7a146452385d70166213c41384d3096612d42cf8af8874f1dd400684c112da23fc3958a3706de167457c864915ea14641d346498d7612dc80692a3210a455441043a78eea13042ce8af9158e00344b6872b146e07142e981fb06de15f457a85bd0bae213442780fb0cc2446454e83a70b6616dc3248a4d15da2bd43b686f71892414457f4a4d834244f496a8a708c9316cc47f86b509a34a8c41043a78afa16f42eb884f104e1da43b3869d0d7a1bdc52380b309a211645928aff185247140a183a715d916763ba84c1158e0684006896d06de15f428980db093a2bd435d908520f206ec2ce91a30399167607d84ed109a11ec8f38aed207e2bfa276c7bb01f620c4426927109e513061b7800d09da1d340d59095210a1da419d869d0d6a1aac26088a712ee1c1c306864912fa222c243859d0a2a14144b886650dca110482283e68b3b1d3484287690d3a19244be89770b7a425437b857d0bae213c4138661155612cc2ce464992ee16f484a86f70afa12d428585d7109e209c330859d89a602c493581430c9211a44bf44c186de13b43a687690d561ad435e869d03560cec84281ef0afa13042e78b610b3a27544cf85bd0a3202cc2eb884f104e134c259859e8b3b173c5b0874d0ed21aac35a86bd03560cec84290950b3a146428d8b110b3e16b45268a7b864e494a526c5cf03560cec445903b0dde0fa22cfc5cf149916760b385cf0e9a1da435e869d0afa16742de85d7109a213c07d8827155616b4259859f09a602cc51e459d82ce173c3a687690d7a421455585ad0b3a29ec2cfc1ab01b240ec95f81ce8b3b1d34842857d01f621342eb859f23161672555c5cf16c21d343b486ab0d6a06ac19d8a4da54642a22d2ccd7109913061b784ed0e9a1da435e869d210a07bc2be84c113aa267c4eb85bd0a3212d48cb44c186de13b43a687690d7a1a748429095035615f42608b29149a16f428c80b30bae213442780fb104e0c9c26985a321ea0ffc1f2834b088d13061b784ed212a1d3484287690d5613040068aab0b4913060d5874d0b5a169c2608ffb015e417e935835107d12aae06d851302ce0dbc276874d0ed21a7484a81ab0afa16f425a85d7109a213c07d8827039e134c1ff80b107ca0d4493545a58e9a1da435e81ab210a292c53d80db0a26059c0e2830701f2169461081cf21ba2aaa2d2c0fb109a479c59583270a4e2f1c2dc44ed86de003427685a5114e22944be85cf254e00342d284ed12fa2294453836f20be16cc9519102a0bf00342d289770b7a07bc49e84ed12fa2294453836f0ed21d9c35a86ab20be14544b887071116183433283270dc9417e82f89628b4b13b41b781ef0b4a26e447688ef15aa173c90e92a78d76421425b900d0b5e16dc953521d82ce15f456985bd0a32175c42680fb149e2a548ec83ff039e33a606c8a64949f308453245a589da0dbc0f7800d0afa068452785af0b5216cc2db85a50d761db437b90790162034406981bb25ae059c90e85d50a36138422c915519d214bc2998475107603ec0e480d701b244f45404ce996a233a49519163121a40fc49252d78d76275c45688ab201a4a9e951915522c548762db85b30b5216bc0d0921d01b22a0435d8b51201a4a8c8aa88d722c548760b386bb0e9207243dd80fb0f42213408c811723ce0c0c0388ce916a2403437186e722aa0a04467830711ad33a658a903f1669169652785b30b4a146428d8b2913aa247448d8b11254633a44108a4b0d6a47dc19086e68b4b487406c89a70342169488c90f507fe476452f521d834215f42ce89d50b7a175c90ac84d01f6328a2cec57d02ce16740e44a4fa10a1da435e8a4f0a32146c4ea8a4b162233a6674918b81b229ea674c167034207243dd87df064e19f437286c914f60c062088300949f068467480d9149e446452f8ca321ba43d2674c1a1242a293e84285a58afa167607d884d0bae479c2de8ce889db0dbc0f7800d0afa172c5278963127a06840b3921d0e8a16cc8c589770d761db437b90790376)) (q (ReplayFast.packedGroup 6 0x22c28981810ee6144c2cc891f1242441459d418183de2be2045c153134e022c2a491e7166a11e49468b3b03022c522a4c1530116269c42680fb0a9244643378aac8a93084c0458ad489ef2b542028af88117054c0f789a70426036c27b84790116479c56c854907020c0427a86c9162e19e435d86dc89ef036c0a981ef134e022c8f384f70a920e04180854b251a159e57f87731689152e591877315d91526202854315fd13de04591e7134e084c2a18ad88703073c0e6854b1349022e0a981ef109a03ec856808b074e1014538408b909a42b41ff88570f46214440680fb01b6269c0a9859903de084c27b81750e4a0eac6218381070a43ac39e865506a206641a7806f00c600142b381171002152c05890e3058a022c64d8aba89ef324c56344f58f7613d4418854909ed269e0a98213001a2b8c4ef8513134d277e0068b38934f00340f789df134e21348f383012171293e58387731699269e06d81a1134e07324efd0ad134f101458348ed8306054a455c4b7202247ac3808891803e009407945c7835630da200cc93080116862da8bf68b13165444844ed8ae632d20bdc57502f5134e34d900088cb165490543e38a2216821d2c51123390dbe28490f6839300d41f141818b7e171a0b0c0ff1945054e0e285d301fe07ec109800d02a605844f388ad1156277c2b981810c92269c4eb89cf09da328a0c0c15302c2277c2dd8573115622b400689e7038a174c07f81fb03020e942e38513139e275c2ca8679096e4a8c23291f311250606109921482c3054c269800d0afe058484286bb0b661db437b920508b22f745a1858920ca32d20b0c57f02a6134c0e285d301fe07ec0e481610b2a19e48498a1d06de1edc07d8661109a0e9428988ed096e4a8c808846520e2224c02f90db08ce008c012860d030214ac39090fc91db19e42ca8b35076240dc848436f874e446452f416182a6134c0d081c50ba603fc0fd8427001a172c5a68b4316821d1c29285890f6e1eec07d881b0fbe213425983a50a262ce4808836f01ae1b240b08a8c8b130e9c54641c98afe03fc00681c511da293c25b92a308ca072407d884d074a146c487890d076216221d2d1e70bae16fc5a241c9a546059c0d083a72232072406b85010aae115446b8a5f21360e92527c57f238a03ec527884d0b7e313488b4153801a054c2a189e682a7134c0e285d301fe07ec006857f02a62fb48a28933126a2c84324912709da2ce20a9c167231248d449991272012054a5f6c00d0a8623b2527cb2309da2cea476cb4d164216fc28d888115191e061dd90908b13426c8c14465896e1ab4367914d09ca2fb42449194860315ec2764161860249ec4cd415388ca058481f85892272050c0a9878124720622276c51b01b613b2269c213001a2b8c26988ed1599269e2ca90850d7616bc2d485b30b6e1db44d3870b22c523b62ca88ed11de07142e980ff03f619e48c4909315b22a5452791e70a26480c56a4a4f909a03ec52744d38426134c4dc4ce9a30e1d9a269c1670426003457188ed11de134c8a2864915b242ec56a44d380e2146c2bf821315ca16fc2e38ce909a5480e25b92a306de224c36791f388ce18341dd8721212147c635d8bdca38b0e9c0d081670392468e06d8a80a04f155c81351898b1619e423284a70ad20eec3a051458d764512893d127167145a66bc87530de60d7a893c0db034207240b389e6a1d3036c06c8a7ca17716ec4464213a10e084a85ccb43251a2c822fbc42307c911e60ac90ba8813055c9354213842607bc0f6800d08f224dc49c898b169a17dc59d84090cde2ae2204c51301b62c240b68409039e428c42691e7168a4a34591857b09db11ec2764aab8d7e139a23cc21303de07b400685bf0ee62c1c481896d11fe17dc57c847902da2a74337c725235517de0d584b7234617dc2cf866f0c6643a223cc59901b6144c4468aed251a19e457f91e7109a215c07d882b0f462aac8b486c908f21b94257830320a9428e28990ac9b4f1afc2724d8b83564a7a446c51301b615ec2e3847b109a13b4415888c989b171c2898b14934f198c391874108861b9a4afc2ad1b4d19a633487408b4b40ec1f345359b160434723421384261dcc84381c50ba6109c0fd80cb08de2d144f489370af216ec0b385a516762a3c29a840b01be449c41d477981be462229ad26b0286001c0d585348427084c0f989c9001a07cc8438b07019649ac0af846f02ce15fc5848aff11fe16fc2d28af914e2037c3bc839f0e4a4244576815b0a1e11ec25991e7232213ca3bcca7108de2bfc8438b0924d606ac0e28a9d0846104c0e787b70cc21de4626875b0eb216cc25d84b91f922e8435f82868b4b032c935815f08de2f2c0d590b9214514f62d291e6842707142e981fb03560034843821313ce0ec42a1893d13d2269c4ef88ab0b7e15cc29e89d70a26175c42680fb215a30841ff91d9135d084e0e285d303f6480c0e285d303f6421c109854312be262c5a285bb2389257e2a183b10afe059c0d581c50b7e4714452897f12be256c29e841312fa037c0e787b701f6198442685d70a1e25c433c90910b2a40de39d85690dee40da8e2c543076215fc0b381ab038a47c48e283ff0882073c3db80fb0cc221342eb85c70a2647cc25b853d124a31342c651f3962a19e484886e70dca1c8c35686d2a3e3) (ReplayFast.packedGroup 6 0x39e473f829f1cf930066008c0785624a2a600ce99052e3afa5ffc64123512ff602491c893bf1c4c39d491b8c2e18ec24b865b10c21f0c8c448858cba490c03b4883a56e1972432c163194d0806100886511060aa41498e8e910736741488d9890cb08047448d9b053a3a8a2f7cc490cbd09ce30186c68403080413992350522277a139c2011d1239e41518e8e84030a34442804d0c6203540d4820104e63a4c615907684e70a3402680d5035209cc1ac81bc84e7080474e828d009a035404f8e131d12221487190dd04e63a2c1a683471cd2329c746853112fe0c1c0838d1d04b23a5c39d8735150509ce74e861f17f62ff405281a90c620a3437582730d8e1a342dc427397f62ff40d486310eaa06f47fd835310423a3431c866720ea3a5c4418865203d0806146804d01aa221431890e321ba246c0b1834d06b20d4c9118ea504020a446008bff1d563a7c7508ffb078e1a34363874d216e113439884351585080622782010c620a347518c05180e3ac47568ec31ff61bac30f868d0d8e1d543a690b71042113431c84390e6241d4561887f04e617ba48dc28d009a246c06a4ea59d4a0a4475c491b835206f2442c88512363a641488ebe92370aac14a8e8e910b3a24753829f1d451eb6298803f11090e96938927b12ee1dc459992891432247448d85cd2026177458889d500e2059c946902f15a61eb40d59185212a03ec41586ab0c5a0e9459485d90b3e154c25f8771166606ac3a692172512109c0ce8ba0a42f485c4bb929d15a61dd459685dd251a275294ec771243a2cca946d28914321dd46418b2d00e2404c58852178ee22ccc9448a19242e2ef2944c775165a49fe0f490d4a4f71dd42ef8b2ca4e31dd45965217801a07d4596454f905a1edc2a751f38b2a1c941d4908e903320640fe511980e2144408b443b82ee15ba1c6c405071a10ec88c519ba5a6133a8cbc09f243543ee3a4915288d31c640b18545218211a43b684df230d425e0ab92bb0326010c0409216a11b1c4c8524d478cfe497264fcc9f1a8e465a834c3a70a32466a64fc40b193d0f3e0d59069230906560f191f2818b06ec16a40bfa1f60f3a042c55b211901f62cc80bf018a065403e8085029e05bc84b4195832a066a92fc6ed0b7149762ca84ae86fb082c103837c91f3185447c52538bd208b291ccf5d1e560bb472c4c8d83c632328d4c22b256e19627b5c5690aae46a26a0cf6b092a3502783c4951e0d48d67448ea3052e39ea90ec6bd2309486628a91e6a2fb034c83c417382e645f28c8d0410d22354414450d78e1e45821d7c1ef075d0fae105820907d530c60ab8c30a107180c1a2504ba09602ea613c495016d29861508ecc94bb29844f6840f14b9106e20d9082970701c464144f189e215ec2de9190888b11149178c271e7111167718eff052a3b4a1d7c175075e435c5c185590889485e80d907ea42b105c20c83449fc31cd43988fe0a4231b3c8dc4b6f83ae2dba230c0310c261254298846118921972074c1e501d231ba905c41703ce112209ec15f0279481610c8bf3232617c465a43cf8e8e0fc41e75191a322175a901c6bd17b947362c8908d83d241ca639c1ef222a473463980c1211947ce0b891cd82ae0edc84b418b82d60e3c0c54fff8ac2154c7ff4ea9a01a45349518e918d6e1832388c7110c4a1cea187c30f0fca1f4496048158c3e2052741c62908e929be262849308bd2056298877d102a1bfa442c6eb027622121e6c6871d6e0f0c1e68e8e8d0f0f0c1e38e9084ff1a1c13f4a6d8d7e13a2535ca6f14da2a143b88a6a94db1dcc3b78a6c94df2a2c543877514dd01fe03f82149c2b3854754925f1c31385670a82e905f63a0a70ace1505c638428e2c9e70ede27a27dac9850ede262a7d7cfb51f5e0ad414f8da0a33b04ec0a551958c4200f410a51898c2e0852651c369194543360f990cd17b545161c59216839f05b40e750c38b06430a893c5bd0a32445a882c05f111143f60af80cf038120f641e817a82b305640f790c6a1f304ec0a450f7890612b2871c0270032035286ec025002e035285dc633230142e600e802301ed40de054828aa00349fc08c4cb584da09940318238994741b483e87eb0bd20cca649ccbb0e6233da626c4b724f504f60dd813c986f0164017810100e910ae30886410855277e73e828f1d1d257e4ef895e97ef079c0d28c2a97db1a641444b418e1e473256cc5d1034a440a33ac7230e4218343808674891313fc281848901e52ab604c80b894bf0174170822a93bf277c52f82a3054a37e252fc9df1bbe0abc94e49df85620acc1538dd492bf277c4af8da3056a4a724afc2ab12bd277e7758daf05523bfa4d3c699050926968c38768923f14648cd8c20870321341c048f9892a117a455c3d320151a6e1dd8ba28bf30ef495745a58d360a1a2a4c74d0b4911e686e835e839b06ac06180d3242106060d084050399054e04580ff001a07140a981810a9211e425b86490d764a8c2fc80170c0e403423a88ab0ed915260a9800d01160604337808b02a607bc1098ac7001a15240c08599153a44643db866111f2152c94686790ace224c8388459032243e427648f98a36479c2a18566830307bc0c0454982a607bc42680fb11f21522324cb510c9123e61d38a708a93084c0a981ef158d060647b88f90c92293a045c9a702a6))) (q (q (ReplayFast.packedGroup 6 0x5c60b881eb02ae07bc1de83c1005218241b3834503260d6c128844c82e307ac483912f083e248401380211136072c45b81711919072e47a851308a606840b6840f03962c9447841eb883e240c483912f075e19bc46f88991242144c1ff83bd003200a4013802116e6237418088b103d63a643cd43af875e23822a3c5bd096a144c2e481a101b6153c24e85471035241e20f8907120522f622980190052009c01088bd254a30ca483c3bd17a123560d085c1114e228e0b391dc883f44bc20f4533904a20ec26687590a65107e20f892e9047480c1c0441f9146232420f8773080a06844119147039605b447088771271107e20f88ac9147107c0ca88ac883f114c20f88a30afe1dcc49c9147254a241c8f388510f6223546148c13228a1bdc4708725220e43bc35148d5834a006401381430e1e06f40e0876d03ca486a451c41f239a24ba411c9210a1e241c50e890a8a9b208c959441f9192107c3b98921225e153450e89090a22142444f8bcb1229153620f8773124244bc83787bb10621edc0d087470306109c01380210a9a24545e580f5113e07ec06d8e168a9b172425a85c51036153427980df11a9107e464906f01f621340d0840502ce24842138453083e228c9528bd7125e366422992a5123243ec489491981162f2c22992a521f625fa045c921004e008407f851301b6022c07a8e169147060c4908027004224ac2bf8d9912322f2c07a88a301b639426ccc50b1b31394649580ff0a2607ec70b441f9272232401080270b2221e407a84051242109c1e088a701b643b420f88e1076a0e2c728514788a6249c95289389247114c49592a5124544fe229845709c1440e2e681ab220544462e68b60991b03dc6464c01980230aa87dc907039543c62d785a90add439634888cca00340042eb50b79512100c56f4a4f801a27da3edc7db149e2d22852ce370e6a38ba3edc7db16121dbc5814e9382ce3a4a7d3cf870e623e9a84bc76f125d37be6f787351c113e2e39a8f8a99871ae4661502f888e11340928ffb83ae436a761c09f227e222275ec47b08b612d495990e509e53ae60f38ba69d57320c5444ea5875a113240ec3ad17b51dfe284847b0a4a170422d877f1082209c40e8eaa99072a343b78a8e83ff07fc321885c94af1afc3714a5184c647fc1364a498e0e43ea4cfc7250752267a522c7250cf60ea43a04a3f83ca44420aec15d211927ae1da826a933f16445ae48d182e232321c0c38111a2404c52448d191a21cac1c08a57133e060c4f58a3f2056266a4f5c99f14ae23441c08ea5205629440f48eb913d601c40b38c83205e29143d79087212a19841d286f720a13ae61c081f512951606038858102ce45dc39a8e949d574acc037919a933f267c2ee838094af43541c048d191a2295a752c3810ef6291a74ac0db0a2211ec0b391472185398e80490c285cb398c16d82e51ecd398e73182d91c6d3a4e2c1807122ed2956103820504c923468978380919f075c07c449f8ad21c848a743819d26127c0f78380893f3a5452a43819d26127c46788d1212d0c0606d830121460e02750c7230cc61d0274fc7230e423a7252ace9323de295452381ef0d353a7637391d70dc93a6619391ab230619ec391835919693a5e0f9844c9d273a4c52a91ef148e150c4cd869a9d273a4c74aca47119e2344878849f216d3a4e2138e93093e2e8a749c4691335247e2de891e91f300d447c4e8d8b161d02735cf1b1c820bb479c4e6988b60dba60dc05308e12966863924b0849292e02581bc893f0e6c73485dd093d28fe51f8a568d4b1324352449f876a127c52b83ad148e28fe3b88a58893f39a41c48c7f2026295c60d8a3f133e2944524816b0bbe252c8ad90c300e2292c3d787b308b6145c33088230aee1cbc24f4e69875a0ed48788a4694ab29643b98a549b3316f42eb4d1d80b2125403a92430cbd0d866bc87530de60d82653c79d0fa9301e24480f8939b1404369437f980e0dfc34e8c2a910718a48c047d98c82017417691a886ff1f641bf8295053e3a8c758825104a608ec6908ebd1d0a190402d8ebb092e10ac42f886720da1e3411683691d5a0d34735884b830a00c403b47d986fe0a5414f8c070d3a30ac1278ea28f57013c3ec91508f1f212c83a477d807e1df21bfcc071cf20dfc68e82511b310dfe3d58e8d180e39e41bf848f0f1e3a741ac834f1cd23a3c7458031030a0aac09d8e8904763a0402d8e988f57301c73c824f1b311e3e6038e790f1e3a0411d8d988f1f18646038e7906fe123c02d88831cd200c40c280770f1e211474782ab1d12094c74b87330f55232e09d8ca2910718646038e7906fe123c1a68e8f1d160aac1b48e8904a63a5c39986411106446a1bfcc071cf2329c68e8d9904a608ec1278e971d023a34308864111963a4c31b805508ea14bc74f8e9d0e660dfc1a68e8f1d161d841b486ff0fd621fe836887e86ff015431b8e9f1d3a1ccc23a837f1cd242940c289cd092e3a5274fc0550c6e11d429783cb069e39a47458031030a04ec8ce8ca30f49232e6cc8c071cf2094c74b823b1d0219046538d1d00b6093c7468035092a3a3c4658e9d06b20d3c7348e8b030a04ec74cc07719461e22465c4950c221ccc3b084610cba39a4430834d1096232c7454d9b80b6446a653cca71b333a241558e8e994f301c1288e789857) (ReplayFast.packedGroup 6 0x24262658ce0920f132467349058a4e16e2478c021004e03ca477c57521a123a6054928e88132b9c574800d140d07c658f8773163104a609481d70f3611045b78421084623a40f881fb0bb2155c2ac855b18860cdc1c1928f013e02a4055903509fe194411d902306ba18b418e81ea83e3075c220842308420cdc0eb84410842108c47781f1081243ac3ed43a5874a2cc2477c1ab0e9a461482283e891d311040eb8b128813075c22082470812108421185d90ab2156c19b825d070510260eb812916de110436d86d911d2323c47785b30b6a10840fd840919fe2e82477c1d7088204a40fd86d916de122404f8409084123a625b8489013e1392473caeb08b62bf2472c01d004603ca470c7c30066083a46fc3db170923766238dd891ab29fc06c897a9187079c3cd46f98df2414245ec4951aed205601f88149177100452e44ad808212b2443c02f110d062e2c2818a917302a47fd47ad8c3e1eb20e3c583038d22de20b926e916b186c5374025804e009243bc02710ed118e311846284fb0a5413e43bd8b7a0ef20b9c1e302e522c608f90fe897b12f4908477d8c3e1df23cdc4570f351dfe0bf877e8b4316b42d048a9815e48b22d2c0af0b49229e1848307148d0c6618c8cc086fb0df4830489d8b0a42720f2c011211104ce0f281328bd70ac42f548538b7a214a44cc46922b122362948bbe804b009485f4877804a4742066c0cd25691e6e8f580848eff020c61d44638082118a3bcc0c903ca070a302c7230c964aba05fc411017d17fe4af85bf85aa0e022a7d257041d13d60c2807689e3026c82544ad8c46427c0fe449d883a3ae4212441f809e09e426f9265239109f616d809d04f90ebe778872f1de90cd619a8f3305d238aa19ac2e305c2399a195c2ad06560b8c1708d8e865736e41748d8282db36d46f082fb1b0d05667908fa905f6392a047c08f1d0e0b74740408f85c60b5c74d408d811a4662042c16d02b20cac042808e86571dec49741c78a2245fa0b6c903010a22640ac408586560214045d21d07010216045816d065602140e281591242009c01081c701ea071c14683af0032009c84380d5066a24521d7c1c70032009c14684c301aa2d84934800d113e036c2868bd4866b003493441c7a19a240a0b6c32b0e9a440c3cd8158811744441954085811623bc0e3892f11920214464816d03d2400c481416d82b223240d7816d1131071e0e388c8860342841ac8540838f022c47781590ede174427a415982b244bc49a416d8b9a115c2948b5282b324bc49a89210c0a17fc180815902da247419586d3038e079483d41c78bfe008411c81e50b7a142c50e890f0af62364302802709e2175c426882b17d6035c17a82fb1c2a3a04191828682db23244908935060205641d781c712060c0449a8a1d120a248448e890f11c216f42bd816d066a175a0e3c1c70afe059c481891d1b320cd642680fb0ef223620e3c1f910ee22b20acc301126a022c49088a7066a107c49c88c90b7e144c477891d11b207e40e390a3109a449c8f388ad02b2249a0e3c41311c2424c487857b111a071c24e441f8042009c07a88a70116248422992a50a26287420f80db1cca2f545b088e711d2116c472441f8eaa114c45d88b5117a22e422d8ce316c10cd619a832b0ba22d840fc43a38b2a12b219ac32b004e008420b81e701ee493a180c3011796229a180c93506560cd4180821307462322180c9210746107c0108bcb004e03d42ff8bbb100208e470886050da6386446c851305f223241808a1d121d13d65b08938883f036c2a743a38656115c2948bef181207e219ac8ad126a0cac22b8529066a2fbc0fc83b124150cd60108bcb004e03d44908019143a025419a88c901b63434038890e866b0cac10988c88657022c47741f992061dcc49c417182ce036c28984f523b5022e04581711269022e19a877b125e022c44e81c5066a0f044908605004e00842be800d011e07e41448381065603f445480df04e2384a195c33512420cac5a8891c8657068424e8d99114e2134886924883f348fc190841f177a1d14225891d114e0ffc2a3408f8ede24e2045c89d066a2484045808f07462f44453408f83f215f40f78453164a172449388e1114e1c7c0b68bcb011e0cac48e877f121d07e65e481f9113d022e19a8bc9125e22742298b2503420cd4490857d093a022c1ff92968117248428981c5214621348f3808b1225227644e88c8915f0eb486948a1a12e24e244eceb906691a1e7ad8f3f05463b5a2a7c0dd115d0cd6343854f066a24ba343c9030d0e243c2ef85cd0782114c22b8529113a2d4427190d5036e2efa44ec89d0bba22b244ec171124249fc4508391113a1424458489d913a3a5445d48b1914e11ec20788c8914311ec48b88a111861424207489b8d7a0e0244cc771127115160b18544903703345364687920605c4343879b8eea24ba343ca371251153e0b88a36883f114c22b80d315550cd622984550b1e0cd2207c1a102ce32220b8c40f02e244bc20f854f124119be38791828c133adc3438eae8a9f240c456892f0a260f0430286090a86249c8f3884d01f6153c3a98ad91192068467a454f925e150c49380ff17ba1c3c3b3869d0e8a1aec48e88d5147223240589272881f229c1d7841f12050ef62e285c112450ebe1d88bda83d70e040e5cb871f5d)) (q (ReplayFast.packedGroup 6 0xc343e0906d059e0e5e3208a5e824f00f402c8c6d002e02f405c8c5b041a049c5fd8191072e0c343e588450596010c568916b040e123c03a8c34872f02e462d825b002d0b3e1248c34824f049c08f82ca82d3012496840758c2e05a202cc0170172098462d401780b2005c62a80b904ba316a02ccc6d18d201d45af8033061a1f2c422801718aa02f405c8c5b021e2e441638c710856016203acb5f00660c343e4878d002e315405c8c5b18d2125c03a805b00b3090c61a401796be00cc05c8c5b061a1f043e5906d108a31a400b8c7500f230d41258c6d0c2e125c5e9401796be31a40898033061a1f0c3f187cb108a1f2441c878d017a0a345a78523002e31b424b80590cbe1dd418b401796be31a40898033061a1f243c685270c8a0b3c3cb8207002e30d402d8075091e124c7418c64859f2d7c6348033061a1f2440b8303017a0834293855d0aa631c416788b518ca18a4027847501a630e20b4c6410cb501e617186ca80b3044c0198617092e016432d865f0a3e01d403c85210c7618fc31e8585096a05a42a8882f09f10c3605e828d041d02f61cb830d0dee02f405c8c5b0dd216bc3b3855f0aa61f6c12e8738872f0c3437b80bd0172316c2d885af0aa6110c21e8c6107ce1d9c8398c5d0eb614ac296839907620d1462c83c310f50c3605e80b918b618742d785b10172316c63c839706960fa462e80bd0a5614a4293855d0abe154c3748c690db61b5c6368381055e2e4413c8c65094e124418688870d7643743de82430ca5221e2a58b1b15ce0fbc56446e98aa6176230ec44317f50e5e1c08a5d18b90c360978bfa817b315462e82a3070102e610680bd186a081c62e888718aa10cc15180b90c9618743e387c30ff21f8c1cb830d0dd22f041748c7514de1e5e29585290c4a4752374cc5d18aa10cc29386e906ce09341c98b5f030606145f08bfb03760b2c4cd439797f631543cb8bc100d2317421983968f2f041c1268b5e872f192c11c824d06ce2d7c1c9810d030a0e5c5c8461d910e315462e82a3041e08443cb861d18e102e64438c5518ba0a8c10680b914df0b341c040b98f2e02e45fd47978a4e010401c8c6504f22e4205cc0bd186a29bc5af8063110e315462e82a318da185c10887c90f2e081c29485270a5a29fc02492d104f200ac63484c31722025c08880b894ff29bc5af888718aa31741518c6d041a319453f82cb070129fe05e8c3500c6221c62a8c5d0546185c10887c70ff2010c09581bb17c229fc2478095030609d253fc88718aa3174151861704221f2440b80bd186a081c295852917c61df463a8c790ca2475a537c88707120834037826c910f221c63a8c5d0dae2974495c31d0701221e05e8c35048a091c5af8c6d0066185c31d8a7e8c43125c634405980b2041c03a439783762f82198c2cf070109d639a8439072d02f6198852704ea1f243c680bd0c461874310861718ca31c463c8c6d04f24a845c88b5f0072016c58c807500e6123c0c283cb17c102f619880bd110e04a45fd488784ea29bc1b48c590a560d9c296834518ba0f043e38807110d02f613a8a6f06d2316429583670a5a0d1462e83c10f8e201c05e888798aa10cc15183f4817b221c13a80bd18ca01045554887978201744438b9116be24ac0848c68925724ac57e4a6f98ba2fec4438b9104ea1f1c3fc87c120da10d41c981bb17c229bc0c28b5f15a22f0402e911b044e31b4170825f18a9221e13a87c70ff231745898c79110e0d9c21a87310729221e443833104ea1f0483687c718ba0834296852b055e2b6462c83450782201c5a94b13841a0cc413a87c120da221c62e82af15b231640588b1296a710d41fa4b138b620d440e04ad986d22b645f080b10b62149c0df815716260b2c62a843313352c4e0948bc100ba097c88d8c6c95b302c42d89206910f09d405e8c6500821f243c6833116be016c58c807516be124c63440bd8f9621143e4878d0f2e0cc42938ad9172200e44438c5d055e2c4c5af805b163201d42478471098602f2589c527254231b43208b13163f123c32d4b138b5a149c5894b1982022c62443c3310092014c5af8be100b606144958887163304345e08bfb02523152589c15b08e12b663e588450f921e34293804f15b231b49508e8316be123c019805b09ea2bf62f08be095b3149c02786410cb619642478733235a31e213acad90a4e09d2198c52706621f3c3e18afd04eb188c30e8c6518e209e45c88275055e317257ec3310f9e1f0c56cc215007a00e45f08b910bc306ec5fd433198c20dac293833120fa1f0456c911b045a31b42f08215008200cc63292a116bd2b66293800100b608548c48b5f0c4631b49508c6486633174630836b0abe0e242b08225070a16c42d7852b0a5a0f9c1a28c5907860cbc198800924a52b4602185290a5a027c5684aab84be31b430b864114ff46243e588451ab129be1c4858c94db2974616829f182d2976158829718e1281e5f3818516d525ee2a98cec925700cc0c28b550429202e32192c10d9b202c366492391961e22490c4ef25821f543ce80e292330a446fc4917922e24646dd829f1ba9246615a82a11e71245e6ef8f43053a3e52489c913054a0ab41498eda9227244c6d7828f1b95244e14a82a71b41153e31d8033092e153a485c3a515e902ee42f886120da1bf488d80010175) (q (ReplayFast.packedGroup 6 0x2b40df49e18cce1832477c5c111dd27164e28eef1e9a0a3c7c049c5938a3cdc1518ed0938b0a5c1488ee093771b8c32286e693631154280808480f7172403d499ba452266c6fe82931ec5266e15482911b9d248e333882089a316cc26849199232321c5cb829d18ad246648c8c5f05522e4a48cc29305222e7a48bc9171246266c14989189337248c7af82a91b95248e15582ad052a3702489c2e11e2d242631586310dcd241e1bf8eb4913b244c44e48cb95c609c4546489d913a232c1598a609197368c14d8dba9177059c73146ff88b6145460946f5809e3a0a304c3030226041c29a45c786b622cc0de801d0b8d0f360779016878b18241e686ff078a3a2a1dcc33f0de9064e1dc9277032522764898eeb1e860a646ef4413850e169414281b30b71100620088bb113a10342098a00913b2a444fc48879eaa1cbc7a84885a46244ea43fc55f0d2a42aa43dd183064e3a7c3a0486f97863534900480d8286227224dc583101a1ec48ba849a90db186c01d845e902302a407b48078db212ba3fcca73081628423fbc25120ae094c25747f585320a7461147f385de1f2601791bc88d7048c44443118b1611d213ec295020e0b6c13e846b06211eb62d991e320e51e5e61292210ae615e44f04789881a27c23becd670eb2358a37fc3cd1d590f8e1f18d36870b08cc1c246a986460e0231ec05d0c820b848d4462185da0bd4797461d9e360bec7cb4619859617a691583808bc30b3422283808b0b12dc8ab910887870f0c4848cee859f0b8c1674529855a3332290c52119e1148e5f88cfd0a62339a290ccfd0e6632f2199c2e30665147e15f838089f31d8467b44f58b5a149c272894888c3082429585290d2218c4306443d87121cd464944338a5614a48ef43f78a4e15742a992d1203a012425743c3898e241a1c9c37320cd0cce1b482cf8c8608a20a4c223070101663b08b6a802f005c2f083c2802f0f0c62e805918aa005c60b85b10b5e149c5f08149059e10cc1f983ef18b60d1c1aa83e918f21d8463882c904f229042988c64859f05241998be10786317402c8c55002e305c2d885af0a4e086452382ab07e231c413c8c65059e0d1c1aa83e918f214c456042cf98ba05241998017182e086452383f117c216c42d785610aa6316c1678c6d04b22d7c0cc818508c20e4c4d842cf8786149c02c8c5518ba0ccc00b8c170432291c1558c7104f231941028615059e2b4411f8bc1186a19041cb87d7108a2c7c02c8c55002e305c10283c315a22f0411f8c35072e1f3c408852718ba0ccc10c8a47055631c413c8c6507ee124463443f78786149c02c8c5518ba0ccc00b8c170432291c1558c7104f231940a483f117c216c42d78abb0efa0e4e1f4834f18f10b3e32a8c5b17c215842a98b5f0332049c0c28621137505261998c5d00b2315400b8c17029231c415582cf17c20524638805918aa31741558017182e0d1c62c835518f20e041e18017087a305a0a4cbe10786005c60b852704f231940a4834706aa31643d68c788293005c60b833318ba016462a855f0ac2316c2198393069e31640a48259047e31b461a838306d22a6c3878735153105265f08017182e0e4c1a78c5902760ccc1e18c5d00b2315462d84330a4e09e4632803f0ac2154c5af8199030a271c3878149138a1e9439a88cb18da090461a439398ba016462a8c5b08660f0c293827918ca0ccc5f085610aa631e427c85310c3e27041fb819886672f8400b8c170b5e149c2b08553084e0eb462d8333069e31e427a84f907263194298861f07ee06643b389dc87ef0f0c02c8c55002e305c1028ad104b208fc5e08c6d186a1ccc1cb887f0dfd0e4e00b8c17069e31e41e18c5d00b2315429585270a5a252413c84c318e20aac30c86a910da21bc3fb880707ee0f041a28367072513e663c8c5b0786016462a8017182e08142d785270abe154c0c28b5f17f62b440958bc109f2319413c92a10ed631b439f8c690e66042c4c344f998f2016462a8017182e08141e1818516be2b445e08bfb0256149c298897f021631a227acc7908c31d6c62e433397c2316419983ad18b6109c1e1805918aa005c60b8205030a2d7c568823f04b22f0461a8c6d06d20e5c3e987f90e6a0e52199cbe118b204ec1d68c5b084e118461a836907261fcc3fa906d20fa1e9c19990f90bd20004116446198b22f841d68c5b00b2315400b8c17047e09045af8c6d006243e43c287fb04e910f629387ad18ca034c4a443c380b2315462e8b910552005c60b830d84320e02167cc5b08660864523419b8ac2154c0cc81bb0335049e2ae8553095d02f605880b880b301645af8017182e02f41ac8be1006208ec1278253186a316c636805b0c82049c632849509ea1e24836822d06d20d3c62c412780b6005c60b835917c200c42939057091e0d3c27a892318b102f602c8017182e149c2ae855318f202f411d824f04a630d462d8c6d0c261ccc09384af20ad049e636864116be016c00b8c1718ca125432e885f20da08b41b4834d18b102f600b8c17017a093c62d40bd80b22d7c5f08031002e305c29381850476094c61a8c6d00b61904309873308c2319482b848f110902e62d881c080b3005c1288c16802f02e462d801704b601645f080bd041a17841654059802e02e462d825b0172316c00b8127178200f402c8c6d18aa) (ReplayFast.packedGroup 6 0x2fe42f085ff0146113422381bb11560d6a6d6cdad1abe042c68b4cb584ca194465a4e8b8bb606ec8034bf98fb617842ff8e891d161b9c219c5df0b9a028c34b820904c219c41258433205649fc86a85d90e3640e43cd81b70376155c2ad86ed02822fe42dc806d115200ac06789f89d1717fc3ed8e890bc21b9c1a0c5df01461a5c104864504c219c4125927f21aa17640dd85570ab2156c3cd860d07720d8c1a092c9051201b49264e89a02617742ef8e8918f331e41364e89a05643540dd91929d0f223c1c14beb97d62bd2740ca37125d39e6896910a9ccf139c732c54320ad398e1c08e19060e3aaa728c153146138ae0a9876f145d2b9e1d68e9685d3152c57340bd817a2e72170c2e91e5e0b8472e4e179a12044400549179c2e34240818d1685a30b4448b4e199f6a262270bc107021a362270ac76d06b22692709c7410aae194a708c7351f79377e0eb81fa97cf473c3dac7b5224d2efe6698cc50a622f9a4c1c04d013e086406a496b92d6261c3ba898292d71dc45df496792d625a43b7896695b301a422681e701e509f66a98e4f1f7a09f47a642dd95b20b7416d8e5c9bb32514109898498930a340ce48b59f9222d475f445f8c46010422f8c4900e9373e9608e5485d30b8c1748e288323064475f4dcb81a60e0248dcfd912363f726dcc48f08e5220e247849311063f4a6d7c4c51f1d36b608981071cad1b3632186cd0d95368e0db85b89b4308248118bec9b33061487c4d8f90421da26c1c0a30339359e73b81bb1d7d106620c84469ab31a5c6a6c2b923f134de0eb88b08f8743044a440018c2e190403a885f10c241b43e1822b00023fda256c4c5095934768c28a02986f30dc921865a9a1b0adc054819c99ff0adc18d4cf78076412c22f40b78922131c30a80b6984f18442658c2699df18bc8c04ced86d6446a062c3d308460e6c10c80c522912e3e30b8b8e99c333845964ce3808607024b2d06d209d24fe14680d48fc324fc3f080d901be259249fc93f141603744f64ce1967e116c58e4cc180864542529cadb14a62a12649caf5080a2b4a646c37f1d7d322625c828698f737a477782991e9928f675f8a3d1cf931e60218cb884e717d41394c759e0237ec14c8f6098e303648d14c6d9f020a9477743858e520e12634cec105de3a3a632c34f159131867ae8fc705d63caa076c08501da26c262fcd490202390262ed2811bed316e0098c5a83ff07fc3eb4c5b8976056a5c8cb91070120c641887ba98b31afc8be48b98b7a41a2436c4cb10d90ee63a783b8916b049445c4877806a22d22d3c01b10ed16862d385a0988f12dc75445498356152218cc3ad06312d56054902e893f1c8c24f407d83da01f2187c2e1061d103e286840e879f1d441e74a1b8a223a4a405c9b9080a2662277c4ef05f6202a0d9c1b3097642a2418c8310fd9278687489f301ba286a0d6c33d03591fb625a8c4688af08041c043eb87d61fb433889e088ab115422b8b5494a709c452942319f7e3d3417a8e4e82ff05fc118838298af1dcc4c549378ee624da62ac58b0e71311e2849134970f2e1c5154c43a136458261dd0b9200930d639190ab204644c22b3c567167d30ce35f8380984b15d42848ebc982f1af491f831d19a1304e2e491b689e7144c2794c09897a4a8c9184bfb8b2e49d25f7d0ab25791c86391872119852e1e3b98a30947b0acc6ce494b863a2e1a182c30506120c2c51e430592960c144ad4beb965a1dcc599481b90360e025f1c6f70712460a5f0c6f722c12f5e2ca889297ab0ea48c14bd195721dcc5594bc993d21dcc4f24bc3846609925e0c47b0a1220ac8584bbf8ee626025c8c31d17212ef64278d98977739048538f388c3b1874720463d8c2a18f252fcbbb1d6122761668a5e866322741984bbb88723a8a5cfc639171f2e3c1084b97a53617825c9cfad1e460db47db4b918d7219c4373411b80e2144408d4b4396862cfa5c3c67b043232d23d0c4830da5045e3dd87a1022d2e162d985b507c92dce2d98766924f48248aa84d08deb1b9c27086f509c9138e2d984e2924b249c492802a96df1afc8454b618d5a3a425afc6970c9e1b4a5aac50701091d963b2873a8fdb09ac3f6826696872bfc3ba8b4290f719ec43d45818a221602279c0dd09e5206640c8b551dfa0ad46d64b5585620acc6fb48199c0e3c341578fdc8603416c18044639032118a56bc6d115ad2d4e3b387da8e031c043b64b4f9e9a0bb47274afb8ace2bea548ca890eea2a3253fc92d12671dd449946878d0e29fc15182a51bf929fe9498f988d0f3c0c77682a91b610e5e3438397052e29fa1cbca911df50c561708315072d2c7e0198b1980b619049224b139a920a5c69c4afd8aae15643294ad99ec20ba47184ad19b26341c0c28dd295931d341f44aab806a34724d8c45713612a6e7c78dd9053a3cf207ec6d101f92a6639a8f4c95231a1c1488ee694ff3d6c1478f9094e729bc539829705463a22539ce7b052239e2537ce7d1d1e0a3c7514a6188aa115c27f808494bf0e04222c44514be298414882ab1db52986775829f1d99297e222922f056231ea48bc91707010ab61568a5f1ba60aac6f64a5f856a0aa47c442ad9f0237a41568fbc9407028c6bd89fd97da1da23c4cfcd13fa1e245014a5d84aa1132523c0a30511290627f89f98636169428049f1850e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38436c8b0c8d3f0ed43ed42f181c21b646ac831d06520e041b882f1048a194411c87db148a47cc2c5869e8e0329ac3958bfe8d27184430b8efe876734747ee42f1863a0e046ac8813149e0ca486e837121c6038436c87db17d61e2c178804304b6035480d873b013e33dc53e82ed175e3d7c2628a79217618cc43f909085e31e2c3ed8381149e08ac04f8ec301aa13f4025804f1a8e210a115c81319ee48e453e82ed0c2e34ec0848497163d075630b872b173e426a070cbb90eda46143b4869301c2081431a8e151d260b0c02683b321c60d641a780d50476093c1938b41110a06f404f88f50c9a0714729841d084207541c141c5838a38a41758e30838b0bdc1788f1681c30c9c07040e59a52358c14d8d3a81c3461407081eb063a49e2070c7690d261db418e832921c6437407086512461038618e832921ba438c6ac87690d261db436c80e11d861b4491840e18702204c52790dd21c61da48c2876d19ee017474288f50e161c34855870109a233e48d5863912a23ac411581c50faa1e74070809d1ebe13147ac40e181c214340724e85902633dc02e923914fa0bb417b86410c2e3d7c776841d08420d9c468911b0fae211432d842b091e450c69d4e539ca63c941768f5694fb3b4c76582ed1c41072e0288e850395293e5278fd8839729f43b4918500a20c741948381134e072c87190dd0dba248e8fb89229cb33f7c7ae82f51cb117ae77785eb1f793bb67ab8ef705363f22169c2d31b6d3a3e3108c27972e04a46134e89898e37e2742c2530db9397632086170cb249549564e179cb636241598e20961b2c343ed4daf9dee3f246c7c2b31be12c2e5858f2c9027204c7964d1d9dfa0a6c7ae469fa36a1a7a4fac8d513e933de6348e5a94fb014453e86dc99c33a8411c484390861a7a643c12903791a7e5f5869f1fba358c7e9849512d7152c58e469f94f21a7c4b54c699c420a6c7184c5f9a76359417a8d168f1729c43c58a8e92d72c3c4b54c2798d23a125cbcc27172e3cbc1758f60984f3d5c7e582ef1e492e5e17c82f31e2d2c3e22d8566961b0ed41344b0b9b6e0acc76542d39bf60bec6c441eb85a607aa548cfd91df60acc6fa44c9a41e13242628df293e738644f9851b165918863108f2f1e2e0bd47144a7d8cf621da310ca7d0c420bbc72e4a7d9ec20bec718495194ea25442898a7694f33be414d8f58949f3d6c14d8efa90ef0c9c3ed48379fb60bec72b48139d960a6c78b45e18e9247dc140405180a2118c3718769149e1b9c2ef874923ee0a0493f879a839306dc34a88aa80a31b9c23186e300a20722219c96d068326243b8898a8393404c93f85df20563e442e98f950682096482b8d491f1e21dc30d84c50926204c0e488370212147472084eb01f10d0689785e10bfe35bc0698e8908660d02531c0990202309a231c4630dcd28de2658cf692d7152c58d491580ba2ffa231c67b08c5227e4b591f3196919c67c6844705d608f478d44fb98be3752256c1091c81118e02886e3122a118c3b4881d113d118e3738c85190e293c32286710cfa3e44231825704b23a5c2268d491c32079c084810f0f3639046ea80f909f606dc0dd86cf1b4642a48b444639f2a17842ff8ee30d2e35bc747828d019e034c70c84731f1e131425684630a3614bc67049f396162c343b78b0e922b01447ca8a4f0dc61f6c3b6918513e61da431a86e70fb61d241408f9108a62d4451b8daf1229293e10282090bc127ce2f08697172d0c1613e8e1680a31b8c1828050918709ac2238ffb08990c163b4876d17720c144618e15076718d4102874906b206f41d9812113620a02461d1850bc217fc0648a02860b1da43a4876d060a41e45a88c591a3a17841028635050244a2182c76d0e1e0c1470a85fe860b0c143b4889f8d2646145cb876d0c6a1d2444f86e68a8f293c5318a7914fa27cc2a38956913f081412b828111861132182c7690d2646145cb876d060a404c2ee83550eda18d410287690e92086487191431b1e0a048b343058eda1da43499185172e18d48c58205113e363c32886d104320c1247aca9114e10c16761830505b629c244fca3711b223d4184889e9dd71914326915e9db703241c04ecd9eb60b5c7944ec1851a0a1275ec205036e1cec3a0863510fe08648714eb79fae3ca47e78eb58c2a2ffa758c1fb19193abe544815313ed3ab6182896d114e29c257dc59521ee095475042e985d2116c57d4ea99fa239548318f2698af25b462b898480a33a4402843b187623a5a74fd0ab0c1a1ce4295925e9d3725b457d82e90a2e478221dc5d108753a660fc892e9d270af46b74e918cf61b9a731c64d0da525ae63c90eb1969014602886e312d60b448848bf98d2e26ec369496b80a21b8c4b5877b01a6032c731496b8fb6404c4dd902b0dea259e25b84b90da5244e4b5896691574a546d142db85b638c416b8e2880a3014457388ab00a222bc70c8eab060e0c3216dc2db122509f6089810d1be9014645586e300a20b4413e86e6939b08648a8427d8fb6177c12c8257130609f46d6843912d90146028821924f10316964869709a62732028c7db0dce177c8c581ab0382014493481e90d2e173410286450c56096412085d90f3642a481185570ab640f445485a113f201b4062802b027e2e12455c6e317f20eb44554e8f8146032414348ab8dc6) (ReplayFast.packedGroup 6 0x245c5d98620922f297448b862095570b6c3c547018e02070a53ecf8f098e3e4253cc67b0c41297652e8e8f0f152976310808f04a6093c8b6492782562972310c927103a1882525cd951be614c46fe46218c42292c3724a6b82060a4c7184a4b94961884028808f0c6208143338259060a29844a88e18860b0c146a48dd5021e3e42525c6210dca249c3108051011e0eb4223844d059201343338a61140e23dc04f81d701aa13746034a078c6208144a8c6ab1109249e310808f00a21f6c74086ab0c62081442c86e4924701348cb470b83ce070a310c3271d1e23d2047c621122e023c38581f30c423a9438548f785b63aaa444c1210c32032453783808e17023c310861900a21f6c35e83810e160484537470b85b623d2047c6211112023c33d83bb04c9023e0288621111223dc30c8eab05b62e5c385808f087e3ae4458826291ef186435d86bd11ee0e0486e90e3002611dc425915112464b2a444c62111121f6c48bc67b0dc92226310861900a21aec35e86b511120e0486e837121c6004c04f84771096454416d87631246208447a911304ce1c8c8838094922b07bc04a48f7a436010c46dc3ad04c52226310861900a21aec35586bd0d6a486c86e90e30086099c42cc667110906662b081988feb005c3fa8b9c8c43188461383270c42216461388f490ff292c90d4621864e188447a862110b3435c3c5484b98463214147801690273bf46fb82991eb91e8677b8f57053237c2385cf1b1e720bbc7cb4701838206940fd46938f26196233ac1210ce90b7616e8bba8ceb01a40eb9098806b00d40178df28ce7216420a92788c7b39047c98f8101b21cd451746079a9239047c08f8f1f261cd455544ad9b5a12b46a4446388c61c02302c7db24ba25aa2f7d0eb0c0a08e227dc91709f517ae6fb8d89250218f2256c4ad1f21171e24a85ef11f107467ad81d11be911fe42f836920da446a233cfc902523afa231c4631bea040472b4463821e04246c442db85b639aa215d1730ed110266908d9d021e3aea1b6c58b0b2a415a17ec59524ba41c43d0420da18e171a0e2cc3f19620da4650419d940e32c2070cf4d1f7a0a6c777406b8382169c2d8819c80a3118c19380e108c601ac02882531c2a13942da81c106b20d4c39d87da81c3118c028806b03d6139418e85a480d7118c193805108c629ac36c913f01c201ac1038651048a083412182f70fb501ae070846314d61b640e2806b0fb6093c12882f7a04e351a035c05101a60e042318a6b1ab21b640e280e1227e032c3ed859500d6096c0499091204e3ac42b291d3034a21fc115c58d037630020e2c0e1091e01442318a6b227e356436c80d30702030c0689085210e1db45dc874b038a0814127825106b20d3c91886730c72193c32688f5100e3a1c2ad841d02823184015805706da08ac17e82f71fb2184432d436d9e463c5c792843104e22b1a17ec22b05ee10ac708865e85ef217c433906d0f1a446c5c9836b109639d2115cd3b05d6356a0e2c05101c2118c53590850b661384233874b17721db4843848f227e356436c80d30702032c40981c523e61074776806b04b642442f5867506d610c446d406b8b2a1cac5278d4705ee11fc0358888838b034c1c088130766190434980cb0cb6219c41c885f20da293c3a5913f0186130c47a822b04b617ac39a81c5220a13ac268851d126623da0e2c81319ee071402e841d06ce446a115c8130766190448a826904561fac865834b02523bb4175836d1e910386028846314d644fc6ac86d901a60e0406180e1040e08ec3288245149e0ecc48a849712d60836842874b124e1b4a070c46300a229ac36c80e1049e094444c8205041a44fc2318d59018603443ed878b12d61cec31a8359211a0bf41a7847509c216cc2da83e910fe3a1c20e8c6103963f3c24a8d2a83971c2c0e540e188c629ac6ac805101a60e0436c83b3149e44fc06180cb01a225443ed878b12d6125c248891501c2096c26d873b235a0f2c31985391d42291453c9027038a1404211841d0da60694303840894f345ac60590da94d729ac33e86dc94d729ac36e44098e8210242b28c348813157c8af41f1881207c43ba8771163529ae33d87db12a32264028491596da2dac0ce80e490873c0414d8f60906f3f5479382fb1ca91c066af8d09020a345a264c8371e5111ae034846a81c329e47e9405180a20c9c07042f18e161322070c2f100a208ec07044c99fa2072e24b8d5c81c31c0417880510396038436c8251049e0c741c084c91fae002c7ec8f291f72016c30886410e6a196442f906d045a1f6c1b49183069e379a264c24f04a2038436c87db204e351c82d8beb09923f4c2648e88838b0714729470b8922124c6b0470185e2014411d82f100a20b0c1c0804d0396356410280e10db20944127832921c60dc406a901b013e1f6c8c190270c6a0d646a38007069e423482d8beb0f163a6c3808c8d1d7a21fc2ad859907062f441c58bc88e032d3c79142f180a20c9c17842f790260ecc3498cf704562452178c0510396038417881eb05ee194434b86d90fb61b4c18e8243204e27e217bc1cb00a20bc40f5869701c21b64385831d0652096c1c0831b050e20645858e170036004c349864100ba1c0417b87db1b5e1cac813865913f2217c836911b06ce1b4c211864d11a21e7684880948e17)) (q (ReplayFast.packedGroup 6 0xa340438427011e1b5436b828505b638640b8813101222ff40fe82bf11ed07f63ca83171d521f9482181fd1d963bf418a8e2085b7132458f85ea850b014405586bd011e1b5c16088f6839722dc07940ab810e014404786d7075a3a5c05541719baa36dc42c8df681570144047868b04ce18c40b886c7010e1b5c0e583ad088e11341028381084e1b54142831b00be075c07988cf014e1e6c05585cf2546310c70c8eab060e3e4c79c8f810e6a29e48548a52850b05c40438051011e1b5c13386310396011c1d68447040a0e0436a868b13620b6c143801b050a105c17090ab0bf10b8670c8eab060e18f216dc051011e0b8436b838105b6256c169c4c914d617aa0b8c08700a2023c36b82670c62072c1d68447089a081440e81710636017c0eb88cf014e1e6c4458a49084a0cfc564417180a2099c170808f0d1605c429d828482e3014404789b104ce021c40e86bb05c21b5c1d683810daa1a2c36482db060a1b444ad8eb908d244544a482d3016629d44f78a7702e22682182c79d00a10b860438051011e1b5c13381cb075a1b5449382e1013e230a170c051011e1a2c133863105c21b1c26f80870dae072c02383ad0fba249c2268205084e1b544d882db1d720c143958c4321561b4457d85f900ae3abc75b895312aa143c4a7430580a2023c36b87dd05b63aac170c051010e023c36b82670c62072c02383ad088e1f7449383ff089a081436a868b0d76179c86b921b06e2438c16d80a5014222140f3846903de0254368864f04f2129c2a9855512f61e0c3a285471511099e0438051011e1b5c36a92ca8397021c028808f0daa1b5c8f641b39eba0a4c6fb40fd9e3637547c987c91a91021e028808f0daa1b5c0d982e10d7a1ae435f87db1d321e2c5f581cb010e081416482bf0e4209548488741255625ac2c58837161e3c9c16b8f58810f06cc028808f05c2072c02f86bd0fb61cac35f8beb0b423a6435c828d0daa1b5c3458265077e099c1658ff901521c841828087012249642468bfd12d614b422f8b0f0b161c0c21d80fd0c19117e6f98f271df239747e8430580be2fac3c58e990fb6014440892a30c1a1c0c0b4883718ae0c245eb8e9a84cf017c02886bf0b421af43c58e990fb61ae436a86d70d16027c458811f0bda010c07b81a5012a4a8c2ca889304f2300c74f860b0ea64ae40eb8ea318ae0c2447f41cb8d7a1afc5f5878b0fb61b5436b868b05fa25ac133826b05920afc82d83a9060a20dc62b81371476318426381cb05b23d6a170c1b300a2023c36a86d70d160c6c170805f08be0814318804704aa27ac3ed8e990d8e45845f783590b3216548b5811f098127ae028808f0dae1b540d9831b05c2117c102805f07021aec86b890b1d0223d42f38915062604946374915816649022f3c11f1245117e1c086191dd20e5c04f811f0086035475684c309be3c6c7718f8f0922117a170c08f00a21b5436b89eb00a2023c0d985e70dae1b54170826a91af36dc16b8dc085c301443ed82e112460d541a9812117161d9a2f3c6d70bcd20de53e8dd4898f3f146f884c71f851e763188205110906ce028808f0dae06cc3ce86bd057e2aaa3cec051036618c4102808f13621b5436b868b0f3a1f6c363878b05b61f74143801b076a4584135835909811e7602881b3011e1b5c86b88f505b61f74434853b8e9a1d9c1ac926a8367014404789b10daa1b5c132879d0d3d01ae14380130b4a0824035913902b606cc1e5853b19311c0e2c587030e711e7602886bd0702023c36a86d704ce0994345879d0d7a0e0435a861905b611dc42588f511ae0efc855883700861af435d91432436441c05280a10ec616e246dc90b07020c4c52e80b3099313246c44837825629ba3cec7dd0fa117ae72081051f2113266ea810b1be90b861aa835319d1023e170808f0dc90b4e6ea8db70bd637ca047c32900a22984047904505a6094431882e10d220824193824f1a9a118c18990ab1c26310a169c2e105a61b92187c01b21650b4e194805114c2023c16986bb0d7e1adc170869104120c9c3ed818f2156006c00991ab161a096c3ce42d385c21b941878051011e1a4415d90450d8e18bc1938beb1a9a1e2c16984c9098e20da187c30f05c21b9242cc3151b111f465b182a50c43188435e88688c431d340d5903a861f014404790d7208a1af434883270652353447a818f10d20c4c16984c9015a1d340828bcf179a40ea170c08f05c20c3c310805104b20afc34886bb0fba09f433d8e19119a04c2310c051011e0b843488625057e1b1c530820910b10c4e4b689890eea2612187c25305c3188421388db011e014436d8915051a0b0435e86bf253219ec130867d16aa0c3c4f980ff0f2a0b8418987e520861f4455681fd1d963c049608e20955b3c9c6e78fd48f2b3b8c53e8e411f1e00e40fe8795155927ce70c89f3163f04440818e5693e729f44f98f90861f37546fd8db7061e362248ac0510db6188446d808f04c219f474b80510d221b6c1438013003624542264b0b882a0a12310c67b0c41297605190ce854b308c64282a51739236e33d862100a21b6c46d427d94ba2c2c7c8827d1abd2c2e08781111a9129e67158e5094bb375413e8d088c430144312808f0cce08243ed80511d021a4444245f98bf21e0404a408f8c42023c53c82510dc9245e1b483948c43) (ReplayFast.packedGroup 6 0x47e84c83ad0832459205bc063010e014404b8619016b40cc03482e9075a294204bc035010e018c0288241047a025c04f80b512462b643ed40b582421b9422686510fb61a2c740879c812f02d404b803504fa386205ac097006a07f43ed4097810e09043728063010e014401a80b50d5618c47408097206102d611e8207089a111c40e81d711e202d41198a490f7902d629d8424812f081c32891a1111620849189152806b021c03180690cf600d411f82490bde025c2ca80b5023e31e205ac051010e018c01a8249230601a404b80b50b16165433d85ef047e032410386190d22439414686bf02d202dc8b5801901423f440ea8ef8816f018c04380510c324394146820701fe049452f81311d3204ca05ac23f0d761af43b190e5206a186403590ce806b0ed401a40a185822faa01ad0d70cf6460c01a8087040e1b9438286511d323a7204bca4519c102461788090806b19ec395808700c601a4028842707761134388918304da111c0eb8675076203cc86b809713be0d642d389490dca1a2c363827d051a028418b87e50fc61e4c37e80b7006a02d46fa8df705e2197a05bcd611a12357c05b8d5c814335247c980a11f1d03262238b55089a19d430c40a1906e171a035c11f047e1862031c08700d609140358087049a1b9405081b30fb606cc4d8808700d6093411f8249196a028403180c9040e4764226841907260de470c82e105b60e0402180c1203606ec93141b380a226c4043806b049a08fc1248cb50ca21a2c03180c9040e2f5452285ef113e06cc74e861903c20d0c6f1841507b2099e0fd81be836732d487591f3113e0c3c14586188143021c03582450366032402886bb0d7a0e0413380a10626242c47a82dd0fba2452050c08700d6099c028820708aa1af435a8249047e0324223828500861f74050874d104208cc24e4285870208fc3e8861884cf014435586bd0d761ad40358087049208fc12681b30192081c3288cb513621ef441082670d7a0e0435d831311b60b4c02180a084cf14ac1c084471616186423b8cc08367021c035824d049245b2052c5f1053101ae05281b310ee06cc1938051010e091c1219027050a02943c5860500d61f7420f8c5f1cb21254133406b810e06cc1238243204e0c9c05280510c0a1e2c17b831d07020a1422a823b08c601ac3488c5f1cb20afe24b8bb480d70c9c064896d063a0e0402880870486091c388823b040e1b1c85591ab0e8224f42aa82bf04662f441c58c7b00d621aa15fc087040e310a142c1b30dae0142118c1ab07cd06ce02881b30fba08c416e80c905e908c605280c9046212b470c4231810e1944028868b040e08c20d9c0a5019213ec70c81b308aa13ec05280c9010e081c028895b0cf60b7414284fb18ad0a1634883bb0e22111c13690ab057e1d0443485a50aa6155446f41b389f602940648087040e014434586510366244c118c9b1188506ce27d80a501923864043865100a21a2c10383bb230626c484d40a5a1ae03240438051014a1f740d982470dae08ec121832711ea317c72c82850462185c0198735060a18e45ab430580a21aec35e90e30d561ad40438207110906ce0d980c921ae12b418941b380a2032405287dd010e06cc16e82f5895a256a11cc74d07d20d3c84a41b38d761af41b890e30ca21b5450384d70471029686b80c9014a0c9c2318312814b435c06484fb062613ec02886bd0192021c052895b05ba21a40c7801b03660eb429d826c85d30e848fd41b38c96092c5b440a589f6014435e83810d761ad40648087040e194436a89b110420eb4942826d0ce61f0c25586070366256c488913312e1028635e921b070202940508477109616e216fc63105921b1a16cc7112156424216bd1ab212231e2160cb0f12d50a662fd86c6850b3c0471082f51da5032619480c884cf3f5472a82f51eb107c671882991c41023e0478d088193032404381f104961b920f8c0c90dca26c433d8e9700a21894043864b0fb6021c103895100a104ce35f86bd0fb62fac3908e8d05d104c66f98ef91fa20a147c740c99362021c10380510d16194436a8267047a092409881350fba03241c0839703e60b5c160862f246e0bc40998c4303e10b06028868b05810b5e4d886510d16081c35a88848193021c1338249019204c2160c0cb0d8d099e02880870ca21a2c4d8820704ce3a5c62187da850b00e48644267810e0144103865113621ef436a8267149232d2133c6510d161e720fec087047a3a5a0e5c6bb22a105c608f910481fb0b0452e40bb834e16e2055c9c3071e2a5a053c64f094d02467eb8d5f092a3f3a047cd3b053234a2043c08f00a21b5c36a8087015602441dd821904c9024602880ab0d7a021c04786d50dae02440b880a701fe099c15f80bb04aa04dc21f80fd1d56072c78b82d91e49072e16b82df1ead03f67c98f911e72352424b867101f902ee226812504d5029e028808f0dae02ac043809102e23fe435f85a10d721af414686d50d16386413e81cb057e0954226844703ae230c755879b012e029c46b81111d99029e70c827d04aa3c6c7c98f810e6a3e446ea88cf04fa017c05381d7008e07bc8b5848f0cbe167c2128367017614645a441cb812201440478087015605c436b86bd1c3209f402f82cb259202a40e541718daa1b5c16492ca8123014405586bf0d7a))) (q (q (ReplayFast.packedGroup 6 0xba6154829d1cde14c479e42d785ae0a8c1588ea685af39ec1558e7e85ab0a7479d42cd8b4a0f744bd42cb92be2e0422242658152169481485b8803b007418f8ae68317079c226401d803a0c8435e82190315088e7d3872f1f1507967c087351f25062e0c5801d19a21da20c5d21d0039058630d8a36828f208435940c1a16a42f200ec0c10039051695891ce803b00740ee8161028a051c51688c5118e062a0a3c14502c200740ee8147144e22fc460818b98e609920a3c01d028a077401a846b0eb6424c1118a111432118c2a18a24828b058400e83ad051a109c01a814506420ba422681ef03ca424c111814709ae1dda0a3c1dd13d215fc0a3857f031625bc4ba80fb0a2a16f48df41e5968e261c54589e70832054c2bf88b9165d05160f281450306099600e909306421c941d6867b22c2086452a831904ca0b5c3829047003208cc661422386420ba484980d30d7e0b4416a84d31ccd05160a283ad1cda07bc4f2414583ca00d43af83ad003a05141909093250e39b417483ff044623b41658b5901f621342a183f5222d0b2e5328ad301b22f9a111c95b12e2258c44085150a1e25dc626897c828b079401a875f075a00740ee8321212639b417481ef127a05148f289ce83cb05845a4801d21b207bc2bc8161084e47142bf8e191d5610640a9848c819f033c0dd92cc82c300740ee872b02c213c486c8161001a2d2a0b0c01d03ba1dbc51580350eae1dbc1d6801d0e5615e470c92331d56228466c892d064206841d384470f6e088c3ff8661043210440b081630b3a0d6c384832d06e60f44132826f0cce330c16641618ede1cac2a38b3e828f2ccc54788b915c9051649e81611331007600e80c183ee436200ec0c10bce0072007c147028a003a00ec3ad250e0c844a5867b0432152437881e5003a0b2c187914b10fa4522208c0d30d7e3d2a1fac5190a361194588401d803a005404a8a508317250c2088b5912c1047e8c186f708c503060c58bf7023e062c2f383ad07ea03042129286818324a40b183ad0b1a06ac2378d8b21fa030444a870906424a1c10c9149067a0f4c01582cd03ca199c66143f5823e179c70c90d913ce15fc1fa422581a617ac94f411f83162fdc2f383ad08ba38644f28ab30642111c1ff811f0f7215dc515411f8f621fc460f811f00de0894629457798423aaa22ec3ad0bda39b20c5c5e7075a1e5c70c8e6d03162d241fac1e7084e0efc23581531662247c641418b875a39b40f383211c32179c2f683f515663864755818b028648121fac3ad250e39b40f385ed13ca28ac59f80350f2e109c3ad8ab3071e05ac3af88550286172c2929213051a3aac2128c210782362c3db87b907ea2cb433088470aa2201437c857708ba1cdc3c9863f0cb517b6006846a8a8f151c73945eb8d7e46c22f3c32103de3a92165cc790595121604184848b170d9409f835c8823258420889588af30c8417445498e461654334454782862fca27dc5af1042193c21d44f188d628a226bc89710060ff2266c9b7001a263a264c75d1afd131e80986bf0dea1b8c4dd8966898315e429b418b9452278c6109009031512ee4fb922513fd123645c8b3088cb2dbc232446b945e1dbc5184463a4324064477415d901e05743ed445f8606400222ac0dd2001107e10590de8833174c204d23315c50efe55c876f156d088e2f982230d722dda170c51905c107f628681fc815726ac05543b1897632221d5d21d182d0c5e2af831686470c8c52b411f871e047a05dc52d01750e863088bd28727032c884438d89be33ba1c2c55f18690de61da894a863b0eec43d43178aa6457a185c2a109e10bde33f82f6860b0dfc76342f5941e003458342f38ca21b92178c30b07190b862de80b3200102fe0d080bf19590b7612d874085b7419447742d38ee2285a160cbc110490afe8e08d1b0e750a6668d901d0dcd0a1625a847b0a12210441284cc849700c46cc40b78aea02da0fec0db215a1e7c0fe423d905634d20fec0b321e90786392817507560e0a0eac9e70ee227a20e9c6550db906ce8b7912082670194807413184aa08fc1c1411f8e3e1c52064c5fb0bfa1d4a05bc5c11cd102d608581111a05025e0878d86810f07a4891907280d72c8428b8b3080c72c8459c8511131101464b48ae90a2e2bc201ac087006a091405a80970fb600d418e8381010e090c02880b5012e01ac0319045048e1c4481382f7019202dc4b540c98dae11ac64b914d0d8d02de04782bf102502d602886bd070200d436b8a610d761ad43558087040e025c0358063208a01a4121832921ae23d44858313016602d4235809f213213440d2887f0252074c05b8767070a48c205bc08700c601a401a832900a2411403586d70d7a0e04103809721ae23d418986bb121602cc05a9099034a298435a846b09a2027c43f812907ce03540258015048622ca05acc750812370409482f30f41025e193803480d7021c11d8035810e018c0288035012e08fc12480c9026201ac08f4097806a021c0318051012e02d405b8131023f1f6c03486192132174404f86bd24360e04025884b034a06f433a88f5062615244538f391f1a09c456390b70eea232a05bc0b5012e021c0318069023e02da05ac097006a018c0438051016a04c444486188263439435e87da816b02d430c8121089a092c1d091a10dc9) (ReplayFast.packedGroup 6 0x2a343b88a8e88cb0c241d285350ee22c84517806b00e2119229aca3116462d1406c9136818b176428285570da2031443b808a812f14d404b48c5a296338c04a48c382be054401548c1896e1adc2cf48bf82a2057c01348b7885a3e42456c487114f199c8b84505a25a1412450c09f00d200aa304c05b0f9a01e205ac0b50c12002a1ceccf319e216e20ccc553033102d630480b4828f19140a34219866e08620d9c337073a0d6a099c13303660252099c05f02650ea61d48bc28ea71bcc3a9440d881a2b1a353c10b020a341a29ac1090d4d025e29a8113012d227e0168404912f3d94730861a912b174452141379db61aa409b407b8ae601ec5de4141828200aa449c74d04611a9e30485350202376a298c6a70a623e841488f688a630aac29846a79f923d5c14a8f8c8c373e7478f82eb1e7d179e30d86a6835b06b40bc841c897317ec25c85e6911f199c8b3488d9f1a37c41498f568e0706ac2cf428d851a1c0a445c28d148d0e061468d82843308641c04445851a1112010c28d004109ce146827284cb0a3413242cd851a0b32067c0cf070122266d38380844b08941c044c7898e0e0200ec01d0701029614680a4910b0a348bd432386460e021b8c28d06e1072e14681ca8c430a34310487f851a2c2a339c28d0ce521f614689f087630a341d846c3851a1b0a1bcc37907010eae1d58380831f0a340c7487ba48e0e0243bc28d13f121be1468a0290d70a345204869a1fa0e02209c28d0825216e146919090b30a345c047798ef20e0231fc63f0701212e14690e48f570a343d5484798b20e02420c28d17d920de14689a6904b31341c04821851a30522d2c28d0b49204e14690dc819b03341c04811a47e0e02407cbe90701200646983808fff0a3481d47f9851a21a23f8c28d19b51f9663183808fc70a3493c47d1a53e0e0218dc28d06351ef61468a328f670a34930479d851a450a3cdc28d10b51e5614688cc8eef0a346b7476f851a41023b2c28d20510b2616483808437086c1c042bd857a0e02161c2c307010b1e1638380856f0adc1c042bb85760e0215cc2b907010a0e14682828d5f1abc1c046c7851a1b1a144c28d05110a1e14682868d731ae41c040c7818e0e0200cc01907011d7e25985b321cd1c3638692a522aa21ba1dbc20b040a055c1db835a8eaf0a7c7c441ed80e234e203ec1ed25760edc03e40d381a60e0239ec6690e7d0a3e00b873d05220a3c611473d990a0a5c60e47379c161cbc7034721968e0fc456d4457803a115a38fc01d03e627c238ac7091ba20a446de470985520a7479a44cd899a26d237fc6ff0df31be415482911a091bfe38482a9053a1bfa384cad1052236fc0c28d908e073ff44fe46ff9e6e061473746fd9bba0a747a046f99a0e0a7469c46c59f7a1ccc7ee4531853e3cea18cc3190d8a3e9218cc29105563dca174c99b05d2310452582931ce214c47ac42e985d20c6446e46f19fde3d9c14f8fc68d8b0a7c7a0421984320e6c1ad42d785ae3afc73e82a71d45051e34b84d6803300640a344fb803213ea2f0c0190bc10b6600c82d88d8700646d046bf80323a1a21dc01908751af600c8bee8d67006462143eb80320faa351c01918110e1600c8384863b006418e44d18032134233fc01916c119de00c87648ce300644424669803242aa0c9c019032518fe00c8cc28c7b00643de460d8032496224fc019093d182e00c8e9c81cf00640734607803248c20bbc01902ed01f600c807c81d3006407446058032311a2f8c0192151167e00c859e8bdf006463745ed8032331a09ec019027917ae00c8c2e8bd30064447428180320a022f3c01922c506c600c81b08b9f006433b459d8032467a2bfc019104115e600c909a829f00640a74165803205922bbc01911150df600c837c858b006416245498032406a2a3c0192045143e00c902489e3006436144d780321832015c019005512362468f0d052e3dca246c2b1053e3b620fcca9103f20ac415a8daa88a70a4469243bf877e2aca165c01d05960e02222ca3303d5102e4bd873c877b1fe4576431f99be278a0fccf0b055e38120cac31f147905167a08dc905523d7208bc209040a3fe42f440fb8e9a4b3a076cc670701035606d811719e902160b391cf028a1ee421c90f2804f006410491fc80431d344d34019804e008400c808501aa228449840d580421dbc49a4085803200844508928805306940f481be80330064013d0d50bbe07a43cd401980320084740401996a20064013801d103a0354939879a804344bc0148021103a240a014ca1d121e109c042802111b203b450e85cf08a600a445688c910022f2c0f68b250816108c3518ec48053008446c89b101ae03b449788c91796102c8e7891d01f60ef428a91a680430084897892e80431114010875503f1008649c848d0ba62874222819508a60064014802700424a94492890f123a1bfc0a1920301aa1c02246c08508a6482449c446581b2051222ec4911ad9111619390d7010a173c0138021136203cc0d288b7111910de21b8034832b06543cd44199e763c741768e4288232b0455d845b157910165328a0508162b1a1fac405080627da1eeccc90f65034e06986c487a308cc7d943a7853e386a190c3211b020ad4711432185620abc6c6431f863e0ac41578d9e863f365c15a8e7e86330a446c885311b89)) (q (ReplayFast.packedGroup 6 0x1f0c33884a7012a223a1bac6d510260dc42a9855d0a560fdc14784a70aee013404a83dc8393005400e862d06021d8c1938e97089a204c0e487070aed0056180801d064e3a5c35588130c0e0c0419384470fba007422681e7036e3a5c409876321a6235c2b2923d009a010c00a86ab11560dc40dd81ef090e0dd420a8a5086eb17f438790c106b622cc1bb837306ea194c2e7859a8acb1aac316856308ee0d3c2b2867091af1574295828f0c7a0d3c2b2c8a715921092180c62d003a1b1c2b28d230d161a3434788d7174e06dc4bd8a7b0601235e29380051b462e9a2b2c68d0d1e23542b28da30d3515962aa856516b923562a9855f16b9234e15482911b8523366078bf5056230121beca4906f91df63be8de891973c146ff82af1f9116fe2df88d5128523267de82a11bd1231e6be8d61053e350a460c37f1a3122de0df926903520a0a2edc5610aba14b42ed48ad8aae156c03646a78d4e3bb21d3cc6b18d20ac41d348a9949e22a414f82b11dad22a67b882971e152286692829f1a590e9e1d38c6a90ff381414e8f708fdb300400e41f183e21fb2435c29717e920fe41f8dc9056a3dca41fc29f053a381a418ced11b7e0abc7a648299eee3f8c14b8f10903f3c4c70582af1fc9206e6668bb1055e30b2400cc71143e03744fb47ed9b0a360414b8d888e5b169446f86f4891b31dc14f82b11dbd0ece24683b28933126470487311bd512663978dee8397126439681ca8fcb09cc66a47e19b7e374c1488de88f7b25ec2ec41e583ca1ee63dc82a9053a1bf439a8f3683cb079462e829315323d723dcc7b91ba60a446df47b98f061cd43d5c2911bb91e0e39a8dc88efb36fc14b8da48e7b3f847dd872f1f811bd62d288371aa20a0a143c691050d0c861908e168de3008c00a893e8d870a8c76a46a78d4e0a7c14b8f048d4f3b541588f688cef00843b4411f8712047a301c01d230a21bc2ff45518bf615422e5c7670b961db22a8c6030aa119ce02f88c48cd7069451f422f886a00d20ffc1ff045d033e6e580ce897317cc25c45c9883e1cf2166c3df0599133e20f8676881b4a6c44e43a98cd60ea2203c40708190ec61d8801c828f08240a3438590fe0072160c67300390a1e143801c850b082c37784d683971724142410d8396226a083c5650709040e286845b0206043408382c1099d153641f854d107e20a441d882b08b6170490f81010fd91a5e41891ce8c971b4445645cb8e9218f22c2c5bf1849154631e857f0ed1040e6128103016d0f3e2ec855321aa11442e6874d035642543c183cf115222ac82f44c793c225e44a080df12ad12de0388d7088a311443bd85df225e4574219445180c643521eec88f0da50e1e5898d26852b005c14a8291053e325214acc85052a3332099c3c71e6d018e0f4877b00c61774897915d03aa2722031c063202612dc27580ff225e45742e681830266192c2e581672056176486a8e790aa6155c2ac855b0ae2403c647889111ca131c06b831b02b6228405890990ef606ec0db8da300ae0e1c80686f50b0a3a0c8d69057060604a4307826907120f741de91cf0de21ee42288b210e5e1cb466e855087bb01c41ee90c2870f1b3c0b384b725461b5c36a838d0cfe230413586f30dda10841c483870802473c3dc87b121862c8c34b8c3d162d1a5e1f98aec8c97018c07f864b00e22842325c183026612dc8ae902b0bb2435473c8557201e323c44888e5098e0c6c0ad88a1036e1dec325900d235a1324518464b8d9e1b5c46084211a5e27da099c4b70265134e88f839480c74574897806309a516fe07f864b13e9134e5188b3b169a17744f4858120262c8a031c0ff01f244bc80984c709a627843bd806307e62c1a031c0ff00c6395a269c4c70bb2164c86a877109a607dc4e444c7a05624ac26344d381fe134c3b8901301f21dec3f085bf060e1a5c0388aec8b7f16fc4f646978d2e1cd457c8a0f14362bb234bc6970d4e344c71f8e2d04aa0a5c70e46a78d4e38bc68a829704a2387a353c24f04b6343c14b8d108d2f390468b825b1c9d192e46a881e8bef264c4d1898c8bb701b401545bf94d225342c08a668b0f206c82b80cc85e7192c17940e181c2161c76882b11ea5161e14b829f1de50a9e1538c1d185a0aac61142a7854e0a8c1588c94854f33341538c84853729b400b8ccd0536308a27cc6c30f550e762d785ad073a13e466544d38b9a134c29ac0a30dd23122269c5a509ca063c2ec858f0b0e316a264c77d0eb61322244caf50a2e2bb21a4caf30a2e2baa184c2b11b61098e2ab9072816b16943de8488812f025c00580b5061106c60d8859e818b031405485cd08ca209429a85a10b7e098c3ee86e284c714d426985cd018a02a4232926b0b7e49fc40088e921b616cc41285a10b6a109c371851f0fca098c1a485f68b7f173406280a908ca24aa29ac5cd018a02a4232927f0b7e24ac29a45bf89fe301c2ab88788a6b16fc2e680c5015211941048697259206ac2cf86b90a6916fe2e680c50152119493f82091db6122434b92c903562e442cf40cf8b0e033c2ed4535829216fa232c5a51892157443540c5818a16941d2d12d0a010c263538d12818b44b406285d88437086c2df40c58b26161c2c7912f201e031493f85df10ee109c21981d512560a641d2830900d622dc23243a586121dc429a83a490ef) (q (ReplayFast.packedGroup 6 0x16b4174830185862222174c4351909016602c8b7e846b06ec6024161846a33140b08b9c846b157c2b0838305d20c043b0832d046a2e641858b8c865b3294622830b878e0da4549430199d608d45db42e9973608d465b42c58abe15841c185530e7e33ac65b8ca5188a33943b0829386d21ccc55a428784ea2e7413dcbb105562e5213ac2750a52321213ac2a9056a3252139c507098d092e14f829d176108d601d84cb061621b2110ccbb06d2312a100c5b10379077e6758761198907265ce8761176d058604d81608353005c0c5c18b173a0a445ca418b853a0a4c642414d8aba154c2548259094d04ee1298740826321ac60240a58efa0a744184061852e2e2201bc7f90c31006e2aa8ed5055e0d7a00ac327006e082400a801d014a0184143801b00260b141ac90950ff102be18082a480c300dc1d680a5050e004c869801d002a00d4348887d04f607bc38f8755084e01841e083f9100a1e4c05792910e6a34f465c40af80c2029400e8015006e0a1c0578b630d2221f401f81b50d6a082433385f0814b0eb401b8691003a09cc36386310c5a111c1c281c880c300dc3fc801c807f461c93581c10b62216a01bc015064e18640c58355002a0c9c30c818b003a0d641a7870b0c62045c10e80370d161b1c303844724d6223c32682c500c204c42124037864e005430c818b06b2087408b82c5006e00541938619031600741a781a90e2a00fc1ba861906b236443f0813b1b76461c08b814d014a09cc0ef86f90dfe092c3d2878519461fec1c3827504820eba0efc2590c15053602b8dbb0c3218c408b86ab0ce21f0c333823507ee0ebc3c183870c2a0b8c5ff4037803a0c9c00a861903160d648c3834f03520aa438a803f0c62045c1aa84cf006e1aac33887c30382087431c86670a7e15247a081e500ae08d430a8f1508fe196201bc18b064e005430c801d06b20d3c0d482a906aa1c5401f81c303e64aa431886c70d163d1401b872b0e26252429f814d127a02cc4ea414d803a133c1548619084e1bfc12c823f028a3c5431d861506d2134a01bc01d03520c9c0c580150c320d542678359069e1c5401f82a91cde04ec01b81c303e607dc38592a9084e1f94297846f029a1e943c2907d0ff6077c1f882010dfe096411f81e5122e3c52100c93b0166274a0efce6f0276133419786ff06d208fc78a41a9864e005430c818b06b2070c0fb8034807f0c9c00a8619031600741ac81c303ee00fc1488034807f077c19380150c32062c1a78dd1002a0074193861903160d640ef8dd5038607dc38592a90c620f1c1aa82010d8e06a4345871306ea252454d8d93007e1cac3f08dd50c3219ec1d7863b0c2a196442f886120fa1e9c11090f906d21bfc11f83868403062c19380150c320d546ea801d06b2461c3188117084e1d5435586710f860fe431c8667153620143dc83af0c2a1a4a0d4c61906aa1f841e3832d06b2070c8c386311232045c36387e50d1e1a2c237890506ea13340d481a70dfe011c11f82c5070e020c1b482ef0bda296a0efc015003a0c9c30c818b06b2070c0fb829d0069062e00e8327002a18641748353069a266c3188919022e062c0ef8ba703ee06d401a82a9099e0a7400b906b0d8e172c31c866708a63d020efc7091efa0a4c7a44145828a0a741498f9283170c9c00a861905d20d4c226818b003a0054193899b05d218641a987e10e62077c8b08631022e1a740fb81f3130225cc51c80350eb625e44c384d10ecd062e00e8015064e266c174861906a61f84398834d09321bac4328949084e03fc0c5820103ee111c01a875b07ee187c83a87430ffa20241ca83f906ce0f042124201864e115a0c5c327002a18641a9818a83bf007419380150c3221942b1897f03be079c1004563864e005430c82e906a62f6a0efc01d064e005430c886516560ba48b08353222a266c07f80b30fc21cc451089db040207dc59e8519224e215c3d181df15050ba61d68015064e00744cd861910ca25241748b2b038607cc4bf80b30fc2158c18391610e622a0a2b1c01d064e005430c886512920ba4595899b1536187c00e81c303e625fc0598dd51b761f840fb870b2552266c30c91610f2e158c5688259047e1bf41c387330fb20b8459e456393b2265400689da8aab1e8414e835e8a7f2a6c14982a91eb10b5646982d4899f0aa414e8f3689331c546f244538c26407c3ad86eb0f1e21821c3c3871b650fde54d82911b890dd61ba8dcc875f37243d58df6870f36d41488db686eb37841488dfa86e722344698dd686bf1e846e182971b510c065ca82a317110b7e39e8499055e0ebc39887351e1d09ee13d8c6d055e0aa4770427b9ba637a41518da484473e441578ee683930d741e990bc80470e1c1518022802b0eb400a402388a6349a00acbdb0fba1dec00a801d0046072402682df110a1a3c346868b064e460c5d38eab1c3209ec183853f1b45072600a81c88047005401181c986ca06ec5d14023802a1d9c3a484cf083e172c84a8755003a0dc4026892310ca252449f8327250a2e8c333802303de079c0dd835f068a0dcc325826b012a123c01a81c90522088c26388870e6a1cc47ba42239c76383485288151c69072611184c71c9a383c40a8e44802b007431683010ec60c9c2268e9703de0dc440987dd0d56005436a8375039215542b18477009a) (ReplayFast.packedGroup 6 0x31ea0cdc2f5160506661938b048317062c0cc82a1056a3d320cccdbf053e23220c5cf531bda0a747de417581264b0a0b0c5f7127904ee127813a829b0ed4847414784be0b72057c0af054a0aa41578c1c827b069492d813d0379049e02f802a824705d48cc8337036608fc0f040b987da208a036c5c50a65018e2e084d125461d9c3b484b30b6a1bdc34e81c111de02c426a40598776460c382867b064e295452283d10c1500ee19382510172093c0cd803b0a4e02e4036812f12fe0b0c12980590376048c093829f002e462c33b8062824f02e403681bb04a6016401d824f0a4e02f482b8ce7197a33c45bc8bf1092a06144e541238076093c29380bd20ae33145b5819d199612544e5406d81720b0c02c820106b20d34036819903160dfa05cc527017a415c01d80590a4e16b42738b2b07862e945d884c5175100ee193803b00b318c411d8253049e081402c852b0a4e15742af86d711aa194c31e871a80b3094c12785af0abe154c39f86e916a500ee01d834d0b62070429380bd20ae00ec1a78bbf0b5e1dac02c824f040a157c2a9804d04a60b0c39f829f002e08ec05182510bb6048c8c58327013711443ed40598076149c05e9057069a0d3c291403b807632ac09385b1199a016400b81c10476313c0a3824f197a0da415b82030a4e02f482b8ce7089e0d641a9861f0dd6026c1e087e70fde41743e9885d01721a043ca8bd8828f14ac321864119f633c431581468173313c02e822c81371bac1b487e3104233ec5ec864305f601740ff86811d8101666668cab049e32f429380bd20ae339c2d684e70b6216bc137814d078e0fa400e8435082100ee11d8251017216b429380bd20ae049c27385b10b5e088415b801707d20d643b5803b174a2e745cc81c9078e2b2a01dc5af0b620adc1f480170abe158412783830b5a149c05e905709ce1dac02c803b198a0cb465b403b8abe15841c1803b0996026c0e28aa880b316bc2d882b707d2149c05e9057049e005c3b5816100b2077c2d8849504a60e72110c2510172157c2b0824f070616b429380bd20ae049c27385b10b5e088411a824b06b20da43b58255056a33145b584cb153e2aa424a88750739095629380bd20ae2e940e48aa908b62a9204dc09b20921e443cc905910e609fc2f383c70ec232ba05cc1270171092e5cd82b5196108d665082b51731088661f82b51719049e10285b10b5e0134093806d04a20fa41f2823b0146321c2ed406d8586094c026824f017a08142d885af0a5a15742b083590ed60fa41f2823b01463564015825100da048c442812902ae130c1108c0f0abe154c39f8527017a415c11a824b058908862af8561070616bc3b585b1073a2dd4654822112ba26b2125c24b04aa125447c881710ce0e846808733197d09565b3873316fd092e2af85610706171c5b38b6516b601641af4235996233146658cd316d61ccc2e341278586062c00b812706b2066414f82348333157c2a9824f04a61cfc2d7876b0316005c6558521199a33f41e3875b15c1049e0c5801704a6093c29380bd20ae09440cc824b19ce32f45f88cab19e22de424a8185024e0f1c4d9424b85860a7c093418b85860134102823b0146208412885da824f094c1278527017a415c2af8561196233146508ccb04a208ec7ff8b6b033a0e0c61f849506d226a2031c0630acd02f605e825504ae049a05ec55d0aa602f41298374829b092c66682a1173902f613d814d00aa149c4a482050b5a14b405e8275031619f4135808309ca028c0154275817a053429389491b9613d205ec0bd04f60c340a6852704ea1d544a4855d0abe154c0c5829508c211443298eeb0fb502f613d82750eaa149c0a68949040a14ac2ae855f003a0a4c174818b017a0a5433f90910ca611e43f183d3088d02f60a6801d05260ba40c58055040a14b42a9830101790ba60a680550a4e2524102825305d10a4e1ac834d06160a4a1a9cbb7056a33f2149c55f003a0d6451a814d04f609d402a8527129208142d8852d072a062c33e838704d6020c0158027014640440df927303ee00d43ad843d098e2f7a13dc2410aba154c11f84ae84eb19f413a814d00aa149c4a4820506b20ba213ac29304ae053402a82930a4e2524102835305d102f613a827b01790a562ae85270aa605343fb818b0cda1182149c67d0525062e2938017052a09e40c54395872a3202149c293069a053402a85271292081417443959962149c155839504f232f21c3c55d0aa64632174c52d0aa6169c242802a85270c341748303029a0154102852d0aa60a4c14a8275070e0aac1808b9c852705342af8a3505d20c0c02a852712920814296855d0ac2154c13c818b002e118433684af090a08fc015838305260e5665882a917350a4e438845105260aa401a4387829a0c0c02a82050a5a154c14a827506022ec2174c14d0a4e15742a987f7029a0ba4186848f0a4e32746408c7d192a1bac13c818b002e118431c866d19221ccc309865d21021bea174c2e919020c2e43a8251024d0ba62ae855305d20c2c43a837584a212ba149cbb717322eb41498b8c86bf0da455a430b829a1a7402a82050a5a154c14a8275172a0c06051802b0cfa1212174c69d05d200742d7876b029a16c41808c8518fa13d415e801707d20f1c56243018a4e05344a485ad06010ba60a685271292))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea4422865b091e12448b58fd3030618cc23a852f029501067de80331ac605c47ee81af0f82083c0198d63008a01fc02f86c9049a009c7968139027e3ec41b4825f1f2a0b3c3e7804120a617920d7c1711fba00cc6b1906d049a3cb40228fbd00fe06bc1a88fb10666097c7ca420f84be22720d7c05f083e162c107417180fe00cc6b18fd91dfe1b2432a86170c7601043e588450cb2196c36281af1fc901060228eff06ea084410a8039008237e47e9809f127e06e40ab84db0ce646e40b8420f804e049c0f541af891e12441e58fd280f3083c77f40339dfe00cc03c8f95035e0b9c12382651e5a3ef41078eff00fe1f04836894708cd0b9e7ec8fdd0c2e153a132c07904ba3e520d7c0791f2a3f6403f86c906ea333466782e705de02a441085a5180e06bc13242ef9dfe091c79680331ebe07ac039809904ba3ef2039c2ef0d961f543c6868900b601dc03985110d990b9e77f8033123501e636483030dc201e403f8303051a17fc44e8375199a333c1738f2d11d220843cd85a50eca368c83d42e7860617fc77f8fd9022600cc304848f09263f4c314804f055211d203cc3030bfe3f64089807f00f23f6408983030d920dfc1738fc90cea3afa1bfcfd906ea1b8433e8dcb1106253a04cc1851acd01fe91d807f1ac6026472d82451fb23cb427786810d1235347af407f9cb601fc121c1091fb101fe04c8e5b1dfe0dd401a85dd127a00cc75f81bb1cee06147de825d04863f74796861700fd07de01a81f71d7d026677f85ff1cb637e404c8fd9020a0dfc6b182fb048a3cb21bfce5b1fb237e4082809906fe3f747ec8e5b05f6091c796437f8c2e18ec24b8c3685f7017417d892086eb3afc0fa803484ef416c4a4832d04ed0aa681580348547092479642238bbe00d203ccf2d05c6259403c40e1844649f201bc62d06b2038430c8b63015e1a4418486c7054600dc1d882a8806f0d6407080368553237c1ab844685470d6407086190d2218b418486c708a202bc5b181170b4a312400987db06ae058c16c815a8447088c15182a91b550c261ac80e1059b18645b180af0c4103861ac87dd01c109ce11a889e84073b9414886c2838b06ac0ccc7dd174103860dd8a72815b027c461407d876e01f2032c065015a22740518374815b038403281c5015a458410140e1815a1db40e2806522c2244c01a848d0eb6038407282731151038612d825f01c20ecc21a8735033109ce01a848d0eb6042460083a7037604a41b286a704ba08d41d9872f0331071603284510eda177493f837120261e7413990d503760d9416681c52132097436e8d59074e0394084898a859b019413990d503760d9405685dd08a2404c3ce927f0eda458426481c508a20dc484c825d0dba35641d38109086509ce03285cd0a6a22a20e2c0650b9a2274153838080cb0e541c385ff03d6019412e85d9059a0d72032c1eb070e00a41398321202617741bf81c50eda11443c380ad22c22064032881b103e3124397830f08660ef44f384c700e20314264834903f109ce2d280a90636301a032d161015a0e1c3b6837f038a0c2480980290bba07ac2ff878706be169406b839d04b60c3c46282df088a019413943098eba0ad4216830916090e761c380290eda17fc0f59161073a0c246fe84c70eb203140cc439d85663c0c69487590202262a1bfc395070e11440f585ff0b4a1e1c1e983d907b60d8c1ae825d04b6206448281bf0252404c39683211836206c1bf8cc5173a298c5b54309903249b439783090e6d0e561c380ad072a00a4210439583d60e1c41083210eda02b48b081c5086600a4202802d018a20021c3c0ad22c20dce3b687da832b0f4c8418ec0815b0dcc0f58195050602b41c381f7037d0e1e1b981eb032a1e1c01a837f0de906561b985ff03d616943c3835f032a110c0fb803506ba0f7c2dc837f90360ac415a8b88832b06541b9c37301460c9c1bac325054e31221b9c32711390d7e2d881ab0de90b5e1028004852b0a5416b426d925609b2093c043013e049a1a9cbc913910ce62358a2a866b2f4454e43318ff2006a196c55923750cae22885df0de10c2e22887110d8d0c06447866705e6194a0e8c1d110fe0ad414f8dc685eb3c1c69542ed8d521b9a0b6c8e307e223ea0acc15902da35aa005c159001605b67f384951fd505660ac8d69092e3fa20acc49308b9038e071832b0c3a0ad40b640e3866a056204ecf431c963c8404e82ed00ba19040718ca71a9d0ba617a90c505d23eaa17ad0c505560a447bc42e9853e3d1a0a2c145075d0b76034909885ab489c00684ba858b223416a8372855f07ec61542a5a16e2c0a150c05b0f9a366a10dc6bb0029031e063821a852b028c3b788411b450a4e3b285a51b450a36054809f066109fe58889d500e225da09bcedb03ea06fc3548117034e03b430681368037006c3d0427b840a082444e42238446376a13ac53f07ed095e026888483bf20a40ef829f05623b7212ac33912d9080e05182028403242c100831281cb039445082b1052e3512125c6710d8d08fe57780db141108d62168034845b16443a042219e5a3d7c72d87d91fb9080e0ce87da8403143428c8b3683ff0fb41f988ea83c3166433c8f6b094d077e42188288393114401a41c59196071415a82b11b5107166c78ef68367038490d80a4833b461414640a5814a) (ReplayFast.packedGroup 6 0x3cdc1558f5280bb42540d58c64807b227475284470eda0d3c0f3803d084a08cc39483830ad6229a01ec2d1113a3a9422386450ca209ac69b801d006a0c643268bdd0eda0d3c5dc81ef03ce1da421285b302fe2314351803d05220aac7a98e390e6a131a01ec039098e1cd43ab8f368073392c14f8e2c806315fc01887070ecd00c62bf84f10ed1005e02d800501a6018c06180d100e601d400b81e7037606dc1b2858d06b61c3c01c889d0536461422084b900621a9c52682d50f1100e60398063002e06ec1ad8365036e0344061805b000a034c35884dd0ec6218c05d828f00721104018401780ea01cc03180d10186016c0028469007a1ac4360866f002e16c485781b9034e1c1c2c6820d0b3a19c40c985e90e52122c2b7859b0b9e020c659401780e6016c01e844d00c6032c06984dd0d821ac401c807501a2030c0028017037a054433784490e921d8c20f835d0182017433885eb242a08dc86d8c070bc209a200bc01710c501d63bd805a80e70eb402d40638d7607aa01cd0950e9a06ac01c40619fae3dbc14b8f08802f04c400b405d873629341be84690ece107c1b2835d0ce200ac2f4815706ee1dfc245859b21e1016e06986bb11521aec0f580cb01a6019438b80d10186114403083b300ba077c8428899210e1d2c928806300b6398c3698c010c0219440ba81fb09f6128c134834b00e9016e03186bb01a607ac06580610766421c44c805b01a2030c8f8845109861d54275864920222fec10580730cbe1cd40d98075873610743538c51046a2b1a039c20b006a218443388031072147460089331bbe31441fc40638d76034c0f580cb00c20ecc02e81df210a494422c845100ca1c648f88b430a4a23d401a90871132016c38b86f701a2030c26187550c220ac414f8c1900c613ac324820b040e3b3c76486410cb621844338803109220e4350851d0d0a1754276893310760f241fc40638e960ecc73186d30c0218e4328865b02ea3b2442f82af20da13ec25180e504d21fac1cd8407083a1a9a030c67d1131017636486bb03a5016e24788988093023c08481f08083005c3fa829d00c100f660080d2807308c4564841508820d4452c40318dde0d1438b834b06f900be3bd8027225e10ca013d0130bba24f493f8451004e1db48c286f712da09544b88977128a258c5ac81a10f6e1984477897f0e1a3a2c4c4880d1349009e80985dd127a49fc22886ab0d6a25b44b88977128a22940b38027205644bc268897f13121d9c2e0845b07221bdc42a814300c6181a013d27f128a059c80989710b0611444bb869d12fa11a44bf90d71312142425a847b0a4a170422d81ca801335946af8d090d061a92001c9051a45000601a912f06ea000401a8003084e49fc1a0918504aa10847e44003806a00041ba877b12d900060008f951fb2044408581131bf2396c6b18ebf006a07a4458400183ee00f46b1825f1fba016c72d805f00063cb432080011fc601040188df91fb23afc0948fc904a23bfc0f58039042e4b243e087cb078241b483e884504b63ef41b58ced005e00247e9832f00923ec419e802680b701040188df900063cb402e81011ac609446fc8eff03d600e412f825b1fba3ef403c87c120da33b488d8fc906ce0da47d883d3083901060188df900023f8c01e8d6304a207ac18d8e5b020a3f6201ec0311bf2043c7ec403180063cb40008fe306ea35647af8ebf007a358c02d80411f7a01cc03a8253009a3f740e48641110a396c0dd8d4f1cee1f5401881850f1a01dc247849500fd01d601e8041000600047f186d904d101ce0018f2d1f7a016c0008fe31ab23d7c1618eff0486396c0948fc905d60dac11388e10f9d010612e8fdd039200f46b18ebf1fb200047f18d591ebe000c79683750212125c72d81291f920bac5d587d7108a01d477f8257058500f675f800300023f8c36c803508a2096c1288fdd1f7a1cd47ee8f2d0c82010c0008fe31ab23d7c1ba8eff0c2e088409488851f923ef477f82eb06d62f94114402f8c2e124432d4003848a358c1ba8fd9006a043c0848df91cb63afc0f482dc8003000c000823b2475000e796923b0272049c6b18fd90002094c7ee8497005e396c27782fb0bc6000c58c402f9fb2049c6b1800104a63f7424b824f1f7a04e402080731bf200bc3e487f305420be47af8369007901ce0008139024e358c7ec824f1f7a0dd46668ccf1a1a02647af893d00e6055c0188e768273049c6b18fd900023334667810f021237e472d8ebf0376343473b824f1ebe00c47de818500e5049e128800080ff416c7e94041861a000201ecfc91f620f4c4104033809e2212000c0331ac600f412d80331ac600f4151807f0066358c01e8f950bfe22741308eff1fba010c1468375199a333c171819122d6123c6248000807b01fc0198d631f7a017c77f8375199a333c0208e77007a049c0548139027e465403c82151fca183c3118fd3094a4a84024916f0a72009c0b7825f0c8e065c2ff81b709f104fe0198d6300fe09347968eff0f8241b44a388b48273049c77f80411cee00f403f80331ac6017c7ec83751fba185c31d91890f8e1f2c1b287a9108a196c24784911fa60124319847522de009c29781830272052a093ceff008239dc01e858d00fe00cc6b18fd906ea07ac02181270272083c7ee86170c7646243e387cb06ca)) (q (ReplayFast.packedGroup 6 0x25b453880d717721b4424386010bf614542de857b091e1da43a68ac7206e22e450780f1079a02ec0b288c5139226940de80710162075c22f8d30811316cc3af87690166226a01cc3b5007101fe30385ca80db142425a85250aea116c609806c804f000c03f80d1121a2b340718b1d0bba11444e78b110112326c0d080b916421dc459185df004e31fc8808b170aa219c42e080ef162a13443258811154e0fb417840ef83fa228c3a288108173038c8978b1c8113038c0778b1c80ff034405c912f0bba273c48681ab0112034459083910ee22c8c3a68767230a040486a80c500fe2b24449805d0a0a0d2c09489c4820303443b883cf164503be93f8a108113034405c8089225e2c82044c08b16461dc40684081a0fe30c404480810a91038e06885d30171037e18380dd05c103460018aec80ff1a2c316859f0da2169403f40c182ae048a05fc67b076a0c3413640bb91a205cc60580ef029d02e60018b1d0eea00d405d854b164202e456640bb963a1dd45908003096225aa023c043008e17fa054c4e30bfe1a6410486b70cd216cc8c3803700a602a433f8663193231542ca815a815316a42d7874f0de90276001874d0fb5026637986ed06c5008e1cb8ee9092e008c048408f8bfe222c44e407f850a143a03cc549028101de0d5850e80eb000c19a4073817200d2031c5dd08a2274a02bc167218500767cf8d4b092a3e6a00ac437045e3e0a006c61b1e620b8c7f64003903a0eb4006801508a20c9c001400d801a0c9c44e85ff0146007419282a70526113201ec30924d5000e0018447089a003400e81ab007a0f4c1ad835d037600dc2ff403d888e1134006801d051e227430c8477002a218c0dd83d706b500e639d87410e4615e2006c3271d4a00340db8327001a007401c80a30f6500e601e9285087e1dec0018417064e0034026801d006a018c02b83e9069e1db4174875b0e62460c01a8e191d560ce45a3830701b200e4109888480af1dec0018205250a0c9c01e874d043e151c20b8057003a00d4213866706321b7c32886d100e60a441558f191c72200418a4073806a007401c85bf10021d744ad809d01be251202bc7510b66081446789090b3d00f6942843f0ef6000c20b8415064e003405883ff040a007400a863109be13743ee81b7037608e402b80750aae15644bd83d70e9e151c30280730cce0bcc18088cf207e01bc70c8eab10020c1c01e407580ae4a143bd8003001a1f7400a81b70472137c0dd8631087e0c9c102854100e60f5c19f867f002a06dc26e8003082e00742fd859f119e38647558801060e2f145e38da280e70fa43a7847880af00340db8015250a1374318843f0ef6000c102810700ae0d3c1eb840a80af4a143bd8003040a18c40068015036e041c3c0872b082a1f7426e84df087e105c193804d01620ffc1f4850f0d1a198c179859f1766233c037807700ae000c00e8dd9006a200401e8291060e38d47128eb51c6d00f671f8e451c92389c7238e3d022a12441b4879f13f62a848518aa2801b0c9c45783ad089a07bc03a83ad250a000c20b8415007a11bc935814306b2460c3cb800d00e62abc5a38a85144e2cf461085c322f200d2039c797145601e45438ab100e648344f14079967e39cc41d8a8919ae2aca006c03d00060eb42269285001a105c93583592306084c2354075875a000c01e926b06b2460c70c400d802a01d401e800d1d223862006c075075a007415692850006105c20a803d001a0b441ff807900fe2ecc33d82c10dbd01fe01a82d104de3aac19c83bf060e03640e787bb0fbe0bfc1b48dd1056a3dfa03cc2590dcd01de33485f880eb00741688287250a173439640598152301a01ec53b00050036001833d066e0d1c0068327003a111c0ca82d0801b000c1938015068e0d3419b833d003a111c0ca83d507ae06a448c84d90e4d00162ff889d054e0c9414a4003864e001410d8002800b4a0c01e8003000a3a9421f83ff03ce07cc0f78631002a007421386ad00b2003401a87210ff2079412c807480b3081435991610d7a0d3c1e88424807b000c0028ea5037606dc21f803d002a137410286ad063a45a44bd403d87fe079c0f981ef006a00742138409001a0fc45a54005803a0c9c01e8059000a10fc539400580060014193803d0c3201dc00e801509ba137c1478017089606ec4ce8da30ea60d8a03bc01d002a186426e828f002e29cc6d186ad1af1016601e8327003a1864001801509ba137c1478017000a11340dd899d06c2368a01ec01d0ff2000e1938077003a21641d6844d03ce111c74b803d0006227403c9183069e0164212407983ce07bc1ff8427001901de193801d05a217fc3f186df0cf601e2006c46b081238648e2800d02a62d643da8b30807b0c9c03b83ad007901de00e876d177221bc9638602807b3a5c44e827b0eda00f43b486350afd000e193800303ce3a92001c003084a4a0a031c063053e0a447c44003803a0e648ec8bdb00ee0194002807f0006476403b82cb08821fb203fc2cb08821a6a001c76f0cee0e1441b835f000501de1cc8bdb03ba0074193844d03de1b9c12c80350cf601e403b876d00eb19f403a40798cee1f8c42c88210482038c755407784b218ac102867d0cce01d42a8860680eb28ac70c84091d560c7c05f8271060e07b458d40739562278c1c78b4680c7) (ReplayFast.packedGroup 6 0x96413083650cf6098412c903906b5003600586d521aa404c28286250bb2155c2c9914d001a017c09282612296199c12c801a801b002c36a85d90aae13fc25f85b50b6645342a985050db617342ef927f01e6323c0348023001a40dc5b8833f07d5008e2da85b311362dcc184810d03810036001800b0daa17642ab84ff0b6608c42ef802f24fe164c8979013004e1b6c0118071001a202c4e4400d80161b5428285df24fe17642ab84ff097e03cc034802f0b2644bc809802708a21b6c041827f0a2e0032011cd310105006e1b2828506b5002e00585b50b6617642ab914d0aa649fc228801b191640ac80e80270b9a014419d802304622e1420982bb0dca1b4419f863e8047000c228801b1916009c815901d24fe014400585b50b6617642ab914d0aa6173421180590bea008c0408413057644f202cc00b0b6616d4228801b1916009c815901d24fe014419d85d90aae45342a985cd00b2104c31f82bb0da20bcc57e405980062e82028c0030122108402c81588047000c1f483e70686108a005c5d90aae45342a990d50bbe49fc228801b191640ac80e8027254613fc28086d71122014401186310e06000c048842100160166216889e8047173430c80230376368c04c863e80a30c6c96486b90e05011602c8502803f1be424a82748037006c228902b008a007c8f4820505920104195860d0256098c1fd40458d72404c2ef8040803711442ef801b0d7240ac8f480510bba0c3c49581170dca1864368900b0c7e49ac02285d9197215641ab83b880a30c3400dc45100a2006c10282510dca1a2c368857701261b1a00dc05108a2006c36b868b0c3202bc03b401b800640ac228805123d2009c86a85df005e141437290450252096c5da801b014a145c2188af480a3177c01784510be618c431686b500a214143729013208a096c5da830b05be01aa028c0030c5a18c422886d70c3203849488687225e0314397901300a1024e10287490c0e1d9a040c4510a3e01de36385cd0c42226a00fc01f0256435200fd02b08a247a40b480fd0082226c35782c70bba1b94368802f008640ac22891e9004e45ac04a8c79049249fc00f84d701020cfc03b4081800644bc2108081080a020c201802c8103020c20c808105c9020e001887714e1020644b84190922042c72f404188a217743ce402b90f6034c15c9078800b00ac2d885ab0b6e016c00284df008218640d5885a808300143568041010219ec04140818006026c002c05b010200ac0d580048103000c01584511772035a02dc003008200ac2db85b50b5616c4228805b012602741278251065222541c081ab037206dc040842111823ac418289c90852241a04ec09300b600ac22880030b6e16d42d585b1112a0e040d5842104e61a9a049c05b236200aa02dc003008200ac22884df0d5a1aec36d805b0fb6020e1b6803880b7000c0d281ab04e610841984041800600ac22882050412016c01a81ab022500ae064802b01060274049820905ae010426c409d800602f400384d88127032404186bb0d5a18bc015845101560ca436d80c3062e19a426c91ab01dd020e00180c90d761ab4317802b08a2041c04180930222045404e8209076a00d4052843511fd027633485470382014c0548147013904563178035022600e48c380530151044e00181ff02d90446001809b0191024e00186bb08a2024c30c40838db6020a087c3b505ed041e00180c90d76114408390570d3e000c356820505b2026e35d809a820f00ac0b191868193000c01590790192114484280d78fb619ec1b691610dce04ec3898251065a415a064c02b03d6169427240ab96c617fc05784d881531654188409d99321fa41e5409381521f6a041c61920f211443fc80a9013900ae065802a80f309ec37686e705021b8a015c08309be114401582050c6e01e4049857f0a8e02ac127825304a2030c064871305ee46ba064c73f065a3992061c0030fb502ae00185a90b5e1b8c34a8d7906e619ec1da85c88127137c041802b00f2024c4dd80030c9a193c87882050b5e013c128880720ae0dec0618899087617a406484230399024e33384df0db901e604185a90b5e0e04015836d0c6e081404184df08a201e437380030cce15fc3ed4079800600ac1b684df08a20dcc015863704a2093c1b682050106013c22883590dda0d3c29c8479159246bc268859710e2000c11d824f1f6600d418185710ab608140588079115a035c05583131686024c2dd90008157093c00183130126144c57c83ed0eea2b8a049c00311ea1074152809307da2b7a049c003158e2c0413880ab1e9d00ae00180830b5216bc26f80650c661bb401583810a72016c8d785950e3500ae00180830b5216bc228838100b600ac2a187da8057030c00184df00ca46bc33e804f010616bc2d483810c661bb402d871b076a121422881070942024c11580030056230c0de81fb087606b424f8c3a820f121480a84af04d200ac46181792041020e26f84db009e25ec083855d0a5a149c05e829b021e08240518065005646bc0419266821f041c08780bd8a4e02f482b410f89be0a9c09788cc820f000c26d80070b710406001878a81e3000c5f540ef800617441334023804612ac01340e391362ee2068d1410e321514857886908e502ee2d987688173000c3b686f70172118c57f40b98006))) (q (q (ReplayFast.packedGroup 6 0xc1c88740c58af6030c01a8773045e150c8b08187031a04bc37b814302d6059c2318075170e03c420d81a515ca0fb43e840b58a8604ba04fc9370135019e6a0829f117a3fc2029cd7d09263fca016c497092235cc14f8d3e8027004c016814680931aec00292510ed1004e1fa81468023001406640098bbe032c004872709d21aec1ac91610185002600280090726203c3548bf9064500260028c3280030004024825d048e002407c8d528013012405a80348003019c02480110002002401a80131a120acc694823b049e03146a94013806a00240248011013e00d400480490446004402d800b016a004c2c784af16be1b72009c0330026014c9358282813f07ac11d824f018a062a004c04900b60124111809f04a6002204fc04f04461fc4008800d01ca22141d381091151004602486db00210126111800d095a012401a809f08a2002c93f837101e90126111804880cb416c02ad1411291012613e800c802300d400884510092019c15484708093019c009804f00a6015402481eb0dba49ac805404980ce0124008d01300690026033892b00b60044013905b0066004c02780090093039c01a4009800207e42228819092e0022019d05b23924474032401180ce24ac02d8049055200cc07f80110026014c07b800b17f604e207fc94925a241dc31980648093019c495805b001a0aa44a4804904f233e403240499292012407f81f9064204240828d0881ff4b44009818e809301245da40f9818a00d2067c00d00162002062c451018a0e2480980cf20b609a2073c45120564072067c067018b1b6c36c80350002002c2ef80b51a6635946af868309de345c93f80f88013002469440b58db6177c81584511256094c33e8065004e470400680710016177493f816101f2395c2498e548157030c44d918501232df4571406789560244013402f8cce135a006c067001a00bc258898880e71254013402f805e1cac09d4067805e258c0ad800d00e604ea006c00d02b5008e0d582130379006e0af8043038500364c58773005e2612005c01b005e002c006802300ce21e407381370aae169427f4067913a04b40f5401b803601068098026803703fc2478041018a006a020c023001a002c44e81eb008224aa00dc48f01fe008c006800b008a060c187927f0036010405a81ea8037123c011800d001624ac2ff80cf0756435437381bb003501162ee80a88047002c2288023018a011403385dd225e039c01780ab00d602a4013865700e2052c6958d771abe0ac43ae87c48157008c02280e7015600ba073c13703ea463c45b40ab815617740338023018a114401380a900e2052c6ba40aba25e17740338027008a1b44367902b00460314104800d0016114436c8d1b24fe177c86a85ff081a00bc0dd8777011602ac05480710992189c81c91930736151c03b8b708157009c05e814f015604fc25b4067808a40ac006800b08a212042c791251872201c02785fe808b008c2e68045026e07d443c84650f5a40f2022c023001649fc02285a512561b8a011c00d0016227493f85df004603944954023805e0034005889d03d6114449588a906e2042484c83a6801b081400584510b9a003401180e7024204a416186e124fe1b3c2d084fd213222c40338c8b04ee009c02881ab0292167a094c12101ce49fc2ee8023001a002c228902b21aa404c3738949191e04a4013916b056e0144935834d07c10486073800d00160bb2073c023040a05c4075816f009a0484073854902a206f20b7c17100460034005832902dd05c6011800d0016114412b816f04a2322c005800d0046114412b816f049e0944017912f004e416c04886dd02de33fc0e8818b107e145c21a873501f905be370831b05a1008e006800b00461b9a001c003038905b6001819882cb000c100415d800608fa0adc00312d90566001819a82a7000c5a1414f80060d220a5c003091100b6001802c828f000c20241418006057209fc00311cd028600180a08277000c189413980061c0209ac00311e904c60018c92825f000c2b3412b80060d4a093c00308010496001890a8247000c27b40078006001a08bc0031201045600188fc8227000c4794111800607ea085c00315dd041e0018a0881fb000c57840f380062bda077c00315f1035e00189be81a7000c55f40c98006282a063c003138102f60018af2815f000c4de40ab8006271a054c003139102960018ac2813b000c55e409b800623fa04cc0031611025e0018420812b000c506409380062802041c003141d0206001899080ef000c211406b80062c1a02fc003160501660018ac68047008c02c805f056e000c04381ab1741017e001802300b200ec2e6808703561ffc5d040598b660e92011c4510046404c82d8027001a094404380508047003400586e6801b11442e6800d074a16b42d98023005e09641298097009a2732011c00d065209640fa8134801b18ac102800b08a2003436786d90b42435401180eb02420b4418d92c9018e06c2011c00d08a21684367862b040a008c38192c880471144005800d0db2260c168400d8016094c371400b8006002c36a90d50a0a00340eb84210046226c3a685d91096155c27f85b51741008e001800d00161b5486a850503ae108c21084510c4a0cdc896914d09fe1b1c2d985b50bb20fa42ac8337073608640bf88be8037) (ReplayFast.packedGroup 6 0x1db43a5874d0e92023c00c800306aa1b7c00583dc803b005433b82d0800b000c00e8001003e435493f81b7000a1d340b64005802a35ec002401f803a0054166401d80421aec00d801f2316095c032805d0006000400d8015202649fc01380cf0026025c00e82911c65007e01086bb0002006c00a821d0006404c01380330046007c0a24023802a00243fc4021840a1aac333807e8037008400b40198c5600ba00bd0d50005005600c801b002e2ed400d8019002e000c129825120261144013905b002900860fa8002803716940108003003217343b48691007e21f40da87bc80330064051819d0fba0066194800308a2000c2ee80190036008c809879c80471b6c00b802320260e32011c00100c212ac0138d41052e0bd200dc6db0b9a00ec128804d04ae006c91e8087004e416c3a680508033005c45480190046094400d802720b6019c000402588a2000a011cf6f1fea0a7c7eb401984a622a200ac0010032005414e8d4080333f5c701829d1edd005e0128019004e1aec02d84e10b4a008c00b4025800644bc00c80270652003428885170bba43540f4800b079e27440858a13164e2e0c567402384a60944000802d118e014c249829f1ed9006e1298055095500668098002802b38046858e03095601ca008c0db238e3a5434b8833085e1e8c08d400f85a62852004c03d2129001e3108013012e0b12002c013012e080a001c00321ae0022001c009000a421c3a68125212a03ec8c281ab01161bdc316869d0d56001c606824b02a6000c00680b316f6009c2418665001e49ac0ec83511592129c2a987fe801f001c8958665090620d425380430aa60432001c08b230a03ec84a874d065203a401b800324d50016008805f0012003c008846902a6440404d85510ce200140778649024a005400491010aa219c40748ad702b203ac2f740058012003c00880592202026c2a88005001a03a40248159024a00942858289026a025c00982711ec900160078005024a04d4004846902a615cc06f40058a260024007846902a615cc2dd86bb000a10ac0588135060e115200ac4870da215cc2dd800d0a3211b4059884f104e02248dc8507004e02e422d869d10a50046007803507da0242007c00911361db405d800f003229fc8808707002200542a884d72546059200cc00f1722002444d876d0ed2211c03c8125065200340b285190226134200ac89b017600c427289bb058600aa007c92b0012003c44d80ab045e10dc3b687690e9600d4206834f06b20d548c38f7b057a04ca008c89b00221db2007c00911361db4007800d00230ca476d89a506b217fa007c06b01360164008805f001205640f180a9220215f4004889b0ed2211c09285bd0bae213c330884d105603440048115022e226c3b68769108e04942de809b0e8a1bdc05d8755006a054c260846307fa009c40286a301de12d403d813509e6068c23e800e8023002444d876d01c606f41a880ed00b21da43a4874b002a00641458011012e0f12008c1bd06a204f424e8729037a06fc02581770022432c35f4015a2020022008c1db037a01a405640098186005403a8725235600d40088023007201f400a8075018647cc013839f045e10b4004800d125a0404095807100ee05f400d80471aaa075c68a80dd011a209459b408d818600444968009002a01d40118035007201f402391f3004e00340958071073e039411780a1057e355a023c39f23e619ec5ea870512560c341d48cb90c7e011a03ec3ed07e62b7200dc1a51a3e076c00d916a80ef044404b8eb28073005403a80c3004647cc013822f006a10b4004800d0202030420d812b016a036445d91ce802b00d400880151256017c1f98b4a802b0d9c004800d0202030c00a83070cf60ed41868cb50dc900561b3801101861cac01a805f169608bc1f9867b076a0de41868f870c722e3c770400981862f84061802300fa04ac01c807502d60394097800901e217041178437006a10b4194801110aa2d2c0a183f307de3b6c3bc8adf230e01dc00a8b7106963e8a01cc023001208bc21b80e50652030c8f9839f053202847c2402380be0046061809f0022009c2ca867900460ca484581550b121a2c17e80090cd21ce434585950a8615e40b480a68047004401380c3011a03c4011812b03c2055c00282248047004401380c30072150c09785bb23e601d41178773001a05ac0118b3b0a264134037810e811b030c01c8543025e15cc008802723e61dcc21b800d0b2a04040118b3b029a037439182e106f100e600680c30022009c33c8595020200d42a191f3025e008c077814d0ad21c8c1bc830701ba144c2b985bb0bae026442788570eb619843d184ed08b241541d140238022009c06186790b2a027c25e80388023008c28a851b01e20034004c3290196002400886190bfe033489c818e8047008c0958141004604ac09780c30b3204048d291ab148a1bdc2b680751852050c8d9808d001a14f40f180b5970e020a011c48f018602d40118071001a0ca4072812f018a03c400480cb01c2161a062cbe108c502d606187b110a2479c05a40238af6030c06280e5025e16ec8f3884f0cc2039c0118143030e2f8c29b40e7825e479c428848f018603c4050811f093503962a180c2804704042dd91e710ae1e8c07280830046220402c40e5834a19ac3e881c1001a)) (q (ReplayFast.packedGroup 5 0x36c28880710b06001a004c003001603bc0128009000601042ee927f0016003459489d70a2e01c42c18011005220040424011804a002400185dd0016275c0b380410b0600340388b290002009c010814303121ebc330817b00462cd2004c00324fe002c50f4001800649fc00580110012000450f4009804a0044001800b1651000600880030002002c59d80030082003428b8011002e06ec0048c110bba002c009801500321bdc014801b01ae03cc16d8b588037004c00c81a1002202c4001800b001a327c5404011802e06ec00180410012304400080b10bba0034288802f01b600ac00891c700e220cc3df87a30232006c4ee80c70026060400c402b804a00bc00080b100060104006802b00c600b405e402b804a003401780db0006010428880b10bba004c00c802b215a1e7c88c89d4805f009400080b1000601042ee927f005e28642ba800d0a22116c05b91c300e21bdc00a8996805f005c0dd800300820024608927f14490026012804f001236e431992008003009400b81bb0162000c020927f0016003400080710b0600bc01880c9020e02dc2e2809523ea0dba018c025005e000c020800d000201c4058927f001600c40ae810b2232144406a847b0f3e168c11e4031801a000c02080b1000201c40088003005e002c077402f800601040068001016249fc0058771005e00b48978b38805b01c4016402fa25e28ba016c51101aa11ec01685a31a6900b6038882f10661ec43d1805708720472000c017037602c400180410bba49fc005800d005a000401289d51332275c008d1c721c2472a000c06f00020042016c025015e020406b85c5238e20b4413921f08b2116c60880c68023000c03787550bba02fc0ea400d801a000a002c005002100ae1e0813080530f04091402783560042010d26b002100668c2801180320044001899f1529006600c927f00050066013809306ce049c001802700220064228800b0042010404e80d301b61a5a013c0110032000c1c5927f001600840208a051d2a2b52008c0030022029400c927f0016010404980d30b020032008c019000649fc228800b140a049456a80410022003600690d48047058c0e04019803226e2010d02d001b07d4006401f8b8601b200ec5750a99006e2e08102800b001404540158eda004e002889a8013123c23840079d2a10c4042400187e60002002c015000a2ee43b4876d0e961d340478359000e21bc00181bd03d2004c04b8530800f0074002c0090ff2001400a81a9123200240018029000d002600280150011001635d8004803317740014005800a010c00d893f00061774809830e800b0054002827b0ed2) (q (ReplayFast.packedGroup 3 0x62a180050006177493f8999000640ac008800500120004001804124fe00340098007028600840e0819f0029001e0078071002e001c51040178ee20e4441e8a22802700940068071002626945178a19144a050c1c8883c802b000c020800d00e20044002800924fe002c00780150b0a288a007c025001d00563b88747003e2882008c005000649fc041400788b600740bd4005804a000c020800908f600040068005000e160c0b381c71d2a286c2c081430712195401081a1081e0f8c07e871d0459001e002804500050016012800d00060104004800701b617744ea91c710661efc0c092c5000a26bc4cf81d4800f) (ReplayFast.packedGroup 0 0x94001800b001a49fc2ee80410012001450c899900e2000451288011849)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31548 : (runProg 6 (evenMask 217) (s31548,get4 s31548 0) p31548).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6299 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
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
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6621 := (m.poolC false [30, 57] [40] 0 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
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
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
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
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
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
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h63 h64 h78 h84 h87 h90 h94 h104 h110 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31548 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3598,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5258,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1573,(R Z6248 u16 16),Z1573,Z1573⟩,⟨(R u113 Z2514 113),(R Z7016 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3843,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1076,(R (R (R Z5571 u63 63) u87 87) u127 127),Z1076,Z1076⟩,⟨(R u107 Z1815 107),Z6454,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2681,(R Z7307 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z354,(R (R Z4587 u63 63) u127 127),Z354,Z354⟩,⟨Z1172,Z5780,Z1172,Z1172⟩,⟨(R Z2044 u104 104),Z6702,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2973,(R Z7458 u94 94),Z2973,Z2973⟩⟩,⟨⟨Z559,Z4895,Z559,Z559⟩,⟨Z1409,Z6024,Z1409,Z1409⟩,⟨(R u43 Z2250 43),Z6886,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3322,(R Z7643 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3654,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z926 90),Z5300,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R (R Z1622 u87 87) u127 127),Z6308,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u49 Z2531 49),(R Z7073 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4040,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1105,Z5673,Z1105,Z1105⟩,⟨Z1867,(R Z6498 u94 94),Z1867,Z1867⟩,⟨(R Z2755 u56 56),(R Z7333 u16 16),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z381,(R (R Z4672 u63 63) u127 127),Z381,Z381⟩,⟨(R u120 Z1242 120),(R (R Z5815 u63 63) u127 127),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R Z2075 u56 56),(R (R Z6770 u16 16) u94 94),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u107 Z3028 107),Z7508,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4971 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u84 Z1444 84),Z6070,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2306 45),Z6933,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3395,Z7663,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1019 84),Z5458,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1659,(R Z6368 u94 94),Z1659,Z1659⟩,⟨(R u49 Z2579 49),(R Z7109 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z281 78),Z4236,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1131,Z5711,Z1131,Z1131⟩,⟨Z1939,Z6560,Z1939,Z1939⟩,⟨Z2777,(R (R Z7367 u16 16) u94 94),Z2777,Z2777⟩⟩,⟨⟨Z455,Z4781,Z455,Z455⟩,⟨(R u90 Z1290 90),Z5860,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R Z2203 u110 110),(R Z6812 u104 104),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z3103 u128 128),Z7573,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z5015,(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1466,Z6118,Z1466,Z1466⟩,⟨(R u45 Z2334 45),(R Z6962 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3488,(R Z7739 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1035 84),(R Z5532 u87 87),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1755,Z6418,Z1755,Z1755⟩,⟨(R (R Z2654 u20 20) u56 56),(R Z7146 u104 104),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z321,(R (R Z4512 u63 63) u127 127),Z321,Z321⟩,⟨Z1154,Z5750,Z1154,Z1154⟩,⟨(R (R Z1990 u104 104) u110 110),(R Z6630 u104 104),(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,⟨(R u120 (R Z2889 u104 104) 120),Z7424,(R u120 (R Z2889 u104 104) 120),(R u120 (R Z2889 u104 104) 120)⟩⟩,⟨⟨(R u78 Z503 78),Z4857,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1357 90),Z5980,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u107 Z2234 107),(R Z6851 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3176,(R Z7602 u94 94),Z3176,Z3176⟩⟩,⟨⟨Z776,Z5048,Z776,Z776⟩,⟨(R Z1513 u94 94),Z6182,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2490 49),Z6979,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3545,(R Z7789 u94 94),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3604,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5269,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1578,(R Z6264 u16 16),Z1578,Z1578⟩,⟨(R u113 Z2518 113),Z7029,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3854,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1093,(R (R (R Z5580 u63 63) u87 87) u127 127),Z1093,Z1093⟩,⟨(R u107 Z1828 107),Z6464,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2694 49),(R Z7320 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z360,Z4604,Z360,Z360⟩,⟨Z1209,(R (R Z5788 u63 63) u127 127),Z1209,Z1209⟩,⟨Z2050,(R Z6722 u94 94),Z2050,Z2050⟩,⟨(R u90 Z2982 90),(R Z7474 u104 104),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4902 u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1413,Z6042,Z1413,Z1413⟩,⟨(R u107 Z2270 107),(R Z6892 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3351,Z7648,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3675,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z958 u20 20),Z5305,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1626,(R Z6328 u104 104),Z1626,Z1626⟩,⟨(R u113 Z2551 113),(R Z7086 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4068 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1109,Z5685,Z1109,Z1109⟩,⟨(R Z1885 u104 104),Z6514,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R Z2760 u56 56),(R Z7340 u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z387,Z4700,Z387,Z387⟩,⟨(R u120 (R u84 Z1246 84) 120),(R (R Z5822 u63 63) u127 127),(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6784 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3045 107),(R (R Z7533 u94 94) u104 104),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4993,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u84 Z1448 84),(R Z6078 u104 104),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2320 109),Z6938,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3417,Z7682,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1023 84),(R (R Z5480 u63 63) u127 127),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1674 u94 94) u128 128),(R Z6380 u104 104),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u113 Z2604 113),Z7113,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4252 u63 63) u127 127),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1140,Z5720,Z1140,Z1140⟩,⟨Z1959,(R (R Z6580 u94 94) u104 104),Z1959,Z1959⟩,⟨Z2787,Z7398,Z2787,Z2787⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4803,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1336 90),(R (R Z5867 u63 63) u127 127),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2212 43),(R Z6820 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3137 109),(R Z7579 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5020 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1472,Z6128,Z1472,Z1472⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6966,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3495,(R Z7772 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1039 84),(R Z5544 u87 87),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1771,(R Z6426 u104 104),Z1771,Z1771⟩,⟨Z2662,(R Z7175 u16 16),Z2662,Z2662⟩⟩,⟨⟨Z331,Z4532,Z331,Z331⟩,⟨Z1158,Z5758,Z1158,Z1158⟩,⟨(R (R Z1995 u104 104) u110 110),Z6640,(R (R Z1995 u104 104) u110 110),(R (R Z1995 u104 104) u110 110)⟩,⟨Z2893,Z7429,Z2893,Z2893⟩⟩,⟨⟨(R u43 Z521 43),Z4865,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1362,Z5992,Z1362,Z1362⟩,⟨(R u107 Z2238 107),Z6856,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),Z7608,(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u78 Z807 78),(R (R Z5056 u63 63) u127 127),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R Z1517 u94 94),Z6204,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2496 49),(R Z6992 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3555,Z7798,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z905 u20 20) u26 26),(R (R Z5284 u63 63) u127 127),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1586,(R Z6280 u16 16),Z1586,Z1586⟩,⟨(R u49 Z2523 49),(R Z7054 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3868,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1097,Z5653,Z1097,Z1097⟩,⟨Z1849,Z6474,Z1849,Z1849⟩,⟨(R u113 Z2714 113),(R Z7324 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z369,Z4624,Z369,Z369⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z5795 u63 63) u127 127),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2056,Z6735,Z2056,Z2056⟩,⟨(R u90 Z2987 90),Z7483,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z608,Z4927,Z608,Z608⟩,⟨Z1432,Z6050,Z1432,Z1432⟩,⟨(R u107 Z2274 107),Z6904,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3372,(R (R Z7654 u94 94) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z970 84),(R (R Z5312 u63 63) u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u64 Z1632 64),Z6340,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2555 113),(R Z7098 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,Z4206,Z247,Z247⟩,⟨Z1113,Z5700,Z1113,Z1113⟩,⟨(R Z1889 u104 104),(R Z6534 u94 94),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2768,(R (R Z7353 u16 16) u94 94),Z2768,Z2768⟩⟩,⟨⟨(R Z402 u104 104),Z4724,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R Z1276 u26 26),(R (R Z5836 u63 63) u127 127),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2175,Z6794,Z2175,Z2175⟩,⟨(R u64 Z3065 64),(R Z7540 u104 104),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u109 Z663 109),Z5002,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u90 Z1452 90),Z6086,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2324 109),Z6944,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3434,(R Z7701 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1027 84),(R (R Z5498 u63 63) u127 127),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6388,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2614 113),Z7129,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4368 u63 63) u127 127),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1145 u94 94),Z5730,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1966,(R Z6592 u94 94),Z1966,Z1966⟩,⟨(R u120 Z2819 120),Z7413,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4818 u87 87),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1343 90),Z5956,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2225 43),(R Z6833 u104 104),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3151 109),Z7592,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z752,Z5029,Z752,Z752⟩,⟨Z1492,Z6140,Z1492,Z1492⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6971,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3501,(R Z7777 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z159,Z3816,Z159,Z159⟩,⟨Z1044,(R (R (R Z5550 u63 63) u87 87) u127 127),Z1044,Z1044⟩,⟨Z1779,Z6434,Z1779,Z1779⟩,⟨(R u120 (R u84 Z2667 84) 120),(R Z7218 u94 94),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨Z344,Z4568,Z344,Z344⟩,⟨Z1162,Z5765,Z1162,Z1162⟩,⟨Z2017,Z6674,Z2017,Z2017⟩,⟨(R u113 Z2934 113),Z7448,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4875 u63 63) u127 127),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1391,(R Z6006 u104 104),Z1391,Z1391⟩,⟨Z2242,(R Z6863 u104 104),Z2242,Z2242⟩,⟨(R u64 Z3277 64),(R Z7619 u104 104),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u78 Z816 78),(R Z5230 u87 87),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1528,Z6218,Z1528,Z1528⟩,⟨(R u113 Z2506 113),(R Z7001 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3575,(R Z7819 u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 (R u84 Z920 84) 90),(R (R Z5291 u63 63) u127 127),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1604,Z6299,Z1604,Z1604⟩,⟨(R u49 Z2527 49),(R Z7065 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4004,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1101,Z5669,Z1101,Z1101⟩,⟨Z1858,Z6482,Z1858,Z1858⟩,⟨(R u113 Z2725 113),(R Z7328 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4644,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u84 Z1238 84),Z5808,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2064,(R Z6742 u104 104),Z2064,Z2064⟩,⟨(R u90 Z2991 90),Z7497,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z615,(R (R Z4936 u63 63) u127 127),Z615,Z615⟩,⟨(R u90 Z1440 90),Z6058,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2278 107),(R Z6919 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3380,(R Z7658 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3694,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z988 u87 87),(R Z5428 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u64 Z1643 64),Z6356,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2575,Z7103,Z2575,Z2575⟩⟩,⟨⟨Z270,Z4220,Z270,Z270⟩,⟨Z1124,(R (R Z5707 u63 63) u127 127),Z1124,Z1124⟩,⟨(R u109 Z1924 109),(R Z6548 u104 104),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2773 120),(R (R Z7363 u16 16) u94 94),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z406,(R (R Z4732 u63 63) u127 127),Z406,Z406⟩,⟨(R u90 Z1283 90),(R (R Z5851 u63 63) u127 127),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2195,Z6806,Z2195,Z2195⟩,⟨(R Z3099 u128 128),(R Z7569 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z5011 u63 63) u127 127),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u84 Z1456 84),Z6096,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6956,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3463,(R (R Z7735 u94 94) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1031 84),(R (R Z5508 u63 63) u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1731,Z6406,Z1731,Z1731⟩,⟨(R (R Z2650 u20 20) u56 56),(R Z7140 u94 94),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨Z308,(R (R (R Z4420 u63 63) u87 87) u127 127),Z308,Z308⟩,⟨Z1150,(R (R Z5742 u63 63) u127 127),Z1150,Z1150⟩,⟨Z1975,Z6616,Z1975,Z1975⟩,⟨(R u120 Z2873 120),Z7418,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4824 u87 87),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1353 90),Z5972,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2229 107),(R Z6842 u104 104),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3169 64),(R Z7598 u94 94),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z767,Z5042,Z767,Z767⟩,⟨Z1506,Z6154,Z1506,Z1506⟩,⟨(R (R (R Z2482 u104 104) u110 110) u128 128),Z6975,(R (R (R Z2482 u104 104) u110 110) u128 128),(R (R (R Z2482 u104 104) u110 110) u128 128)⟩,⟨Z3517,(R (R Z7783 u94 94) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3823,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1063,(R Z5563 u87 87),Z1063,Z1063⟩,⟨Z1784,Z6442,Z1784,Z1784⟩,⟨(R u120 Z2671 120),(R Z7294 u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R Z350 u87 87),Z4580,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1166,(R (R Z5773 u63 63) u127 127),Z1166,Z1166⟩,⟨Z2022,Z6684,Z2022,Z2022⟩,⟨Z2958,(R Z7454 u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u107 Z554 107),Z4886,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1403,Z6014,Z1403,Z1403⟩,⟨(R u43 Z2246 43),(R Z6871 u104 104),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3318,Z7628,Z3318,Z3318⟩⟩,⟨⟨Z820,Z5248,Z820,Z820⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z6240 u16 16),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u113 Z2510 113),(R Z7005 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3599,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5263,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1574,(R Z6256 u16 16),Z1574,Z1574⟩,⟨(R u113 Z2515 113),(R Z7022 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3847,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1089 u87 87),(R Z5574 u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1818 107),Z6456,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2682 49),(R Z7308 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z356,(R (R Z4588 u63 63) u127 127),Z356,Z356⟩,⟨Z1201,(R (R Z5782 u63 63) u127 127),Z1201,Z1201⟩,⟨(R Z2046 u104 104),Z6713,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2975,(R Z7459 u94 94),Z2975,Z2975⟩⟩,⟨⟨Z565,Z4896,Z565,Z565⟩,⟨Z1410,Z6032,Z1410,Z1410⟩,⟨(R u43 Z2251 43),Z6887,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3324,Z7644,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3656,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z927 90),Z5301,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z6314 u94 94),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u49 Z2532 49),Z7078,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4044,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1106,Z5675,Z1106,Z1106⟩,⟨Z1878,(R Z6500 u94 94),Z1878,Z1878⟩,⟨(R Z2756 u56 56),(R (R Z7334 u16 16) u94 94),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z382,Z4676,Z382,Z382⟩,⟨(R u120 Z1243 120),(R (R Z5816 u63 63) u127 127),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2102,(R Z6775 u16 16),Z2102,Z2102⟩,⟨(R u107 Z3033 107),(R Z7522 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4972 u87 87),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1445,Z6072,Z1445,Z1445⟩,⟨(R u45 Z2310 45),Z6934,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3399,Z7665,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1020 84),Z5461,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1668,Z6372,Z1668,Z1668⟩,⟨(R u49 Z2588 49),Z7110,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 Z282 78),Z4244,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1133,Z5714,Z1133,Z1133⟩,⟨Z1943,(R Z6572 u94 94),Z1943,Z1943⟩,⟨Z2778,(R (R Z7368 u16 16) u94 94),Z2778,Z2778⟩⟩,⟨⟨Z459,Z4782,Z459,Z459⟩,⟨Z1293,(R (R Z5861 u63 63) u127 127),Z1293,Z1293⟩,⟨(R Z2204 u110 110),Z6813,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z3104 u128 128),Z7574,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z5016,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1467,Z6120,Z1467,Z1467⟩,⟨(R u45 Z2335 45),Z6963,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3489,(R Z7769 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3795,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1036 84),(R Z5539 u87 87),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1756,Z6420,Z1756,Z1756⟩,⟨(R u120 Z2659 120),Z7147,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z323,Z4514,Z323,Z323⟩,⟨Z1155,(R (R Z5751 u63 63) u127 127),Z1155,Z1155⟩,⟨(R (R Z1991 u104 104) u110 110),(R Z6632 u104 104),(R (R Z1991 u104 104) u110 110),(R (R Z1991 u104 104) u110 110)⟩,⟨(R (R u120 (R Z2890 u104 104) 120) u128 128),(R Z7425 u94 94),(R (R u120 (R Z2890 u104 104) 120) u128 128),(R (R u120 (R Z2890 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4858 u63 63) u127 127),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5984,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2235 107),(R Z6852 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3189,(R Z7603 u94 94),Z3189,Z3189⟩⟩,⟨⟨(R u78 Z804 78),Z5049,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R Z1514 u94 94),Z6184,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u49 Z2491 49),Z6980,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3546,(R Z7791 u94 94),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5270,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1580,(R (R Z6272 u16 16) u104 104),Z1580,Z1580⟩,⟨(R u113 Z2519 113),Z7032,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z182,Z3860,Z182,Z182⟩,⟨(R Z1094 u87 87),(R Z5584 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u107 Z1830 107),Z6466,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2708 113),(R Z7321 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z363,Z4616,Z363,Z363⟩,⟨Z1215,Z5791,Z1215,Z1215⟩,⟨Z2051,(R Z6725 u104 104),Z2051,Z2051⟩,⟨Z2983,(R Z7475 u104 104),Z2983,Z2983⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4903 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1419,Z6044,Z1419,Z1419⟩,⟨(R u107 Z2271 107),(R Z6895 u104 104),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3353,Z7650,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z959 u20 20),(R (R Z5306 u63 63) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1627,Z6332,Z1627,Z1627⟩,⟨(R u113 Z2552 113),Z7091,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4118 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1110,(R (R Z5686 u63 63) u127 127),Z1110,Z1110⟩,⟨(R Z1886 u104 104),Z6518,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u120 Z2762 120),(R Z7341 u16 16),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z390,Z4704,Z390,Z390⟩,⟨(R u120 Z1247 120),(R (R Z5827 u63 63) u127 127),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6787 u104 104),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3052,(R Z7534 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4997,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1449,(R Z6080 u104 104),Z1449,Z1449⟩,⟨(R u109 Z2321 109),(R Z6940 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3418,Z7683,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1024 84),(R (R Z5487 u63 63) u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1675 u94 94) u128 128),Z6382,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2605 113),Z7114,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 Z288 78),Z4328,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1142 u94 94),Z5723,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1962,(R Z6582 u94 94),Z1962,Z1962⟩,⟨(R (R Z2809 u56 56) u63 63),(R Z7402 u94 94),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4812 u63 63) u127 127),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1337 90),(R (R Z5868 u63 63) u127 127),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2214 43),Z6821,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3139 109),Z7584,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z747 u16 16),Z5023,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1473,Z6132,Z1473,Z1473⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6967,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3496,(R Z7773 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1040 84),(R Z5546 u87 87),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1772,(R Z6428 u104 104),Z1772,Z1772⟩,⟨(R u84 Z2663 84),(R (R Z7179 u16 16) u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z333,Z4546,Z333,Z333⟩,⟨Z1159,Z5759,Z1159,Z1159⟩,⟨Z1996,Z6646,Z1996,Z1996⟩,⟨(R u49 Z2902 49),Z7430,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z522 43),Z4866,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1365,(R Z5994 u94 94),Z1365,Z1365⟩,⟨(R u107 Z2239 107),(R Z6857 u104 104),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7612 u104 104),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z809,(R (R Z5221 u63 63) u127 127),Z809,Z809⟩,⟨Z1518,Z6208,Z1518,Z1518⟩,⟨(R u49 Z2499 49),Z6996,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3557,(R Z7803 u104 104),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z906 u20 20),Z5285,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1589,(R Z6284 u16 16),Z1589,Z1589⟩,⟨(R u49 Z2524 49),(R Z7055 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3875,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1098,Z5661,Z1098,Z1098⟩,⟨Z1850,Z6476,Z1850,Z1850⟩,⟨(R u113 Z2718 113),(R Z7325 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z372,Z4628,Z372,Z372⟩,⟨(R Z1225 u56 56),Z5797,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2058,Z6736,Z2058,Z2058⟩,⟨(R u90 Z2988 90),Z7484,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z612,Z4930,Z612,Z612⟩,⟨(R (R Z1434 u20 20) u26 26),Z6052,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u107 Z2275 107),Z6905,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3373,(R Z7655 u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3688,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z971 84),(R Z5419 u87 87),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1636,Z6344,Z1636,Z1636⟩,⟨(R u113 Z2556 113),Z7099,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z263,Z4208,Z263,Z263⟩,⟨Z1114,(R (R Z5701 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1890,(R Z6536 u94 94),Z1890,Z1890⟩,⟨Z2769,(R Z7354 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R Z403 u104 104),(R (R Z4726 u63 63) u127 127),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R Z1278 u26 26),(R (R Z5837 u63 63) u127 127),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2176,(R Z6797 u94 94),Z2176,Z2176⟩,⟨Z3067,Z7561,Z3067,Z3067⟩⟩,⟨⟨(R u109 Z664 109),Z5003,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z6088,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u109 Z2325 109),Z6946,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3436,Z7708,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1028 84),Z5500,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6392,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2626,(R Z7137 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u78 Z293 78),(R Z4384 u87 87),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1146 u94 94),(R (R Z5731 u63 63) u127 127),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1967,(R Z6594 u94 94),Z1967,Z1967⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7414 u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4819 u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1347 90),Z5960,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2226 107),(R Z6839 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3153 u127 127),Z7593,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z755,Z5034,Z755,Z755⟩,⟨Z1503,Z6144,Z1503,Z1503⟩,⟨Z2435,Z6972,Z2435,Z2435⟩,⟨Z3503,(R Z7778 u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3817,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1051,(R (R (R Z5558 u63 63) u87 87) u127 127),Z1051,Z1051⟩,⟨Z1780,Z6436,Z1780,Z1780⟩,⟨Z2668,(R Z7229 u94 94),Z2668,Z2668⟩⟩,⟨⟨(R Z347 u87 87),Z4570,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1163,Z5766,Z1163,Z1163⟩,⟨Z2018,Z6676,Z2018,Z2018⟩,⟨(R u113 Z2937 113),Z7449,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4880,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1397,(R Z6008 u104 104),Z1397,Z1397⟩,⟨(R u43 Z2243 43),Z6865,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3280 64),Z7623,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u78 Z817 78),(R Z5232 u87 87),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1534,Z6220,Z1534,Z1534⟩,⟨(R u113 Z2507 113),(R Z7002 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3581,Z7823,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z921 84),Z5295,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1610,Z6300,Z1610,Z1610⟩,⟨(R u49 Z2528 49),Z7069,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4012,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1102,Z5670,Z1102,Z1102⟩,⟨Z1859,Z6484,Z1859,Z1859⟩,⟨(R u113 Z2726 113),(R Z7329 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4646 u63 63) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u84 Z1239 84),Z5809,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2067,(R Z6758 u104 104),Z2067,Z2067⟩,⟨Z2993,(R Z7503 u94 94),Z2993,Z2993⟩⟩,⟨⟨Z616,Z4960,Z616,Z616⟩,⟨(R u90 (R u84 Z1441 84) 90),Z6062,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨Z2294,(R Z6920 u16 16),Z2294,Z2294⟩,⟨Z3382,Z7660,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1016 84),(R Z5429 u87 87),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1646 u16 16),Z6360,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2576 49),Z7105,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z272 u14 14),Z4224,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1125,Z5708,Z1125,Z1125⟩,⟨(R u109 Z1925 109),Z6550,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2774 120),(R (R (R Z7364 u16 16) u94 94) u104 104),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4749,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1284 90),(R (R Z5852 u63 63) u127 127),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2196,(R Z6809 u94 94),Z2196,Z2196⟩,⟨(R Z3100 u128 128),Z7570,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u78 Z708 78),Z5012,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u84 Z1457 84),(R Z6108 u16 16),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2330 45),Z6959,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3464,(R Z7736 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1032 84),(R Z5521 u87 87),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1742,Z6410,Z1742,Z1742⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z7141 u94 94),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z309,Z4474,Z309,Z309⟩,⟨Z1151,Z5744,Z1151,Z1151⟩,⟨Z1976,Z6620,Z1976,Z1976⟩,⟨(R u120 Z2879 120),Z7419,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u90 Z499 90),(R (R (R Z4825 u63 63) u87 87) u127 127),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5974,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2230 107),(R Z6848 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3171 64),(R (R Z7599 u94 94) u104 104),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z772,Z5044,Z772,Z772⟩,⟨Z1507,Z6156,Z1507,Z1507⟩,⟨(R (R Z2483 u104 104) u110 110),(R Z6976 u104 104),(R (R Z2483 u104 104) u110 110),(R (R Z2483 u104 104) u110 110)⟩,⟨Z3519,(R (R Z7784 u94 94) u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3825,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1064,(R (R (R Z5565 u63 63) u87 87) u127 127),Z1064,Z1064⟩,⟨(R u43 Z1789 43),Z6444,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 (R u84 Z2672 84) 120),(R Z7295 u16 16),(R u120 (R u84 Z2672 84) 120),(R u120 (R u84 Z2672 84) 120)⟩⟩,⟨⟨(R Z351 u87 87),Z4582,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1167,Z5774,Z1167,Z1167⟩,⟨Z2038,Z6690,Z2038,Z2038⟩,⟨(R Z2968 u26 26),(R (R Z7455 u94 94) u104 104),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u107 Z556 107),Z4887,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1404,Z6016,Z1404,Z1404⟩,⟨(R u43 Z2247 43),(R Z6872 u104 104),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3319,Z7633,Z3319,Z3319⟩⟩,⟨⟨Z828,Z5249,Z828,Z828⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z6242 u16 16),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u113 Z2511 113),(R Z7006 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3601,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5267 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1575,(R (R Z6258 u16 16) u94 94),Z1575,Z1575⟩,⟨(R u113 Z2516 113),(R Z7023 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z178,Z3848,Z178,Z178⟩,⟨(R Z1090 u87 87),(R Z5578 u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1819 107),(R Z6458 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2687 49),(R (R Z7311 u16 16) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z357,Z4592,Z357,Z357⟩,⟨Z1203,Z5786,Z1203,Z1203⟩,⟨(R Z2047 u104 104),Z6718,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u90 Z2976 90),Z7464,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z579,(R (R Z4897 u63 63) u127 127),Z579,Z579⟩,⟨Z1411,Z6036,Z1411,Z1411⟩,⟨(R u43 Z2252 43),Z6888,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3326,Z7645,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3671,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,(R (R Z5302 u63 63) u127 127),Z936,Z936⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z6316 u94 94),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2549 113),Z7082,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4046 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1107,Z5678,Z1107,Z1107⟩,⟨Z1879,Z6506,Z1879,Z1879⟩,⟨(R Z2757 u56 56),(R Z7336 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z384,(R (R Z4690 u63 63) u127 127),Z384,Z384⟩,⟨(R u84 Z1244 84),Z5818,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6780,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3035 107),(R Z7531 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4977 u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1446,Z6074,Z1446,Z1446⟩,⟨(R u45 Z2312 45),Z6936,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3412,Z7678,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1021 84),(R (R Z5463 u63 63) u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1672 u94 94),Z6374,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2602 113),Z7111,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 Z284 78),Z4246,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1134,Z5715,Z1134,Z1134⟩,⟨Z1955,(R Z6574 u94 94),Z1955,Z1955⟩,⟨Z2780,(R Z7370 u16 16),Z2780,Z2780⟩⟩,⟨⟨Z463,(R (R Z4783 u63 63) u127 127),Z463,Z463⟩,⟨Z1306,(R (R Z5862 u63 63) u127 127),Z1306,Z1306⟩,⟨(R Z2206 u110 110),Z6814,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3105,Z7575,Z3105,Z3105⟩⟩,⟨⟨Z724,Z5018,Z724,Z724⟩,⟨Z1468,Z6122,Z1468,Z1468⟩,⟨(R u45 Z2337 45),Z6964,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3491,(R (R Z7770 u94 94) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3797,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1037 84),(R (R (R Z5541 u63 63) u87 87) u127 127),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1768,Z6422,Z1768,Z1768⟩,⟨(R u120 Z2660 120),(R Z7152 u104 104),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z326,Z4520,Z326,Z326⟩,⟨Z1156,(R (R Z5752 u63 63) u127 127),Z1156,Z1156⟩,⟨(R (R Z1993 u104 104) u110 110),Z6634,(R (R Z1993 u104 104) u110 110),(R (R Z1993 u104 104) u110 110)⟩,⟨(R (R u120 (R Z2891 u104 104) 120) u128 128),Z7426,(R (R u120 (R Z2891 u104 104) 120) u128 128),(R (R u120 (R Z2891 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u90 Z505 90),Z4861,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5986,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2236 107),(R Z6853 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7606 u104 104),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u78 Z805 78),(R (R Z5050 u63 63) u127 127),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R Z1515 u94 94),Z6188,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2492 49),(R Z6983 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3547,(R Z7792 u94 94),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3618,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z883,Z5271,Z883,Z883⟩,⟨Z1583,(R Z6276 u16 16),Z1583,Z1583⟩,⟨(R u113 Z2521 113),Z7040,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3861,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1095,(R (R (R Z5585 u63 63) u87 87) u127 127),Z1095,Z1095⟩,⟨Z1833,Z6468,Z1833,Z1833⟩,⟨(R u113 Z2712 113),(R Z7322 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z365,(R (R Z4618 u63 63) u127 127),Z365,Z365⟩,⟨(R Z1222 u20 20),Z5793,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2053,(R Z6732 u16 16),Z2053,Z2053⟩,⟨Z2984,Z7479,Z2984,Z2984⟩⟩,⟨⟨(R Z590 u16 16),(R Z4923 u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1420,Z6046,Z1420,Z1420⟩,⟨(R u107 Z2272 107),Z6897,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3357,(R Z7652 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3682,Z35,Z35⟩,⟨(R Z960 u20 20),Z5310,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u64 Z1629 64),Z6334,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2553 113),Z7095,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4120 u63 63) u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1111,(R (R Z5692 u63 63) u127 127),Z1111,Z1111⟩,⟨Z1887,Z6524,Z1887,Z1887⟩,⟨(R u120 Z2763 120),(R (R Z7344 u16 16) u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z391,(R (R Z4706 u63 63) u127 127),Z391,Z391⟩,⟨Z1254,(R (R Z5831 u63 63) u127 127),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6789,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u64 Z3057 64),(R Z7535 u94 94),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u109 Z657 109),Z5000,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u90 (R u84 Z1450 84) 90),Z6082,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u109 Z2322 109),Z6941,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3432,(R Z7688 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1025 84),(R (R Z5493 u63 63) u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R Z1677 u94 94) u128 128),Z6384,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u113 Z2612 113),Z7116,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z289,Z4332,Z289,Z289⟩,⟨(R Z1143 u94 94),(R (R Z5724 u63 63) u127 127),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1964,(R Z6586 u94 94),Z1964,Z1964⟩,⟨(R Z2810 u56 56),Z7411,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4816 u87 87),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1341 90),(R (R Z5872 u63 63) u127 127),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2216 43),(R Z6823 u104 104),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3141 109),(R Z7588 u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z748 u16 16),Z5026,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1477,(R Z6134 u94 94),Z1477,Z1477⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6968,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3498,(R Z7774 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3813,Z139,Z139⟩,⟨(R u84 Z1041 84),(R Z5548 u87 87),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1774,Z6430,Z1774,Z1774⟩,⟨(R u84 Z2664 84),(R Z7184 u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z335,(R (R Z4550 u63 63) u127 127),Z335,Z335⟩,⟨Z1160,(R (R Z5760 u63 63) u127 127),Z1160,Z1160⟩,⟨Z2000,Z6648,Z2000,Z2000⟩,⟨(R u113 Z2924 113),Z7432,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4867 u63 63) u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1371,(R Z5996 u94 94),Z1371,Z1371⟩,⟨(R u107 Z2240 107),Z6858,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R (R Z3210 u94 94) u110 110) u128 128),Z7613,(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R (R Z3210 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u78 Z814 78),(R Z5225 u87 87),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1521,(R Z6212 u104 104),Z1521,Z1521⟩,⟨(R u49 Z2502 49),Z6997,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3559,(R Z7805 u104 104),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z907 u20 20) u26 26),Z5289,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1599,Z6296,Z1599,Z1599⟩,⟨(R u49 Z2525 49),(R Z7056 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z189,Z3881,Z189,Z189⟩,⟨Z1099,(R (R Z5662 u63 63) u127 127),Z1099,Z1099⟩,⟨Z1853,Z6478,Z1853,Z1853⟩,⟨(R u113 Z2719 113),(R (R Z7326 u16 16) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4632,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z5801 u63 63) u127 127),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2060,Z6738,Z2060,Z2060⟩,⟨Z2989,Z7489,Z2989,Z2989⟩⟩,⟨⟨Z613,Z4931,Z613,Z613⟩,⟨(R (R Z1435 u20 20) u26 26),Z6054,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u107 Z2276 107),(R Z6908 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3375,(R Z7656 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3690,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z972 84),(R Z5420 u87 87),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u64 Z1638 64),Z6350,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2557 113),Z7100,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z268 u14 14),Z4212,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1115,Z5705,Z1115,Z1115⟩,⟨(R u45 Z1892 45),Z6540,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2771 120),(R Z7358 u16 16),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z404 u104 104),(R (R Z4728 u63 63) u127 127),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R Z1279 u26 26),(R (R Z5842 u63 63) u127 127),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2177,Z6798,Z2177,Z2177⟩,⟨(R u64 Z3070 64),Z7567,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u78 Z698 78),Z5007,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z6092,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u109 Z2326 109),Z6947,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3460,(R Z7719 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1029 84),(R (R Z5502 u63 63) u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6402,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2628,(R Z7138 u94 94),Z2628,Z2628⟩⟩,⟨⟨Z296,(R Z4404 u87 87),Z296,Z296⟩,⟨(R Z1147 u94 94),(R (R Z5737 u63 63) u127 127),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1968,(R Z6596 u94 94),Z1968,Z1968⟩,⟨(R u120 Z2867 120),Z7415,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4821 u87 87),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1348 90),Z5964,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2227 107),Z6840,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3158,Z7595,Z3158,Z3158⟩⟩,⟨⟨Z756,(R (R Z5035 u63 63) u127 127),Z756,Z756⟩,⟨Z1504,(R Z6148 u104 104),Z1504,Z1504⟩,⟨(R u64 Z2449 64),(R Z6973 u94 94),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3505,(R Z7779 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3818,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1057,(R Z5559 u87 87),Z1057,Z1057⟩,⟨Z1781,Z6438,Z1781,Z1781⟩,⟨(R u84 Z2669 84),(R Z7257 u94 94),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z348,Z4572,Z348,Z348⟩,⟨Z1164,(R (R Z5767 u63 63) u127 127),Z1164,Z1164⟩,⟨Z2020,Z6680,Z2020,Z2020⟩,⟨Z2942,Z7451,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z548 107),Z4881,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1398,Z6010,Z1398,Z1398⟩,⟨(R u43 Z2244 43),(R Z6869 u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3283 64),Z7625,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u78 Z818 78),(R Z5233 u87 87),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z6234 u16 16),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u113 Z2508 113),(R (R Z7003 u94 94) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3582,(R Z7833 u104 104),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 (R u84 Z923 84) 90),Z5296,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R (R Z1620 u87 87) u127 127),Z6302,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2529 49),Z7070,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4020,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1103,(R (R Z5671 u63 63) u127 127),Z1103,Z1103⟩,⟨Z1862,Z6486,Z1862,Z1862⟩,⟨Z2734,(R Z7330 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4648 u63 63) u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u120 (R u84 Z1240 84) 120),(R (R Z5810 u63 63) u127 127),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R Z2070 u56 56),(R Z6766 u16 16),(R Z2070 u56 56),(R Z2070 u56 56)⟩,⟨Z2999,Z7504,Z2999,Z2999⟩⟩,⟨⟨Z617,Z4961,Z617,Z617⟩,⟨(R u90 Z1442 90),(R Z6066 u94 94),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 Z2299 45),(R (R Z6923 u16 16) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3388,(R Z7661 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1017 84),(R (R (R Z5430 u63 63) u87 87) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1656,Z6364,Z1656,Z1656⟩,⟨(R u49 Z2577 49),Z7107,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z273 u14 14),Z4232,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1127,Z5709,Z1127,Z1127⟩,⟨(R u109 Z1930 109),Z6554,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2775 120),(R (R Z7365 u16 16) u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4750 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1286 90),Z5854,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2201,Z6810,Z2201,Z2201⟩,⟨(R Z3101 u128 128),Z7571,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z5013,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1458,Z6112,Z1458,Z1458⟩,⟨(R u45 Z2331 45),Z6960,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3465,(R Z7737 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1033 84),(R Z5522 u87 87),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1748,(R Z6414 u94 94),Z1748,Z1748⟩,⟨(R Z2652 u20 20),(R Z7142 u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z310,Z4480,Z310,Z310⟩,⟨Z1152,Z5745,Z1152,Z1152⟩,⟨Z1979,Z6621,Z1979,Z1979⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),Z7420,(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u90 Z501 90),Z4847,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5976,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2232 107),(R Z6849 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3173 64),(R Z7600 u94 94),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z773,Z5045,Z773,Z773⟩,⟨Z1509,Z6160,Z1509,Z1509⟩,⟨(R (R Z2484 u110 110) u128 128),Z6977,(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,⟨Z3521,(R Z7787 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z172,Z3830,Z172,Z172⟩,⟨Z1065,(R Z5569 u87 87),Z1065,Z1065⟩,⟨(R u43 Z1802 43),Z6450,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u120 (R u84 Z2673 84) 120),(R (R Z7298 u16 16) u94 94),(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4585 u63 63) u127 127),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1168,Z5777,Z1168,Z1168⟩,⟨Z2041,Z6694,Z2041,Z2041⟩,⟨(R Z2971 u26 26),(R Z7456 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4888 u63 63) u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1407,Z6020,Z1407,Z1407⟩,⟨(R u43 Z2248 43),Z6874,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3320,(R Z7634 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5253,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z6244 u16 16),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u113 Z2512 113),(R Z7007 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3602,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5268,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1577,(R (R Z6260 u16 16) u94 94),Z1577,Z1577⟩,⟨(R u113 Z2517 113),Z7027,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3849,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1091 u87 87),(R Z5579 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1827 107),(R Z6460 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2688 49),(R Z7317 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z359,Z4596,Z359,Z359⟩,⟨Z1204,(R (R Z5787 u63 63) u127 127),Z1204,Z1204⟩,⟨Z2048,Z6719,Z2048,Z2048⟩,⟨(R u90 Z2979 90),(R Z7468 u104 104),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z586 u16 16),Z4901,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1412,(R Z6040 u16 16),Z1412,Z1412⟩,⟨(R u107 Z2269 107),Z6889,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3328,Z7647,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3672,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z957 u20 20),Z5304,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1625,Z6320,Z1625,Z1625⟩,⟨(R u113 Z2550 113),Z7083,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4048 u63 63) u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1108,(R (R Z5679 u63 63) u127 127),Z1108,Z1108⟩,⟨(R Z1884 u104 104),Z6508,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2759,(R Z7339 u16 16),Z2759,Z2759⟩⟩,⟨⟨Z385,(R (R Z4692 u63 63) u127 127),Z385,Z385⟩,⟨(R u120 (R u84 Z1245 84) 120),Z5820,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6781,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3041 107),(R Z7532 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z4978 u63 63) u87 87) u127 127),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u84 Z1447 84),Z6076,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2319 109),(R Z6937 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3413,Z7680,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1022 84),(R (R Z5472 u63 63) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1673 u94 94) u128 128),Z6376,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2603 113),(R Z7112 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z285,Z4248,Z285,Z285⟩,⟨Z1137,(R (R Z5716 u63 63) u127 127),Z1137,Z1137⟩,⟨Z1956,(R Z6576 u94 94),Z1956,Z1956⟩,⟨Z2785,(R Z7373 u16 16),Z2785,Z2785⟩⟩,⟨⟨Z474,(R Z4799 u87 87),Z474,Z474⟩,⟨(R u90 Z1335 90),Z5866,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2210 43),Z6815,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u45 Z3115 45),Z7576,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z736,Z5019,Z736,Z736⟩,⟨Z1471,Z6124,Z1471,Z1471⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6965 u104 104),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3493,(R Z7771 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1038 84),(R Z5542 u87 87),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1769,Z6424,Z1769,Z1769⟩,⟨(R u120 (R u84 Z2661 84) 120),Z7167,(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨Z330,Z4524,Z330,Z330⟩,⟨Z1157,Z5756,Z1157,Z1157⟩,⟨(R Z1994 u110 110),Z6638,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R (R u120 (R Z2892 u104 104) 120) u128 128),(R Z7428 u104 104),(R (R u120 (R Z2892 u104 104) 120) u128 128),(R (R u120 (R Z2892 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u43 Z519 43),Z4863,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1360,Z5990,Z1360,Z1360⟩,⟨(R u107 Z2237 107),(R Z6854 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),Z7607,(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u78 Z806 78),(R (R Z5055 u63 63) u127 127),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R Z1516 u94 94),(R Z6198 u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2495 49),(R Z6986 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3553,(R Z7797 u104 104),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z904 u20 20) u26 26),(R (R Z5276 u63 63) u127 127),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1584,(R Z6278 u16 16),Z1584,Z1584⟩,⟨Z2522,Z7041,Z2522,Z2522⟩⟩,⟨⟨Z185,Z3866,Z185,Z185⟩,⟨Z1096,(R (R (R Z5586 u63 63) u87 87) u127 127),Z1096,Z1096⟩,⟨Z1837,(R Z6472 u104 104),Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R (R Z7323 u16 16) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z366,(R (R Z4620 u63 63) u127 127),Z366,Z366⟩,⟨(R (R Z1223 u20 20) u56 56),Z5794,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2054,Z6733,Z2054,Z2054⟩,⟨(R u90 Z2985 90),Z7481,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R Z591 u16 16),Z4926,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1423,Z6048,Z1423,Z1423⟩,⟨(R u107 Z2273 107),Z6898,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3359,(R Z7653 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3683,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z962,(R (R Z5311 u63 63) u127 127),Z962,Z962⟩,⟨Z1630,Z6336,Z1630,Z1630⟩,⟨(R u113 Z2554 113),Z7097,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4200 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1112,Z5699,Z1112,Z1112⟩,⟨(R Z1888 u104 104),Z6526,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u120 Z2764 120),(R Z7345 u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z393,(R (R Z4708 u63 63) u127 127),Z393,Z393⟩,⟨(R Z1275 u26 26),Z5835,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2155,Z6793,Z2155,Z2155⟩,⟨(R u64 Z3063 64),(R Z7536 u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z5001 u63 63) u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u90 Z1451 90),Z6084,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2323 109),Z6942,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3433,(R (R Z7699 u94 94) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1026 84),Z5494,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6386,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2613 113),(R Z7128 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4366 u63 63) u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1144,Z5725,Z1144,Z1144⟩,⟨Z1965,(R Z6588 u94 94),Z1965,Z1965⟩,⟨(R u120 Z2816 120),Z7412,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4817 u87 87),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1342 90),Z5903,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2223 43),Z6826,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3150 109),Z7589,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z5028 u63 63) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1490,(R Z6136 u94 94),Z1490,Z1490⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6969,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3500,(R (R Z7776 u94 94) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3814,Z141,Z141⟩,⟨Z1042,(R Z5549 u87 87),Z1042,Z1042⟩,⟨Z1778,Z6432,Z1778,Z1778⟩,⟨(R u120 Z2665 120),Z7215,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z341,(R (R Z4552 u63 63) u127 127),Z341,Z341⟩,⟨Z1161,Z5761,Z1161,Z1161⟩,⟨Z2006,(R Z6658 u104 104),Z2006,Z2006⟩,⟨(R u113 Z2928 113),(R Z7444 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4874,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1385,Z6000,Z1385,Z1385⟩,⟨(R u107 Z2241 107),Z6860,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3276 64),(R Z7618 u104 104),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u78 Z815 78),(R Z5227 u87 87),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1523,Z6216,Z1523,Z1523⟩,⟨(R u49 Z2505 49),Z6999,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3561,Z7808,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z908 u26 26),Z5290,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1601,Z6298,Z1601,Z1601⟩,⟨(R u49 Z2526 49),(R (R Z7062 u16 16) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z194,Z3888,Z194,Z194⟩,⟨Z1100,Z5667,Z1100,Z1100⟩,⟨Z1856,Z6480,Z1856,Z1856⟩,⟨(R u113 Z2720 113),(R Z7327 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4640,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z5806 u63 63) u127 127),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2062,(R Z6739 u94 94),Z2062,Z2062⟩,⟨(R u90 Z2990 90),(R Z7492 u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z614,Z4935,Z614,Z614⟩,⟨(R (R Z1439 u20 20) u26 26),Z6056,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u107 Z2277 107),(R Z6917 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3378,(R Z7657 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,(R Z5421 u87 87),Z982,Z982⟩,⟨(R u64 Z1640 64),Z6352,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2558 113),Z7102,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z269 u14 14),Z4216,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1122,(R (R Z5706 u63 63) u127 127),Z1122,Z1122⟩,⟨(R u109 Z1918 109),Z6542,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2772 120),(R (R Z7362 u16 16) u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z4730 u63 63) u127 127),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u90 Z1281 90),(R (R Z5846 u63 63) u127 127),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2178,(R Z6800 u104 104),Z2178,Z2178⟩,⟨Z3076,Z7568,Z3076,Z3076⟩⟩,⟨⟨(R u78 Z699 78),Z5009,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u90 Z1455 90),Z6094,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2327 109),(R Z6950 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3462,(R Z7733 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3764,Z88,Z88⟩,⟨(R u84 Z1030 84),(R (R Z5507 u63 63) u127 127),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6404,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2642,(R (R Z7139 u94 94) u104 104),Z2642,Z2642⟩⟩,⟨⟨Z300,(R (R (R Z4418 u63 63) u87 87) u127 127),Z300,Z300⟩,⟨Z1149,Z5741,Z1149,Z1149⟩,⟨Z1969,Z6612,Z1969,Z1969⟩,⟨(R u120 Z2870 120),(R Z7417 u104 104),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4823 u87 87),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1349 90),(R Z5968 u16 16),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2228 107),Z6841,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3162 64),(R Z7597 u94 94),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩,⟨⟨Z758,(R (R Z5041 u63 63) u127 127),Z758,Z758⟩,⟨Z1505,Z6152,Z1505,Z1505⟩,⟨(R Z2457 u16 16),Z6974,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3506,(R (R Z7782 u94 94) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3821,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1058,(R Z5561 u87 87),Z1058,Z1058⟩,⟨Z1782,Z6440,Z1782,Z1782⟩,⟨(R u84 Z2670 84),(R Z7261 u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z349 u87 87),Z4578,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1165,Z5768,Z1165,Z1165⟩,⟨Z2021,Z6682,Z2021,Z2021⟩,⟨Z2946,(R Z7453 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4882 u63 63) u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1399,Z6012,Z1399,Z1399⟩,⟨(R u43 Z2245 43),(R Z6870 u104 104),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 (R Z3290 u56 56) 64),Z7627,(R u64 (R Z3290 u56 56) 64),(R u64 (R Z3290 u56 56) 64)⟩⟩,⟨⟨(R u78 Z819 78),(R (R (R Z5234 u63 63) u87 87) u127 127),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R Z1541 u26 26),(R Z6236 u16 16),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u113 Z2509 113),(R Z7004 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3653,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 (R u84 Z924 84) 90),(R (R Z5297 u63 63) u127 127),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R Z1621 u127 127),Z6304,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2530 49),Z7072,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4032,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1104,Z5672,Z1104,Z1104⟩,⟨Z1863,Z6488,Z1863,Z1863⟩,⟨Z2754,(R Z7332 u16 16),Z2754,Z2754⟩⟩,⟨⟨Z380,(R (R Z4670 u63 63) u127 127),Z380,Z380⟩,⟨Z1241,Z5814,Z1241,Z1241⟩,⟨(R Z2074 u56 56),(R Z6769 u16 16),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u43 Z3009 43),(R Z7506 u104 104),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z618,(R (R Z4965 u63 63) u127 127),Z618,Z618⟩,⟨(R u90 Z1443 90),(R Z6068 u94 94),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2301 45),(R Z6928 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3392,Z7662,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1018 84),(R (R Z5453 u63 63) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1657,(R Z6366 u94 94),Z1657,Z1657⟩,⟨(R u49 Z2578 49),Z7108,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u78 Z275 78),Z4234,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1128,Z5710,Z1128,Z1128⟩,⟨(R u109 Z1931 109),Z6558,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2776 120),(R (R Z7366 u16 16) u94 94),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4774,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1287 90),(R (R Z5856 u63 63) u127 127),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2202 u110 110),Z6811,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3102,(R Z7572 u104 104),Z3102,Z3102⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),Z5014,(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨(R u84 Z1459 84),Z6116,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u45 Z2332 45),Z6961,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3467,(R Z7738 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1034 84),(R (R (R Z5531 u63 63) u87 87) u127 127),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1754,(R Z6416 u94 94),Z1754,Z1754⟩,⟨(R (R Z2653 u20 20) u56 56),Z7145,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨Z320,Z4496,Z320,Z320⟩,⟨Z1153,(R (R Z5746 u63 63) u127 127),Z1153,Z1153⟩,⟨Z1988,Z6624,Z1988,Z1988⟩,⟨(R (R u120 Z2888 120) u128 128),Z7421,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4848 u63 63) u127 127),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5978,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2233 107),(R (R Z6850 u94 94) u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 Z3174 64),(R Z7601 u94 94),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z774,(R (R Z5046 u63 63) u127 127),Z774,Z774⟩,⟨Z1510,Z6162,Z1510,Z1510⟩,⟨(R (R (R Z2485 u104 104) u110 110) u128 128),Z6978,(R (R (R Z2485 u104 104) u110 110) u128 128),(R (R (R Z2485 u104 104) u110 110) u128 128)⟩,⟨Z3540,(R Z7788 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3842,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1067,(R Z5570 u87 87),Z1067,Z1067⟩,⟨Z1807,Z6452,Z1807,Z1807⟩,⟨(R u84 Z2674 84),(R Z7303 u16 16),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z353,(R (R Z4586 u63 63) u127 127),Z353,Z353⟩,⟨Z1169,(R (R Z5778 u63 63) u127 127),Z1169,Z1169⟩,⟨(R Z2043 u104 104),Z6696,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R Z2972 u26 26),(R Z7457 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4893 u63 63) u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1408,Z6022,Z1408,Z1408⟩,⟨(R u43 Z2249 43),Z6879,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3321,Z7639,Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5257 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1572,(R Z6246 u16 16),Z1572,Z1572⟩,⟨(R u113 Z2513 113),Z7012,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3591⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31548 ok31548)
