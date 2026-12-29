import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s38701 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 120525) (lf 7330463102296078) (lf 3589)) (node (lf 7610840062175368) (lf 217441) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 15718443571) (lf 7470927055968280) (lf 15718443571) (lf 15718443571)) (node (lf 28105348749) (lf 8458842824288314) (lf 28105348749) (lf 28105348749))) (node (node (lf 9808654857) (lf 6705586425683814452) (lf 13491071125540) (lf 9808654857)) (node (lf 84517) (lf 15419375140888) (lf 84517) (lf 84517)) (node (lf 5622748059043647512) (lf 13765120649246) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 30253879953) (lf 14523737072652) (lf 30253879953) (lf 30253879953))) (node (node (lf 73231) (lf 208131) (lf 8174890991509540) (lf 73231)) (node (lf 31321313957) (lf 14595423774792) (lf 31321313957) (lf 31321313957)) (node (lf 8471211551) (lf 8738940997632040) (lf 8471211551) (lf 8471211551)) (node (lf 59093657) (lf 6625950216243208) (lf 59093657) (lf 59093657))) (node (node (lf 7088659) (lf 211253) (lf 7331292299425840) (lf 7088659)) (node (lf 44912271) (lf 14175560034320) (lf 44912271) (lf 44912271)) (node (lf 7473132551373956) (lf 16518473613364) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64344805) (lf 16376747056140) (lf 64344805) (lf 64344805)))) (node (node (node (lf 99975) (lf 12885191691914318) (lf 12940775290900) (lf 99975)) (node (lf 42284693) (lf 204143) (lf 42284693) (lf 42284693)) (node (lf 15717386773) (lf 7893826718952472) (lf 15717386773) (lf 15717386773)) (node (lf 32132931275) (lf 7473268886903872) (lf 32132931275) (lf 32132931275))) (node (node (lf 27017941637) (lf 65400551) (lf 16790411339818) (lf 27017941637)) (node (lf 30645766788) (lf 13426111840296) (lf 30645766788) (lf 30645766788)) (node (lf 17067308306584) (lf 8457052359783454) (lf 17067308306584) (lf 17067308306584)) (node (lf 6128983214411523140) (lf 16795915315236) (lf 6128983214411523140) (lf 6128983214411523140))) (node (node (lf 27824823947) (lf 206095) (lf 7331428127767588) (lf 27824823947)) (node (lf 10488934528992266) (lf 16522768597027) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 50163359) (lf 7893829403307052) (lf 50163359) (lf 50163359)) (node (lf 108235) (lf 8174887233413128) (lf 108235) (lf 108235))) (node (node (lf 9716666117399556) (lf 203071) (lf 6909080904955960) (lf 9716666117399556)) (node (lf 8737020457) (lf 7050087903559696) (lf 8737020457) (lf 8737020457)) (node (lf 9816541705) (lf 17070915889204) (lf 9816541705) (lf 9816541705)) (node (lf 64869095) (lf 6274519346467852) (lf 64869095) (lf 64869095)))) (node (node (node (lf 37032581) (lf 29679185) (lf 6274520420209684) (lf 37032581)) (node (lf 81439) (lf 214393) (lf 81439) (lf 81439)) (node (lf 24878343831) (lf 8457463871340568) (lf 24878343831) (lf 24878343831)) (node (lf 10892382737) (lf 8458432386473032) (lf 10892382737) (lf 10892382737))) (node (node (lf 4794436536768141323) (lf 33484559033) (lf 13493755480120) (lf 4794436536768141323)) (node (lf 6587436581) (lf 17065547171372) (lf 6587436581) (lf 6587436581)) (node (lf 25416263339) (lf 7473126884546590) (lf 25416263339) (lf 25416263339)) (node (lf 60999) (lf 14527776202812) (lf 60999) (lf 60999))) (node (node (lf 9575649051678728) (lf 220441) (lf 6274935689863210) (lf 9575649051678728)) (node (lf 6588484109) (lf 10877018323984) (lf 6588484109) (lf 6588484109)) (node (lf 25954187937) (lf 8738941534502956) (lf 25954187937) (lf 25954187937)) (node (lf 59089056) (lf 7331424369671176) (lf 59089056) (lf 59089056))) (node (node (lf 41759383) (lf 211273) (lf 8388199470112828) (lf 41759383)) (node (lf 46488233) (lf 8458287431325712) (lf 46488233) (lf 46488233)) (node (lf 28104297097) (lf 8739492632498230) (lf 28104297097) (lf 28104297097)) (node (lf 6489131342348980264) (lf 8597100238495756) (lf 6489131342348980264) (lf 6489131342348980264)))) (node (node (node (lf 37556871) (lf 63283889) (lf 8597651068055572) (lf 37556871)) (node (lf 42286737) (lf 14044983498768) (lf 42286737) (lf 42286737)) (node (lf 16255315509) (lf 8459662894612504) (lf 16255315509) (lf 16255315509)) (node (lf 28105874121) (lf 8740320487450702) (lf 28105874121) (lf 28105874121))) (node (node (lf 9432437527680004) (lf 122046) (lf 6626091413294116) (lf 9432437527680004)) (node (lf 14107828777) (lf 17068650459190) (lf 14107828777) (lf 14107828777)) (node (lf 11122667829094444) (lf 7048716735240232) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 25473621) (lf 11015016163336) (lf 25473621) (lf 25473621))) (node (node (lf 28089588361) (lf 204071) (lf 8386822664648746) (lf 28089588361)) (node (lf 46488205) (lf 8737288508952592) (lf 46488205) (lf 46488205)) (node (lf 102083) (lf 13218583964724) (lf 102083) (lf 102083)) (node (lf 117443) (lf 5780426305054732) (lf 117443) (lf 117443))) (node (node (lf 9857679021583380) (lf 212309) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 15450531347) (lf 7258858749180952) (lf 15450531347) (lf 15450531347)) (node (lf 53843595) (lf 8738943413551162) (lf 53843595) (lf 53843595)) (node (lf 8742248285587656) (lf 11703823127566) (lf 8742248285587656) (lf 8742248285587656))))) (node (node (node (node (lf 5639) (lf 63294157) (lf 6909075267811342) (lf 5639)) (node (lf 7612490269927560) (lf 197987) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 7126927893) (lf 12527360043032) (lf 7126927893) (lf 7126927893)) (node (lf 54893253) (lf 8742241948459066) (lf 54893253) (lf 54893253))) (node (node (lf 4758337233298133510) (lf 64349909) (lf 16789606033444) (lf 4758337233298133510)) (node (lf 13569905189) (lf 26213902366) (lf 13569905189) (lf 13569905189)) (node (lf 25952612009) (lf 15414394382366) (lf 25952612009) (lf 25952612009)) (node (lf 8458639374389392) (lf 14525079779342) (lf 8458639374389392) (lf 8458639374389392))) (node (node (lf 10611334667) (lf 222127) (lf 7330603494040612) (lf 10611334667)) (node (lf 31319216777) (lf 14183643782220) (lf 31319216777) (lf 31319216777)) (node (lf 50691771) (lf 8741140020903976) (lf 50691771) (lf 50691771)) (node (lf 8741146621743256) (lf 8596275067897864) (lf 8741146621743256) (lf 8741146621743256))) (node (node (lf 47001235) (lf 213303) (lf 7331429738380336) (lf 47001235)) (node (lf 62740111) (lf 6767925729979408) (lf 62740111) (lf 62740111)) (node (lf 101959) (lf 14595394670644) (lf 101959) (lf 101959)) (node (lf 117445) (lf 6274107029604364) (lf 117445) (lf 117445)))) (node (node (node (lf 13351210519684) (lf 63299279) (lf 16789066016788) (lf 13351210519684)) (node (lf 49624725) (lf 216433) (lf 49624725) (lf 49624725)) (node (lf 8470687283) (lf 7049676660438040) (lf 8470687283) (lf 8470687283)) (node (lf 16383207118022) (lf 8458843629594688) (lf 16383207118022) (lf 16383207118022))) (node (node (lf 27022140041) (lf 126647) (lf 13080364874800) (lf 27022140041)) (node (lf 10351222039006754) (lf 23103039532) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 8471737907) (lf 7261196016713758) (lf 8471737907) (lf 8471737907)) (node (lf 29181184661) (lf 14524550246442) (lf 29181184661) (lf 29181184661))) (node (node (lf 7258857692533894) (lf 216337) (lf 8599302482993188) (lf 7258857692533894)) (node (lf 10492234942923786) (lf 17074693664880) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 8740698673) (lf 7049679344792620) (lf 8740698673) (lf 8740698673)) (node (lf 25475669) (lf 6627324605788168) (lf 25475669) (lf 25475669))) (node (node (lf 40184453) (lf 213313) (lf 8597930777802808) (lf 40184453)) (node (lf 15183667757) (lf 7894512839983120) (lf 15183667757) (lf 15183667757)) (node (lf 14112033289) (lf 6768205708162102) (lf 14112033289) (lf 14112033289)) (node (lf 62770855) (lf 6907838048785420) (lf 62770855) (lf 62770855)))) (node (node (node (lf 39131781) (lf 29676081) (lf 8596688995374100) (lf 39131781)) (node (lf 10069198377856014) (lf 221561) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 24878337687) (lf 8458013627158552) (lf 24878337687) (lf 24878337687)) (node (lf 13040392777) (lf 8459669337063496) (lf 13040392777) (lf 13040392777))) (node (node (lf 53287563) (lf 17144231342264) (lf 13494292351036) (lf 53287563)) (node (lf 6587436553) (lf 26222821428) (lf 6587436553) (lf 6587436553)) (node (lf 25684694683) (lf 7895476791712798) (lf 25684694683) (lf 25684694683)) (node (lf 111315) (lf 5990982246471688) (lf 111315) (lf 111315))) (node (node (lf 19499129481) (lf 217375) (lf 7330466860392490) (lf 19499129481)) (node (lf 23801976461) (lf 7188488930737168) (lf 23801976461) (lf 23801976461)) (node (lf 25953661617) (lf 8739491290320940) (lf 25953661617) (lf 25953661617)) (node (lf 58981) (lf 8177086256685064) (lf 58981) (lf 58981))) (node (node (lf 48049811) (lf 221513) (lf 7331843934292030) (lf 48049811)) (node (lf 46486161) (lf 8739899849088016) (lf 46486161) (lf 46486161)) (node (lf 31327621769) (lf 8739904949361718) (lf 31327621769) (lf 31327621769)) (node (lf 33483510503) (lf 6627325142659084) (lf 33483510503) (lf 33483510503)))) (node (node (node (lf 43851399) (lf 31255155) (lf 8386819711858708) (lf 43851399)) (node (lf 50676377) (lf 16518884679696) (lf 50676377) (lf 50676377)) (node (lf 7664849433) (lf 6415396690745374) (lf 7664849433) (lf 7664849433)) (node (lf 32401366729) (lf 8742245438120020) (lf 32401366729) (lf 32401366729))) (node (node (lf 9434640309819908) (lf 31777345) (lf 6626366291203108) (lf 9434640309819908)) (node (lf 22726658697) (lf 15419384053818) (lf 22726658697) (lf 22726658697)) (node (lf 25953662637) (lf 7893141671663656) (lf 25953662637) (lf 25953662637)) (node (lf 25473609) (lf 11703821554696) (lf 25473609) (lf 25473609))) (node (node (lf 23798817417) (lf 199979) (lf 7331841249937450) (lf 23798817417)) (node (lf 6626779844921484) (lf 6767238535206928) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 13578310213) (lf 13219120837684) (lf 13578310213) (lf 13578310213)) (node (lf 124651) (lf 6484113752074252) (lf 124651) (lf 124651))) (node (node (lf 21649239701) (lf 221525) (lf 21649239701) (lf 21649239701)) (node (lf 5516420955041973266) (lf 6063277284020248) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 8247326714725514) (lf 7895068232945722) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 8742248285573288) (lf 12940773718030) (lf 8742248285573288) (lf 8742248285573288))))) (node (node (node (node (lf 34323) (lf 117453) (lf 7331425174977550) (lf 34323)) (node (lf 15482395) (lf 207203) (lf 15482395) (lf 15482395)) (node (lf 8202250773) (lf 14039194298392) (lf 8202250773) (lf 8202250773)) (node (lf 14321218848908) (lf 7895069038252096) (lf 14321218848908) (lf 14321218848908))) (node (node (lf 27015844487) (lf 64342741) (lf 16789874468902) (lf 27015844487)) (node (lf 5263726381306497570) (lf 14044987168798) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 33468804761) (lf 7049402587835422) (lf 33468804761) (lf 33468804761)) (node (lf 108115) (lf 28364587050) (lf 108115) (lf 108115))) (node (node (lf 38084235) (lf 206089) (lf 7331015810904100) (lf 38084235)) (node (lf 8174891678910600) (lf 14596229081166) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 50691743) (lf 13217241786412) (lf 50691743) (lf 50691743)) (node (lf 47643) (lf 6485625043702792) (lf 47643) (lf 47643))) (node (node (lf 7120103955) (lf 201017) (lf 6697698987634738) (lf 7120103955)) (node (lf 62750351) (lf 8738250581634064) (lf 62750351) (lf 62750351)) (node (lf 54366919) (lf 14183613110324) (lf 54366919) (lf 54366919)) (node (lf 60132005) (lf 6907425731921932) (lf 60132005) (lf 60132005)))) (node (node (node (lf 9703941) (lf 122603) (lf 6485214337452052) (lf 9703941)) (node (lf 49627789) (lf 202101) (lf 49627789) (lf 49627789)) (node (lf 8470160935) (lf 7894101596861464) (lf 8470160935) (lf 8470160935)) (node (lf 16383071587470) (lf 8742242753765440) (lf 16383071587470) (lf 16383071587470))) (node (node (lf 7048438653193348) (lf 31779433) (lf 16378899782704) (lf 7048438653193348)) (node (lf 48059047) (lf 13217241782307) (lf 48059047) (lf 48059047)) (node (lf 16524801579) (lf 8738939655454750) (lf 16524801579) (lf 16524801579)) (node (lf 14872050501780) (lf 14527771484202) (lf 14872050501780) (lf 14872050501780))) (node (node (lf 10876100109) (lf 202005) (lf 6627328632320038) (lf 10876100109)) (node (lf 88621) (lf 6765864145661968) (lf 88621) (lf 88621)) (node (lf 17071665) (lf 8457054238831660) (lf 17071665) (lf 17071665)) (node (lf 48719) (lf 8175436989231112) (lf 48719) (lf 48719))) (node (node (lf 14588969297028) (lf 220481) (lf 8599305167347768) (lf 14588969297028)) (node (lf 15179469329) (lf 7261743893483536) (lf 15179469329) (lf 15179469329)) (node (lf 5912387943877872648) (lf 7050093003833398) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 119401) (lf 8596687921632268) (lf 119401) (lf 119401)))) (node (node (node (lf 51718789) (lf 63299305) (lf 7330463907602452) (lf 51718789)) (node (lf 25677872783) (lf 211867) (lf 25677872783) (lf 25677872783)) (node (lf 33199842983) (lf 7895338547451928) (lf 33199842983) (lf 33199842983)) (node (lf 13040392721) (lf 8458432923343948) (lf 13040392721) (lf 13040392721))) (node (node (lf 44906123) (lf 32302651) (lf 16792827258940) (lf 44906123)) (node (lf 14103629321) (lf 32263430196) (lf 14103629321) (lf 14103629321)) (node (lf 13081982620826) (lf 8740314044999710) (lf 13081982620826) (lf 13081982620826)) (node (lf 108231) (lf 6694669693491208) (lf 108231) (lf 108231))) (node (node (lf 21647138441) (lf 199973) (lf 6626916852327466) (lf 21647138441)) (node (lf 45438629) (lf 8455126335372304) (lf 45438629) (lf 45438629)) (node (lf 13288409755824) (lf 8458428628376620) (lf 13288409755824) (lf 13288409755824)) (node (lf 58983) (lf 5780013988191244) (lf 58983) (lf 58983))) (node (node (lf 6414433838244998) (lf 221517) (lf 8600957656027216) (lf 6414433838244998)) (node (lf 25950507665) (lf 8459661820870672) (lf 25950507665) (lf 25950507665)) (node (lf 8177644761352328) (lf 8741141899952182) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 32407669449) (lf 7331287467587596) (lf 32407669449) (lf 32407669449)))) (node (node (node (lf 70153) (lf 64874163) (lf 8599300335509524) (lf 70153)) (node (lf 59081377) (lf 26212329496) (lf 59081377) (lf 59081377)) (node (lf 8739121689) (lf 7259821627168798) (lf 8739121689) (lf 8739121689)) (node (lf 32401366673) (lf 14523467587592) (lf 32401366673) (lf 32401366673))) (node (node (lf 53811851) (lf 199555) (lf 8385584908751908) (lf 53811851)) (node (lf 31319216807) (lf 14044996081728) (lf 31319216807) (lf 31319216807)) (node (lf 49641133) (lf 13216704915496) (lf 49641133) (lf 49641133)) (node (lf 23368217) (lf 12940772145160) (lf 23368217) (lf 23368217))) (node (node (lf 6203464102779016) (lf 219437) (lf 6486180168229936) (lf 6203464102779016)) (node (lf 62743211) (lf 7893138450438160) (lf 62743211) (lf 62743211)) (node (lf 5840189336398889988) (lf 15418152481844) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 117349) (lf 11703822603276) (lf 117349) (lf 117349))) (node (node (lf 24870465161) (lf 218455) (lf 24870465161) (lf 24870465161)) (node (lf 25012299410) (lf 8455814603886616) (lf 25012299410) (lf 25012299410)) (node (lf 12502469133) (lf 7473130642643002) (lf 12502469133) (lf 12502469133)) (node (lf 122603) (lf 6625951021549582) (lf 122603) (lf 122603))))) (node (node (node (node (lf 75397) (lf 122479) (lf 11703824700436) (lf 75397)) (node (lf 95899) (lf 207209) (lf 95899) (lf 95899)) (node (lf 15718443541) (lf 16513104898072) (lf 15718443541) (lf 15718443541)) (node (lf 6020121941324106766) (lf 7473131447949376) (lf 6020121941324106766) (lf 6020121941324106766))) (node (node (lf 20573393541) (lf 31247927) (lf 12942120613930) (lf 20573393541)) (node (lf 23264053893) (lf 16518888349726) (lf 23264053893) (lf 23264053893)) (node (lf 33468797593) (lf 8738252460682270) (lf 33468797593) (lf 33468797593)) (node (lf 124627) (lf 14523474927652) (lf 124627) (lf 124627))) (node (node (lf 27821153927) (lf 199949) (lf 7331290688813092) (lf 27821153927)) (node (lf 87595) (lf 15421668114516) (lf 87595) (lf 87595)) (node (lf 97979) (lf 17065547163692) (lf 97979) (lf 97979)) (node (lf 63051) (lf 8174474916549640) (lf 63051) (lf 63051))) (node (node (lf 11422413333) (lf 203069) (lf 8175717504284722) (lf 11422413333)) (node (lf 16380783056014) (lf 7471888054907920) (lf 16380783056014) (lf 16380783056014)) (node (lf 54365831) (lf 17069842143284) (lf 54365831) (lf 54365831)) (node (lf 27577927) (lf 8596275604768780) (lf 27577927) (lf 27577927)))) (node (node (node (lf 18094597) (lf 122575) (lf 8596276678510612) (lf 18094597)) (node (lf 25274954900) (lf 203659) (lf 25274954900) (lf 25274954900)) (node (lf 5588619149531696150) (lf 7190826466705432) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 15187877453) (lf 8458294947518536) (lf 15187877453) (lf 15187877453))) (node (node (lf 71179) (lf 6777679273082794040) (lf 14317583900722) (lf 71179)) (node (lf 31048683143) (lf 14594746656812) (lf 31048683143) (lf 31048683143)) (node (lf 5660817894048293930) (lf 7895064474849310) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 45639) (lf 14525088692272) (lf 45639) (lf 45639))) (node (node (lf 6581131785) (lf 213273) (lf 8175715893671974) (lf 6581131785)) (node (lf 8199099941) (lf 7469551592681488) (lf 8199099941) (lf 8199099941)) (node (lf 17068593) (lf 7261197895761964) (lf 17068593) (lf 17068593)) (node (lf 30255981217) (lf 8175711867140104) (lf 30255981217) (lf 30255981217))) (node (node (lf 14430743) (lf 202053) (lf 8176268602279996) (lf 14430743)) (node (lf 10703752284622864) (lf 8739487532224528) (lf 10703752284622864) (lf 10703752284622864)) (node (lf 31327621831) (lf 7894517940256822) (lf 31327621831) (lf 31327621831)) (node (lf 15194165801) (lf 6697144131543052) (lf 15194165801) (lf 15194165801)))) (node (node (node (lf 3936775) (lf 32409244337) (lf 7330601346556948) (lf 3936775)) (node (lf 13078217176206) (lf 26210232336) (lf 13078217176206) (lf 13078217176206)) (node (lf 94777) (lf 8458425944022040) (lf 94777) (lf 94777)) (node (lf 15187874321) (lf 8740320219015244) (lf 15187874321) (lf 15187874321))) (node (node (lf 6044260875) (lf 64872127) (lf 15970877886544) (lf 6044260875)) (node (lf 7661177353) (lf 13426115510326) (lf 7661177353) (lf 7661177353)) (node (lf 8740173357) (lf 11842312230952) (lf 8740173357) (lf 8740173357)) (node (lf 102039) (lf 6202225919532040) (lf 102039) (lf 102039))) (node (node (lf 28093784719) (lf 208165) (lf 6697972791801898) (lf 28093784719)) (node (lf 25413638821) (lf 7259544870211600) (lf 25413638821) (lf 25413638821)) (node (lf 99907) (lf 8740315924047916) (lf 99907) (lf 99907)) (node (lf 6381115388755739682) (lf 6694807669316620) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 7656974857) (lf 216399) (lf 7656974857) (lf 7656974857)) (node (lf 91699) (lf 10878092065816) (lf 91699) (lf 91699)) (node (lf 20748875) (lf 7261199774810170) (lf 20748875) (lf 20748875)) (node (lf 33483510473) (lf 7331424906542092) (lf 33483510473) (lf 33483510473)))) (node (node (node (lf 9804452357) (lf 15733664309) (lf 12254120535076) (lf 9804452357)) (node (lf 18979) (lf 13770107686936) (lf 18979) (lf 18979)) (node (lf 16255314457) (lf 8737565265909790) (lf 16255314457) (lf 16255314457)) (node (lf 32405562061) (lf 14311929716744) (lf 32405562061) (lf 32405562061))) (node (node (lf 53813901) (lf 203659) (lf 6626778608066596) (lf 53813901)) (node (lf 24876765861) (lf 16518897262656) (lf 24876765861) (lf 24876765861)) (node (lf 97855) (lf 8456778824051752) (lf 97855) (lf 97855)) (node (lf 65385173) (lf 16789062871048) (lf 65385173) (lf 65385173))) (node (node (lf 7330465535302792) (lf 197939) (lf 6627329974497328) (lf 7330465535302792)) (node (lf 50160271) (lf 12801165256720) (lf 50160271) (lf 50160271)) (node (lf 30791799493) (lf 14044563013684) (lf 30791799493) (lf 30791799493)) (node (lf 30722629) (lf 12940773193740) (lf 30722629) (lf 30722629))) (node (node (lf 29173822101) (lf 207763) (lf 29173822101) (lf 29173822101)) (node (lf 16655125669522) (lf 6767239608948760) (lf 16655125669522) (lf 16655125669522)) (node (lf 11687544482993164) (lf 7895480549809210) (lf 11687544482993164) (lf 11687544482993164)) (node (lf 62772907) (lf 6626363338413070) (lf 62772907) (lf 62772907)))))) (node (node (node (node (node (lf 5637) (lf 120493) (lf 6626913094231054) (lf 5637)) (node (lf 7612490269928596) (lf 218465) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 8201201189) (lf 7893139524179992) (lf 8201201189) (lf 8201201189)) (node (lf 53843653) (lf 8740317803096122) (lf 53843653) (lf 53843653))) (node (node (lf 4757210232804084740) (lf 13096641922902068) (lf 14315704852516) (lf 4757210232804084740)) (node (lf 7125357093) (lf 16518886776856) (lf 7125357093) (lf 7125357093)) (node (lf 5624718865320142888) (lf 14039999604766) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 32401363601) (lf 14525079255052) (lf 32401363601) (lf 32401363601))) (node (node (lf 4165213707) (lf 209815) (lf 8597103459721252) (lf 4165213707)) (node (lf 31317117577) (lf 15420057501768) (lf 31317117577) (lf 31317117577)) (node (lf 21861400081462) (lf 7472853348814888) (lf 21861400081462) (lf 21861400081462)) (node (lf 65385161) (lf 6907425195051016) (lf 65385161) (lf 65385161))) (node (node (lf 13380115) (lf 212277) (lf 8175717235849264) (lf 13380115)) (node (lf 62740135) (lf 14587878467600) (lf 62740135) (lf 62740135)) (node (lf 8036082504795268) (lf 17068231524404) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61196997) (lf 16789063919628) (lf 61196997) (lf 61196997)))) (node (node (node (lf 75403) (lf 25166254492750) (lf 13490531108884) (lf 75403)) (node (lf 42284685) (lf 205711) (lf 42284685) (lf 42284685)) (node (lf 5552520258781471780) (lf 8456776676568088) (lf 5552520258781471780) (lf 5552520258781471780)) (node (lf 28105873039) (lf 7895481355115584) (lf 28105873039) (lf 28105873039))) (node (node (lf 27022135941) (lf 65400503) (lf 12255731147824) (lf 27022135941)) (node (lf 30646815364) (lf 15419379335208) (lf 30646815364) (lf 30646815364)) (node (lf 8738943295639704) (lf 8738527338591262) (lf 8738943295639704) (lf 8738943295639704)) (node (lf 6128138514200037396) (lf 14522670142502) (lf 6128138514200037396) (lf 6128138514200037396))) (node (node (lf 54337163) (lf 211217) (lf 7331840444631076) (lf 54337163)) (node (lf 10492234943190562) (lf 16522768597059) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 97951) (lf 8456779360922668) (lf 97951) (lf 97951)) (node (lf 108187) (lf 6626912288924680) (lf 108187) (lf 108187))) (node (node (lf 9716666118187524) (lf 205119) (lf 7331293373167672) (lf 9716666118187524)) (node (lf 6588486161) (lf 7190825392963600) (lf 6588486161) (lf 6588486161)) (node (lf 14112034313) (lf 16522768597044) (lf 14112034313) (lf 14112034313)) (node (lf 61198023) (lf 6485625580573708) (lf 61198023) (lf 61198023)))) (node (node (node (lf 39129733) (lf 29679153) (lf 6485626654315540) (lf 39129733)) (node (lf 10069194215795726) (lf 215971) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 33200369331) (lf 8738938850148376) (lf 33200369331) (lf 33200369331)) (node (lf 15192072783) (lf 8739907365280840) (lf 15192072783) (lf 15192072783))) (node (node (lf 37558923) (lf 33481405113) (lf 14318389207096) (lf 37558923)) (node (lf 7661178405) (lf 17068647837740) (lf 7661178405) (lf 7661178405)) (node (lf 25416263323) (lf 7895339352758302) (lf 25416263323) (lf 25416263323)) (node (lf 36375) (lf 14319174328382) (lf 36375) (lf 36375))) (node (node (lf 9575653213215756) (lf 210207) (lf 6486041923969066) (lf 9575653213215756)) (node (lf 8200149517) (lf 6414432739015696) (lf 8200149517) (lf 8200149517)) (node (lf 25954185905) (lf 7261747651579948) (lf 25954185905) (lf 25954185905)) (node (lf 30255718560) (lf 8175849306094600) (lf 30255718560) (lf 30255718560))) (node (node (lf 40185479) (lf 213321) (lf 8389848737566780) (lf 40185479)) (node (lf 50684589) (lf 7473262444452880) (lf 50684589) (lf 50684589)) (node (lf 31329718981) (lf 7473130105772086) (lf 31329718981) (lf 31329718981)) (node (lf 6489412817325690920) (lf 6486175336391692) (lf 6489412817325690920) (lf 6489412817325690920)))) (node (node (node (lf 43848327) (lf 32407659185) (lf 6909076073117716) (lf 43848327)) (node (lf 50676383) (lf 14182422453264) (lf 50676383) (lf 50676383)) (node (lf 8739122729) (lf 8742237385056280) (lf 8739122729) (lf 8739122729)) (node (lf 30253883085) (lf 8459670142369870) (lf 30253883085) (lf 30253883085))) (node (node (lf 9434636550935556) (lf 64609470) (lf 6204153822991396) (lf 9434636550935556)) (node (lf 14105727497) (lf 13426116558906) (lf 14105727497) (lf 14105727497)) (node (lf 21723960603692) (lf 7189454224644136) (lf 21723960603692) (lf 21723960603692)) (node (lf 23374409) (lf 6624850704607240) (lf 23374409) (lf 23374409))) (node (node (lf 23798817421) (lf 207143) (lf 8597928898754602) (lf 23798817421)) (node (lf 25412586125) (lf 11839091005456) (lf 25412586125) (lf 25412586125)) (node (lf 104131) (lf 15417615608884) (lf 104131) (lf 104131)) (node (lf 120551) (lf 5991532539160588) (lf 120551) (lf 120551))) (node (node (lf 5047131659050690568) (lf 214357) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 5514450355327091730) (lf 7469964983286808) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 61710027) (lf 7191380785926202) (lf 61710027) (lf 61710027)) (node (lf 8742248285587624) (lf 12116139991054) (lf 8742248285587624) (lf 8742248285587624))))) (node (node (node (node (lf 9735) (lf 123597) (lf 7331287736023054) (lf 9735)) (node (lf 79387) (lf 200035) (lf 79387) (lf 79387)) (node (lf 15717393957) (lf 12802238998552) (lf 15717393957) (lf 15717393957)) (node (lf 28105345677) (lf 7191381591232576) (lf 28105345677) (lf 28105345677))) (node (node (lf 4758337233298133508) (lf 65399525) (lf 11704633152550) (lf 4758337233298133508)) (node (lf 13566757381) (lf 13425303909406) (lf 13566757381) (lf 13566757381)) (node (lf 33470902967) (lf 16513910204446) (lf 33470902967) (lf 33470902967)) (node (lf 8459670569719952) (lf 14521860114452) (lf 8459670569719952) (lf 8459670569719952))) (node (node (lf 10611334663) (lf 198921) (lf 8597240898675748) (lf 10611334663)) (node (lf 31321313929) (lf 14595960645708) (lf 31321313929) (lf 31321313929)) (node (lf 50691767) (lf 8742239532539944) (lf 50691767) (lf 50691767)) (node (lf 48733) (lf 6626087655197704) (lf 48733) (lf 48733))) (node (node (lf 47003283) (lf 214327) (lf 7331842055243824) (lf 47003283)) (node (lf 50155151) (lf 7471613176998928) (lf 50155151) (lf 50155151)) (node (lf 20746823) (lf 15420031537204) (lf 20746823) (lf 20746823)) (node (lf 117413) (lf 6485213263710220) (lf 117413) (lf 117413)))) (node (node (node (lf 68101) (lf 123631) (lf 5992633124538388) (lf 68101)) (node (lf 49624717) (lf 218023) (lf 49624717) (lf 49624717)) (node (lf 7664854567) (lf 7190414149841944) (lf 7664854567) (lf 7664854567)) (node (lf 14321487285390) (lf 8740318608402496) (lf 14321487285390) (lf 14321487285390))) (node (node (lf 27022144137) (lf 64868023) (lf 13492681738288) (lf 27022144137)) (node (lf 10351220159693830) (lf 26217572396) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 8471737899) (lf 7472302250819614) (lf 8471737899) (lf 8471737899)) (node (lf 32940337813) (lf 14525087119402) (lf 32940337813) (lf 32940337813))) (node (node (lf 74257) (lf 220433) (lf 6626366559638566) (lf 74257)) (node (lf 49109675) (lf 5569595485728784) (lf 49109675) (lf 49109675)) (node (lf 17071677) (lf 7260785578898476) (lf 17071677) (lf 17071677)) (node (lf 25475661) (lf 6697693350490120) (lf 25475661) (lf 25475661))) (node (node (lf 55915157) (lf 215361) (lf 7331430812122168) (lf 55915157)) (node (lf 15179471377) (lf 8457462797598736) (lf 15179471377) (lf 15179471377)) (node (lf 14114132489) (lf 7894105623393334) (lf 14114132489) (lf 14114132489)) (node (lf 64868007) (lf 7330050516997132) (lf 64868007) (lf 64868007)))) (node (node (node (lf 43326085) (lf 15194169905) (lf 6274932737073172) (lf 43326085)) (node (lf 5155429569463331854) (lf 199555) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25683650215) (lf 8739488605966360) (lf 25683650215) (lf 25683650215)) (node (lf 15187876425) (lf 8742243827507272) (lf 15187876425) (lf 15187876425))) (node (node (lf 40705675) (lf 8777846451450040) (lf 14318926078012) (lf 40705675)) (node (lf 14105727527) (lf 27431573556) (lf 14105727527) (lf 14105727527)) (node (lf 25145726619) (lf 8458426749328414) (lf 25145726619) (lf 25145726619)) (node (lf 111303) (lf 6202088480577544) (lf 111303) (lf 111303))) (node (node (lf 21647138445) (lf 218399) (lf 8174891796815914) (lf 21647138445)) (node (lf 46488235) (lf 7258857675439120) (lf 46488235) (lf 46488235)) (node (lf 25953661601) (lf 8458291189422124) (lf 25953661601) (lf 25953661601)) (node (lf 51779) (lf 8388192490790920) (lf 51779) (lf 51779))) (node (node (lf 41758343) (lf 211277) (lf 8176268870715454) (lf 41758343)) (node (lf 63267497) (lf 7895887229528080) (lf 63267497) (lf 63267497)) (node (lf 8177645701663940) (lf 7895892329801782) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 33481412265) (lf 8597649994313740) (lf 33481412265) (lf 33481412265)))) (node (node (node (lf 43855495) (lf 32303731) (lf 8597925945964564) (lf 43855495)) (node (lf 59064985) (lf 17068640497680) (lf 59064985) (lf 59064985)) (node (lf 16255315497) (lf 6556134180149278) (lf 16255315497) (lf 16255315497)) (node (lf 28105872017) (lf 8742247048732768) (lf 28105872017) (lf 28105872017))) (node (node (lf 38083211) (lf 31769153) (lf 6696735035905060) (lf 38083211)) (node (lf 31317118629) (lf 16518895689786) (lf 31317118629) (lf 31317118629)) (node (lf 50690747) (lf 8456091629279272) (lf 50690747) (lf 50690747)) (node (lf 31769177) (lf 12116138418184) (lf 31769177) (lf 31769177))) (node (node (lf 28093784713) (lf 203051) (lf 8176266186360874) (lf 28093784713)) (node (lf 46487207) (lf 7189451003418640) (lf 46487207) (lf 46487207)) (node (lf 13578312261) (lf 13768878748724) (lf 13578312261) (lf 13578312261)) (node (lf 120515) (lf 6624851241478156) (lf 120515) (lf 120515))) (node (node (lf 20574972553) (lf 210263) (lf 20574972553) (lf 20574972553)) (node (lf 5516420955310408722) (lf 11565286838296) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 105037) (lf 8458018190561338) (lf 105037) (lf 105037)) (node (lf 8742248285049000) (lf 13078212672526) (lf 8742248285049000) (lf 8742248285049000))))) (node (node (node (node (lf 4650039322884967428) (lf 117421) (lf 8388193296097294) (lf 4650039322884967428)) (node (lf 81563) (lf 209251) (lf 81563) (lf 81563)) (node (lf 15719494197) (lf 14176633776152) (lf 15719494197) (lf 15719494197)) (node (lf 106063) (lf 8458018995867712) (lf 106063) (lf 106063))) (node (node (lf 22722974343) (lf 17075377129684) (lf 12117486886954) (lf 22722974343)) (node (lf 5263725831013024772) (lf 14182426123294) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 25952604825) (lf 7190140077239326) (lf 25952604825) (lf 25952604825)) (node (lf 43603) (lf 28366159920) (lf 43603) (lf 43603))) (node (node (lf 27821153931) (lf 208137) (lf 8597653215539236) (lf 27821153931)) (node (lf 8175441434724488) (lf 15420862808142) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 50165431) (lf 13766999697452) (lf 50165431) (lf 50165431)) (node (lf 42571) (lf 6626362533106696) (lf 42571) (lf 42571))) (node (node (lf 11415071251) (lf 205113) (lf 7331017689952306) (lf 11415071251)) (node (lf 13080367549582) (lf 6768200607888400) (lf 13080367549582) (lf 13080367549582)) (node (lf 60658375) (lf 14595931543604) (lf 60658375) (lf 60658375)) (node (lf 118375) (lf 7329638200133644) (lf 118375) (lf 118375)))) (node (node (node (lf 18092549) (lf 62770895) (lf 6625951826855956) (lf 18092549)) (node (lf 49621645) (lf 205173) (lf 49621645) (lf 49621645)) (node (lf 5586648824694721558) (lf 8457051554477080) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 107089) (lf 7262026287585352) (lf 107089) (lf 107089))) (node (node (lf 7048439726935172) (lf 31779385) (lf 16791216646192) (lf 7048439726935172)) (node (lf 44387975) (lf 13217242578988) (lf 44387975) (lf 44387975)) (node (lf 8471209515) (lf 7191377027829790) (lf 8471209515) (lf 8471209515)) (node (lf 16796599297172) (lf 15971283161130) (lf 16796599297172) (lf 16796599297172))) (node (node (lf 6581132809) (lf 205077) (lf 6697972254930982) (lf 6581132809)) (node (lf 6588487205) (lf 7047339124469776) (lf 6588487205) (lf 6588487205)) (node (lf 8740172337) (lf 8738529217639468) (lf 8740172337) (lf 8740172337)) (node (lf 48671) (lf 6697968228399112) (lf 48671) (lf 48671))) (node (node (lf 77335) (lf 222127) (lf 7331431348993084) (lf 77335)) (node (lf 15183667729) (lf 7472850127589392) (lf 15183667729) (lf 15183667729)) (node (lf 5912387943877871624) (lf 7190830493237302) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16267921993) (lf 6274931663331340) (lf 16267921993) (lf 16267921993)))) (node (node (node (lf 51726981) (lf 63299281) (lf 8597101312237588) (lf 51726981)) (node (lf 25677346447) (lf 33337176099) (lf 25677346447) (lf 25677346447)) (node (lf 8668436978558102) (lf 8458288505067544) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 15187876369) (lf 8739907902151756) (lf 15187876369) (lf 15187876369))) (node (node (lf 53302923) (lf 32298555) (lf 14319999819844) (lf 53302923)) (node (lf 7663276581) (lf 33317480483) (lf 7663276581) (lf 7663276581)) (node (lf 12944407090330) (lf 8459663699918878) (lf 12944407090330) (lf 12944407090330)) (node (lf 126675) (lf 6905775927597064) (lf 126675) (lf 126675))) (node (node (lf 23794622089) (lf 202021) (lf 8597241703982122) (lf 23794622089)) (node (lf 25412589197) (lf 8736601314180112) (lf 25412589197) (lf 25412589197)) (node (lf 13288409755808) (lf 8739903607184428) (lf 13288409755808) (lf 13288409755808)) (node (lf 52803) (lf 5991120222297100) (lf 52803) (lf 52803))) (node (node (lf 78361) (lf 210255) (lf 78361) (lf 78361)) (node (lf 32397157033) (lf 8741136799678480) (lf 32397157033) (lf 32397157033)) (node (lf 8177645701663880) (lf 8742241411588150) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 32407669417) (lf 8175712404011020) (lf 32407669417) (lf 32407669417)))) (node (node (node (lf 3359904263) (lf 16937804211378) (lf 11429486808100) (lf 3359904263)) (node (lf 25946305169) (lf 13424765463576) (lf 25946305169) (lf 25946305169)) (node (lf 16257413685) (lf 7470927861274654) (lf 16257413685) (lf 16257413685)) (node (lf 30253882057) (lf 14525078206472) (lf 30253882057) (lf 30253882057))) (node (node (lf 38083205) (lf 199939) (lf 8596691142857764) (lf 38083205)) (node (lf 24874667657) (lf 14182435036224) (lf 24874667657) (lf 24874667657)) (node (lf 96955) (lf 14591099693096) (lf 96955) (lf 96955)) (node (lf 31765017) (lf 13490527963144) (lf 31765017) (lf 31765017))) (node (node (lf 7329364009621640) (lf 198961) (lf 6626917657633840) (lf 7329364009621640)) (node (lf 50160295) (lf 8456088408053776) (lf 50160295) (lf 50160295)) (node (lf 5840189336935760900) (lf 16517668303924) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 30724709) (lf 12116139466764) (lf 30724709) (lf 30724709))) (node (node (lf 21649238665) (lf 221527) (lf 21649238665) (lf 21649238665)) (node (lf 32529542323) (lf 11840164747288) (lf 32529542323) (lf 32529542323)) (node (lf 11687544482993220) (lf 8458293068470330) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 120523) (lf 6626088460504078) (lf 120523) (lf 120523))))) (node (node (node (node (lf 99973) (lf 15195756111) (lf 12116141563924) (lf 99973)) (node (lf 41760403) (lf 209257) (lf 41760403) (lf 41760403)) (node (lf 8201194005) (lf 17062862809112) (lf 8201194005) (lf 8201194005)) (node (lf 6020685853485732878) (lf 7895343916161088) (lf 6020685853485732878) (lf 6020685853485732878))) (node (node (lf 22720877189) (lf 13167217500277814) (lf 13491876431914) (lf 22720877189)) (node (lf 23129574020) (lf 17068644167710) (lf 23129574020) (lf 23129574020)) (node (lf 13219017609368) (lf 6768202486936606) (lf 13219017609368) (lf 13219017609368)) (node (lf 108179) (lf 14523743364132) (lf 108179) (lf 108179))) (node (node (lf 41755279) (lf 203021) (lf 8175715625236516) (lf 41755279)) (node (lf 7930664459) (lf 16521157978179) (lf 7930664459) (lf 7930664459)) (node (lf 50165407) (lf 6556823253969964) (lf 50165407) (lf 50165407)) (node (lf 38427) (lf 6486037360566280) (lf 38427) (lf 38427))) (node (node (lf 11422411269) (lf 205117) (lf 8597929972496434) (lf 11422411269)) (node (lf 16380783053966) (lf 7894100523119632) (lf 16380783053966) (lf 16380783053966)) (node (lf 8106588688450694) (lf 16520352668724) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 27577895) (lf 6626088192068620) (lf 27577895) (lf 27577895)))) (node (node (node (lf 9710085) (lf 123505) (lf 6274245542300692) (lf 9710085)) (node (lf 25274954892) (lf 205175) (lf 25274954892) (lf 25274954892)) (node (lf 5588619561984085014) (lf 7261195211407384) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 10892384785) (lf 8739769926326344) (lf 10892384785) (lf 10892384785))) (node (node (lf 3938827) (lf 33485089513) (lf 16791485081650) (lf 3938827)) (node (lf 60649127) (lf 15419380383788) (lf 60649127) (lf 60649127)) (node (lf 5660817894048293914) (lf 8458014432464926) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 61017) (lf 14317295280176) (lf 61017) (lf 61017))) (node (node (lf 10876099081) (lf 214297) (lf 8386822127777830) (lf 10876099081)) (node (lf 6051088909) (lf 8454714018508816) (lf 6051088909) (lf 6051088909)) (node (lf 11263474171670576) (lf 7472304129867820) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 59093200) (lf 8386818101245960) (lf 59093200) (lf 59093200))) (node (node (lf 8138259) (lf 204101) (lf 8387374836385852) (lf 8138259)) (node (lf 10703754299201552) (lf 7262018771392528) (lf 10703754299201552) (lf 10703754299201552)) (node (lf 31325523593) (lf 8457467897872438) (lf 31325523593) (lf 31325523593)) (node (lf 16267907625) (lf 6908250365648908) (lf 16267907625) (lf 16267907625)))) (node (node (node (lf 10228231) (lf 32409232049) (lf 8597238751192084) (lf 10228231)) (node (lf 13078217174158) (lf 13425300239376) (lf 13078217174158) (lf 13078217174158)) (node (lf 8739122741) (lf 8739900922829848) (lf 8739122741) (lf 8739122741)) (node (lf 15192072721) (lf 8459669873934412) (lf 15192072721) (lf 15192072721))) (node (node (lf 10339228171) (lf 126190) (lf 16795511613520) (lf 10339228171)) (node (lf 14107824677) (lf 14182432414774) (lf 14107824677) (lf 14107824677)) (node (lf 8202775085) (lf 6415398032922664) (lf 8202775085) (lf 8202775085)) (node (lf 126615) (lf 6624438387743752) (lf 126615) (lf 126615))) (node (node (lf 28097979023) (lf 197927) (lf 6909079025907754) (lf 28097979023)) (node (lf 23801973389) (lf 7470651104317456) (lf 23801973389) (lf 23801973389)) (node (lf 35395) (lf 8459665578967084) (lf 35395) (lf 35395)) (node (lf 118501) (lf 7328126371634188) (lf 118501) (lf 118501))) (node (node (lf 11960332809) (lf 221519) (lf 11960332809) (lf 11960332809)) (node (lf 7933291059) (lf 6766277536267288) (lf 7933291059) (lf 7933291059)) (node (lf 28088907) (lf 7472306008916026) (lf 28088907) (lf 28088907)) (node (lf 33483510441) (lf 8388193027661836) (lf 33483510441) (lf 33483510441)))) (node (node (node (lf 5509489161) (lf 16271059509) (lf 12666437398564) (lf 5509489161)) (node (lf 20003) (lf 14044985595928) (lf 20003) (lf 20003)) (node (lf 8739115545) (lf 12528165349406) (lf 8739115545) (lf 8739115545)) (node (lf 30253882001) (lf 14521858017292) (lf 30253882001) (lf 30253882001))) (node (node (lf 53811845) (lf 204035) (lf 6697147352768548) (lf 53811845)) (node (lf 23800924809) (lf 17068653080640) (lf 23800924809) (lf 23800924809)) (node (lf 8740697655) (lf 8457053701960744) (lf 8740697655) (lf 8740697655)) (node (lf 56994457) (lf 5992631513925640) (lf 56994457) (lf 56994457))) (node (node (lf 7330465535301768) (lf 199987) (lf 7331017421516848) (lf 7330465535301768)) (node (lf 62750385) (lf 13213483690000) (lf 62750385) (lf 62750385)) (node (lf 28641168005) (lf 14182002491444) (lf 28641168005) (lf 28641168005)) (node (lf 30722597) (lf 13490529011724) (lf 30722597) (lf 30722597))) (node (node (lf 24872563337) (lf 211297) (lf 24872563337) (lf 24872563337)) (node (lf 8202250803) (lf 7048714587756568) (lf 8202250803) (lf 8202250803)) (node (lf 11687544482990092) (lf 8458430507424826) (lf 11687544482990092) (lf 11687544482990092)) (node (lf 61707947) (lf 7330050785432590) (lf 61707947) (lf 61707947)))))) (node (node (node (node (node (lf 9733) (lf 61708973) (lf 6627325411094542) (lf 9733)) (node (lf 7612489329617032) (lf 220075) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 8201201173) (lf 8456089481795608) (lf 8201201173) (lf 8201201173)) (node (lf 27567950477) (lf 8459667458015290) (lf 27567950477) (lf 27567950477))) (node (node (lf 4758337232222555140) (lf 13096848483985460) (lf 15964972306468) (lf 4758337232222555140)) (node (lf 6050564613) (lf 17068642594840) (lf 6050564613) (lf 6050564613)) (node (lf 5624718383880622104) (lf 14177439082526) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 32405562001) (lf 16795909023756) (lf 32405562001) (lf 32405562001))) (node (node (lf 4165213703) (lf 218023) (lf 6486178557617188) (lf 4165213703)) (node (lf 24876765833) (lf 16519569137736) (lf 24876765833) (lf 24876765833)) (node (lf 25954186935) (lf 8458428091505704) (lf 25954186935) (lf 25954186935)) (node (lf 56988313) (lf 7329637663262728) (lf 56988313) (lf 56988313))) (node (node (lf 39660179) (lf 219445) (lf 8386823469955120) (lf 39660179)) (node (lf 50157199) (lf 16512031156240) (lf 50157199) (lf 50157199)) (node (lf 8036632260609156) (lf 14045636759604) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61196965) (lf 5992632050796556) (lf 61196965) (lf 61196965)))) (node (node (node (lf 99979) (lf 63299307) (lf 14315164835860) (lf 99979)) (node (lf 49627803) (lf 209263) (lf 49627803) (lf 49627803)) (node (lf 5552520258781471764) (lf 8738251655375896) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 32132931215) (lf 8458431312731200) (lf 32132931215) (lf 32132931215))) (node (node (lf 22722978441) (lf 126707) (lf 12668048011312) (lf 22722978441)) (node (lf 85543) (lf 16518890971176) (lf 85543) (lf 85543)) (node (lf 17068248617112) (lf 7050089782607902) (lf 17068248617112) (lf 17068248617112)) (node (lf 6128983214411523092) (lf 14523476500522) (lf 6128983214411523092) (lf 6128983214411523092))) (node (node (lf 27824823943) (lf 213265) (lf 8176265381054500) (lf 27824823943)) (node (lf 10492233063875594) (lf 16522790363232) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 98881) (lf 8738254339730476) (lf 98881) (lf 98881)) (node (lf 104091) (lf 7330599735944200) (lf 104091) (lf 104091))) (node (node (lf 40184467) (lf 209815) (lf 8175718309591096) (lf 40184467)) (node (lf 15179471401) (lf 7261194137665552) (lf 15179471401) (lf 15179471401)) (node (lf 14114132549) (lf 17072526508084) (lf 14114132549) (lf 14114132549)) (node (lf 61197991) (lf 6626363069977612) (lf 61197991) (lf 61197991)))) (node (node (node (lf 43324037) (lf 15195742769) (lf 6626364143719444) (lf 43324037)) (node (lf 10069198377858070) (lf 217465) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 25684176551) (lf 7261744967225368) (lf 25684176551) (lf 25684176551)) (node (lf 13040393745) (lf 8458844703336520) (lf 13040393745) (lf 13040393745))) (node (node (lf 40704651) (lf 17144231350488) (lf 15967656661048) (lf 40704651)) (node (lf 5513169417) (lf 26220194868) (lf 5513169417) (lf 5513169417)) (node (lf 25416259227) (lf 8458289310373918) (lf 25416259227) (lf 25416259227)) (node (lf 60951) (lf 5005819820644360) (lf 60951) (lf 60951))) (node (node (lf 9575653213215752) (lf 213279) (lf 6626779413372970) (lf 9575653213215752)) (node (lf 8199096845) (lf 6766276462525456) (lf 8199096845) (lf 8199096845)) (node (lf 25954185889) (lf 7472853885685804) (lf 25954185889) (lf 25954185889)) (node (lf 52837) (lf 7331836686534664) (lf 52837) (lf 52837))) (node (node (lf 48050839) (lf 214345) (lf 8600954971672636) (lf 48050839)) (node (lf 46488209) (lf 7895474912664592) (lf 46488209) (lf 46488209)) (node (lf 31325522569) (lf 7895480012938294) (lf 31325522569) (lf 31325522569)) (node (lf 6489413298765205544) (lf 6626912825795596) (lf 6489413298765205544) (lf 6489413298765205544)))) (node (node (node (lf 52236935) (lf 16593398636720) (lf 7331288541329428) (lf 52236935)) (node (lf 59064991) (lf 14594739316752) (lf 59064991) (lf 59064991)) (node (lf 8739122713) (lf 6063278089326622) (lf 8739122713) (lf 8739122713)) (node (lf 28105874065) (lf 8742244632813646) (lf 28105874065) (lf 28105874065))) (node (node (lf 4830535838627795972) (lf 64609470) (lf 6274522567693348) (lf 4830535838627795972)) (node (lf 23800925861) (lf 13770116599866) (lf 23800925861) (lf 23800925861)) (node (lf 21723557161004) (lf 7259822969346088) (lf 21723557161004) (lf 21723557161004)) (node (lf 31765077) (lf 7328538151626760) (lf 31765077) (lf 31765077))) (node (node (lf 28093784717) (lf 208167) (lf 7331428933073962) (lf 28093784717)) (node (lf 49633957) (lf 6415394811697168) (lf 49633957) (lf 49633957)) (node (lf 100933) (lf 16517131430964) (lf 100933) (lf 100933)) (node (lf 124647) (lf 6202638773266444) (lf 124647) (lf 124647))) (node (node (lf 9857679021583368) (lf 217429) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 5516420955310679586) (lf 8455127409114136) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 54367883) (lf 7261749530628154) (lf 54367883) (lf 54367883)) (node (lf 8460291869348008) (lf 12253578945550) (lf 8460291869348008) (lf 8460291869348008))))) (node (node (node (node (lf 9739) (lf 123565) (lf 8175712672446478) (lf 9739)) (node (lf 8140307) (lf 202083) (lf 8140307) (lf 8140307)) (node (lf 15717393941) (lf 13214557431832) (lf 15717393941) (lf 15717393941)) (node (lf 54893197) (lf 7261750335934528) (lf 54893197) (lf 54893197))) (node (node (lf 20573393543) (lf 65399509) (lf 12116950016038) (lf 20573393543)) (node (lf 13569907237) (lf 13426109218846) (lf 13569907237) (lf 13569907237)) (node (lf 24878338713) (lf 17063668115486) (lf 24878338713) (lf 24878338713)) (node (lf 8459670569717904) (lf 14522665423892) (lf 8459670569717904) (lf 8459670569717904))) (node (node (lf 9505142734590982) (lf 200969) (lf 6627328363884580) (lf 9505142734590982)) (node (lf 6486041818646664) (lf 16520106008652) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 50691767) (lf 12530044397612) (lf 50691767) (lf 50691767)) (node (lf 47691) (lf 7329775102217224) (lf 47691) (lf 47691))) (node (node (lf 7400970914441363) (lf 219447) (lf 8599304093605936) (lf 7400970914441363)) (node (lf 62750375) (lf 7893825645210640) (lf 62750375) (lf 62750375)) (node (lf 27041351) (lf 16519547359284) (lf 27041351) (lf 27041351)) (node (lf 64342725) (lf 6625950753114124) (lf 64342725) (lf 64342725)))) (node (node (node (lf 3412485) (lf 63299279) (lf 6203739358644244) (lf 3412485)) (node (lf 42281613) (lf 199029) (lf 42281613) (lf 42281613)) (node (lf 8470687271) (lf 7260782894543896) (lf 8470687271) (lf 8470687271)) (node (lf 16383207117966) (lf 8459668263321664) (lf 16383207117966) (lf 16383207117966))) (node (node (lf 5921439234722948) (lf 127609) (lf 14317315465264) (lf 5921439234722948)) (node (lf 5299825683971458054) (lf 13424770706476) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8202774059) (lf 7894514719031326) (lf 8202774059) (lf 8202774059)) (node (lf 32939281045) (lf 14525355555882) (lf 32939281045) (lf 32939281045))) (node (node (lf 2285640201) (lf 198933) (lf 6626778876502054) (lf 2285640201)) (node (lf 61699755) (lf 6062176698642448) (lf 61699755) (lf 61699755)) (node (lf 8740696625) (lf 7471891813004332) (lf 8740696625) (lf 8740696625)) (node (lf 24422989) (lf 6908799584595976) (lf 24422989) (lf 24422989))) (node (node (lf 28628560517) (lf 217409) (lf 8598068216757304) (lf 28628560517)) (node (lf 8737018385) (lf 8738937776406544) (lf 8737018385) (lf 8737018385)) (node (lf 5912387943877872708) (lf 8457055581008950) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 60657319) (lf 8174475453420556) (lf 60657319) (lf 60657319)))) (node (node (node (lf 51714693) (lf 29663793) (lf 6486038971179028) (lf 51714693)) (node (lf 21650814607) (lf 201607) (lf 21650814607) (lf 21650814607)) (node (lf 25683650199) (lf 7262019845134360) (lf 25683650199) (lf 25683650199)) (node (lf 10891858449) (lf 7473270497516620) (lf 10891858449) (lf 10891858449))) (node (node (lf 44899979) (lf 17144228196536) (lf 15968193531964) (lf 44899979)) (node (lf 7661178377) (lf 27700010036) (lf 7661178377) (lf 7661178377)) (node (lf 13081982624938) (lf 8739901728136222) (lf 13081982624938) (lf 13081982624938)) (node (lf 126681) (lf 6483563459385352) (lf 126681) (lf 126681))) (node (node (lf 23794622093) (lf 220447) (lf 8597104265027626) (lf 23794622093)) (node (lf 25412589221) (lf 7469963909544976) (lf 25412589221) (lf 25412589221)) (node (lf 25953657505) (lf 8739766168229932) (lf 25953657505) (lf 25953657505)) (node (lf 51747) (lf 8599298724896776) (lf 51747) (lf 51747))) (node (node (lf 48053911) (lf 212301) (lf 8177093504442430) (lf 48053911)) (node (lf 63275697) (lf 8458837187143696) (lf 63275697) (lf 63275697)) (node (lf 7614145052117128) (lf 8458842287417398) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 31333388969) (lf 6697968765270028) (lf 31333388969) (lf 31333388969)))) (node (node (node (lf 52252295) (lf 30729779) (lf 7331425980283924) (lf 52252295)) (node (lf 50676369) (lf 13421544225816) (lf 50676369) (lf 50676369)) (node (lf 16255315481) (lf 6767240414255134) (lf 16255315481) (lf 16255315481)) (node (lf 32405562063) (lf 28364553770) (lf 32405562063) (lf 32405562063))) (node (node (lf 23257750155) (lf 29672001) (lf 7330053738222628) (lf 23257750155)) (node (lf 24876765863) (lf 17068651507770) (lf 24876765863) (lf 24876765863)) (node (lf 50690747) (lf 8737566608087080) (lf 50690747) (lf 50690747)) (node (lf 25473561) (lf 12253577372680) (lf 25473561) (lf 25473561))) (node (node (lf 28097979017) (lf 204075) (lf 8177090820087850) (lf 28097979017)) (node (lf 50160299) (lf 7259819748120592) (lf 50160299) (lf 50160299)) (node (lf 11428727301) (lf 14043757704244) (lf 11428727301) (lf 11428727301)) (node (lf 124611) (lf 8595176093132812) (lf 124611) (lf 124611))) (node (node (lf 24870465173) (lf 214359) (lf 24870465173) (lf 24870465173)) (node (lf 32664022707) (lf 7259545943953432) (lf 32664022707) (lf 32664022707)) (node (lf 10354461197) (lf 8739493169369146) (lf 10354461197) (lf 10354461197)) (node (lf 120427) (lf 14315163262990) (lf 120427) (lf 120427))))) (node (node (node (node (lf 69253) (lf 105133) (lf 11291507836948) (lf 69253)) (node (lf 79507) (lf 199017) (lf 79507) (lf 79507)) (node (lf 7664323093) (lf 14588952209432) (lf 7664323093) (lf 7664323093)) (node (lf 14919441935) (lf 8739493974675520) (lf 14919441935) (lf 14919441935))) (node (node (lf 27017941639) (lf 126583) (lf 12254925841450) (lf 27017941639)) (node (lf 5263726380768838660) (lf 14594742986782) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 33470902953) (lf 7471615056047134) (lf 33470902953) (lf 33470902953)) (node (lf 109267) (lf 28369305660) (lf 109267) (lf 109267))) (node (node (lf 21378702983) (lf 212235) (lf 6697971986495524) (lf 21378702983)) (node (lf 8175442375036040) (lf 16520374444110) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 25684700831) (lf 15416273430572) (lf 25684700831) (lf 25684700831)) (node (lf 63059) (lf 6907837511914504) (lf 63059) (lf 63059))) (node (node (lf 11422411283) (lf 212283) (lf 8597655094587442) (lf 11422411283)) (node (lf 16380783056038) (lf 7049675586696208) (lf 16380783056038) (lf 16380783056038)) (node (lf 52792967) (lf 15420568410164) (lf 52792967) (lf 52792967)) (node (lf 29151847) (lf 8174063136557068) (lf 29151847) (lf 29151847)))) (node (node (node (lf 5511685) (lf 122599) (lf 7329639273875476) (lf 5511685)) (node (lf 12940776908940) (lf 207221) (lf 12940776908940) (lf 12940776908940)) (node (lf 5588619561984091174) (lf 8738526533284888) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 10892384841) (lf 7473132521691208) (lf 10892384841) (lf 10892384841))) (node (node (lf 7048439728771718) (lf 16271069753) (lf 12668316446770) (lf 7048439728771718)) (node (lf 60641959) (lf 13426112888876) (lf 60641959) (lf 60641959)) (node (lf 16524273195) (lf 7261745772531742) (lf 16524273195) (lf 16524273195)) (node (lf 16796195850388) (lf 16383600024618) (lf 16796195850388) (lf 16796195850388))) (node (node (lf 10876100105) (lf 206101) (lf 6909078489036838) (lf 10876100105)) (node (lf 8200149547) (lf 7188076613873680) (lf 8200149547) (lf 8200149547)) (node (lf 17070649) (lf 7050091661656108) (lf 17070649) (lf 17070649)) (node (lf 115297) (lf 6909074462504968) (lf 115297) (lf 115297))) (node (node (lf 8139287) (lf 198981) (lf 8175856285416508) (lf 8139287)) (node (lf 10700453749739536) (lf 7895062595801104) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 28104298181) (lf 7261199237939254) (lf 28104298181) (lf 28104298181)) (node (lf 16270021193) (lf 6486037897437196) (lf 16270021193) (lf 16270021193)))) (node (node (node (lf 6907426824589445) (lf 63299249) (lf 6486176410133524) (lf 6907426824589445)) (node (lf 11016497343630) (lf 13420736819216) (lf 11016497343630) (lf 11016497343630)) (node (lf 8668024526163094) (lf 8739763483875352) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 15192072777) (lf 7895895282591820) (lf 15192072777) (lf 15192072777))) (node (node (lf 7118946179815563) (lf 125629) (lf 15969267273796) (lf 7118946179815563)) (node (lf 6587435529) (lf 33317488180) (lf 6587435529) (lf 6587435529)) (node (lf 96829) (lf 8741138678726686) (lf 96829) (lf 96829)) (node (lf 108183) (lf 7327988395808776) (lf 108183) (lf 108183))) (node (node (lf 28089589385) (lf 204069) (lf 6627329169190954) (lf 28089589385)) (node (lf 49633963) (lf 6063276210278416) (lf 49633963) (lf 49633963)) (node (lf 13288409751712) (lf 7895890987624492) (lf 13288409751712) (lf 13288409751712)) (node (lf 58987) (lf 6202226456402956) (lf 58987) (lf 58987))) (node (node (lf 3361483273) (lf 213327) (lf 3361483273) (lf 3361483273)) (node (lf 32392958609) (lf 8742236311314448) (lf 32392958609) (lf 32392958609)) (node (lf 8177645701662856) (lf 7050093540704314) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 33481411241) (lf 8386818638116876) (lf 33481411241) (lf 33481411241)))) (node (node (node (lf 9804452359) (lf 125557) (lf 11704364717092) (lf 9804452359)) (node (lf 30241272465) (lf 13425302336536) (lf 30241272465) (lf 30241272465)) (node (lf 7664325145) (lf 7893140329486366) (lf 7664325145) (lf 7664325145)) (node (lf 32401365705) (lf 14311926571016) (lf 32401365705) (lf 32401365705))) (node (node (lf 23257750149) (lf 201607) (lf 6274934884556836) (lf 23257750149)) (node (lf 31321313959) (lf 14594751899712) (lf 31321313959) (lf 31321313959)) (node (lf 99005) (lf 16515252381736) (lf 99005) (lf 99005)) (node (lf 59093717) (lf 14315161690120) (lf 59093717) (lf 59093717))) (node (node (lf 7330463521249416) (lf 201009) (lf 7330605104653360) (lf 7330463521249416)) (node (lf 46485135) (lf 8737563386861584) (lf 46485135) (lf 46485135)) (node (lf 28642218693) (lf 17067426214964) (lf 28642218693) (lf 28642218693)) (node (lf 27576901) (lf 12253578421260) (lf 27576901) (lf 27576901))) (node (node (lf 24872563349) (lf 212315) (lf 24872563349) (lf 24872563349)) (node (lf 32528492178) (lf 6415395885439000) (lf 32528492178) (lf 32528492178)) (node (lf 5984022775292528652) (lf 8739768047278138) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 120491) (lf 7329775907523598) (lf 120491) (lf 120491))))) (node (node (node (node (lf 71303) (lf 15195754063) (lf 12253580518420) (lf 71303)) (node (lf 41760395) (lf 197999) (lf 41760395) (lf 41760395)) (node (lf 15719492133) (lf 6767926803721240) (lf 15719492133) (lf 15719492133)) (node (lf 6020685853485730830) (lf 8458293873776704) (lf 6020685853485730830) (lf 6020685853485730830))) (node (node (lf 27015844485) (lf 65400563) (lf 14316510158890) (lf 27015844485)) (node (lf 30646816933) (lf 13423427475496) (lf 30646816933) (lf 30646816933)) (node (lf 17068248624296) (lf 7190414955148318) (lf 17068248624296) (lf 17068248624296)) (node (lf 109141) (lf 14525085546532) (lf 109141) (lf 109141))) (node (node (lf 27824824975) (lf 206093) (lf 8386821859342372) (lf 27824824975)) (node (lf 14376786475) (lf 16521179750484) (lf 14376786475) (lf 14376786475)) (node (lf 50163359) (lf 6767929488075820) (lf 50163359) (lf 50163359)) (node (lf 63003) (lf 6626774849970184) (lf 63003) (lf 63003))) (node (node (lf 9714463336047620) (lf 197951) (lf 8599304362041394) (lf 9714463336047620)) (node (lf 16380781481102) (lf 8457050480735248) (lf 16380781481102) (lf 16380781481102)) (node (lf 102985) (lf 17070110579764) (lf 102985) (lf 102985)) (node (lf 29150759) (lf 7329775639088140) (lf 29150759) (lf 29150759)))) (node (node (node (lf 18098693) (lf 29679209) (lf 6626089265810452) (lf 18098693)) (node (lf 25273378956) (lf 211321) (lf 25273378956) (lf 25273378956)) (node (lf 25684176563) (lf 7472301445513240) (lf 25684176563) (lf 25684176563)) (node (lf 13040393801) (lf 7473269960645704) (lf 13040393801) (lf 13040393801))) (node (node (lf 11278859) (lf 33485083321) (lf 12943999662136) (lf 11278859)) (node (lf 15829951401606) (lf 16518892019756) (lf 15829951401606) (lf 15829951401606)) (node (lf 25685227187) (lf 8739489411272734) (lf 25685227187) (lf 25685227187)) (node (lf 45591) (lf 12668296261682) (lf 45591) (lf 45591))) (node (node (lf 10884489741) (lf 217369) (lf 8597928361883686) (lf 10884489741)) (node (lf 8199099917) (lf 8736188997316624) (lf 8199099917) (lf 8199099917)) (node (lf 25954187961) (lf 7894516598079532) (lf 25954187961) (lf 25954187961)) (node (lf 30255718560) (lf 8597924335351816) (lf 30255718560) (lf 30255718560))) (node (node (lf 14433815) (lf 206149) (lf 8598481070491708) (lf 14433815)) (node (lf 10703754299199504) (lf 7473125005498384) (lf 10703754299199504) (lf 10703754299199504)) (node (lf 29180138181) (lf 8738942876680246) (lf 29180138181) (lf 29180138181)) (node (lf 6489413298765219912) (lf 7330462833860620) (lf 6489413298765219912) (lf 6489413298765219912)))) (node (node (node (lf 18616839) (lf 63296209) (lf 6627326216400916) (lf 18616839)) (node (lf 13078081645710) (lf 13426105548816) (lf 13078081645710) (lf 13078081645710)) (node (lf 7664855593) (lf 8458838260885528) (lf 7664855593) (lf 7664855593)) (node (lf 6056785156821782544) (lf 8742244364378188) (lf 6056785156821782544) (lf 6056785156821782544))) (node (node (lf 10339228165) (lf 64609470) (lf 16798732839016) (lf 10339228165)) (node (lf 14103628297) (lf 15419383005238) (lf 14103628297) (lf 14103628297)) (node (lf 8740170285) (lf 6556135522326568) (lf 8740170285) (lf 8740170285)) (node (lf 16934037458070) (lf 6694807132445704) (lf 16934037458070) (lf 16934037458070))) (node (node (lf 21647137417) (lf 200999) (lf 7331291494119466) (lf 21647137417)) (node (lf 46488229) (lf 7892863572529168) (lf 46488229) (lf 46488229)) (node (lf 36419) (lf 8741140557774892) (lf 36419) (lf 36419)) (node (lf 120549) (lf 8383657542163468) (lf 120549) (lf 120549))) (node (node (lf 9855475836790792) (lf 206161) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 7932765715) (lf 7047752515075096) (lf 7932765715) (lf 7932765715)) (node (lf 54368971) (lf 7894518477127738) (lf 54368971) (lf 54368971)) (node (lf 32407655081) (lf 6624851509913614) (lf 32407655081) (lf 32407655081)))) (node (node (node (lf 9804456457) (lf 13096848487663700) (lf 12941315307556) (lf 9804456457)) (node (lf 22051) (lf 14182424550424) (lf 22051) (lf 22051)) (node (lf 16257413657) (lf 12803044304926) (lf 16257413657) (lf 16257413657)) (node (lf 32401365649) (lf 14522663326732) (lf 32401365649) (lf 32401365649))) (node (node (lf 53828237) (lf 206083) (lf 6908253586874404) (lf 53828237)) (node (lf 31319216805) (lf 14045667956808) (lf 31319216805) (lf 31319216805)) (node (lf 8740697631) (lf 7894516061208616) (lf 8740697631) (lf 8740697631)) (node (lf 59093705) (lf 6203737748031496) (lf 59093705) (lf 59093705))) (node (node (lf 75283) (lf 202035) (lf 8597654826151984) (lf 75283)) (node (lf 62743183) (lf 13763241601040) (lf 62743183) (lf 62743183)) (node (lf 28642216581) (lf 14594320924724) (lf 28642216581) (lf 28642216581)) (node (lf 26511909) (lf 14315162738700) (lf 26511909) (lf 26511909))) (node (node (lf 29173826201) (lf 213345) (lf 29173826201) (lf 29173826201)) (node (lf 7664330277) (lf 7189452077160472) (lf 7664330277) (lf 7664330277)) (node (lf 28105348805) (lf 8739905486232634) (lf 28105348805) (lf 28105348805)) (node (lf 123627) (lf 6274931931766798) (lf 123627) (lf 123627)))))) (node (node (node (node (node (lf 34309) (lf 123621) (lf 6697969033705486) (lf 34309)) (node (lf 7612490269928584) (lf 221537) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 15719492147) (lf 8737564460603416) (lf 15719492147) (lf 15719492147)) (node (lf 53843597) (lf 8741142436823098) (lf 53843597) (lf 53843597))) (node (node (lf 4758337233296296964) (lf 65399539) (lf 16377289169956) (lf 4758337233296296964)) (node (lf 13567808037) (lf 13423424854046) (lf 13567808037) (lf 13567808037)) (node (lf 5624718865319612440) (lf 14589757515806) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 8459670569720008) (lf 14522663851022) (lf 8459670569720008) (lf 8459670569720008))) (node (node (lf 10611335695) (lf 220075) (lf 6626916047021092) (lf 10611335695)) (node (lf 31321318057) (lf 17069324955720) (lf 31321318057) (lf 31321318057)) (node (lf 50691771) (lf 8459665042096168) (lf 50691771) (lf 50691771)) (node (lf 65385113) (lf 8174062599686152) (lf 65385113) (lf 65385113))) (node (node (lf 47000211) (lf 210231) (lf 8597929704060976) (lf 47000211)) (node (lf 62750379) (lf 17061789067280) (lf 62750379) (lf 62750379)) (node (lf 8036632797480068) (lf 14183076237364) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 125669) (lf 6203738284902412) (lf 125669) (lf 125669)))) (node (node (node (lf 99987) (lf 63299303) (lf 15964432289812) (lf 99987)) (node (lf 40708749) (lf 211313) (lf 40708749) (lf 40708749)) (node (lf 93751) (lf 6768201681630232) (lf 93751) (lf 93751)) (node (lf 32132404879) (lf 8739906291539008) (lf 32132404879) (lf 32132404879))) (node (node (lf 27017945737) (lf 126695) (lf 12942925920304) (lf 27017945737)) (node (lf 10347921624810502) (lf 17068646789160) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 95803) (lf 7190827272011806) (lf 95803) (lf 95803)) (node (lf 6128982939130169364) (lf 14523744937002) (lf 6128982939130169364) (lf 6128982939130169364))) (node (node (lf 54337159) (lf 215313) (lf 8177090014781476) (lf 54337159)) (node (lf 5372024290913567754) (lf 17072546181216) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 8740698681) (lf 6768204365984812) (lf 8740698681) (lf 8740698681)) (node (lf 55153818) (lf 8597237140579336) (lf 55153818) (lf 55153818))) (node (node (lf 55913107) (lf 211265) (lf 8386824543696952) (lf 55913107)) (node (lf 8737020433) (lf 7472300371771408) (lf 8737020433) (lf 8737020433)) (node (lf 10890807817) (lf 17074673999924) (lf 10890807817) (lf 10890807817)) (node (lf 62770887) (lf 6696731814679564) (lf 62770887) (lf 62770887)))) (node (node (node (lf 51712645) (lf 29676113) (lf 8385582761268244) (lf 51712645)) (node (lf 10069198377858062) (lf 219513) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 25684176535) (lf 7472851201331224) (lf 25684176535) (lf 25684176535)) (node (lf 15187877393) (lf 8740319682144328) (lf 15187877393) (lf 15187877393))) (node (node (lf 44898955) (lf 17144231350456) (lf 16792290388024) (lf 44898955)) (node (lf 14103629349) (lf 26221245492) (lf 14103629349) (lf 14103629349)) (node (lf 25684698795) (lf 8739764289181726) (lf 25684698795) (lf 25684698795)) (node (lf 6165082517612825622) (lf 11013942417416) (lf 6165082517612825622) (lf 6165082517612825622))) (node (node (lf 9575653213214728) (lf 215327) (lf 6908254392180778) (lf 9575653213214728)) (node (lf 10559441249519628) (lf 7047751441333264) (lf 10559441249519628) (lf 10559441249519628)) (node (lf 25954181793) (lf 8458016311513132) (lf 25954181793) (lf 25954181793)) (node (lf 54885) (lf 8176261622958088) (lf 54885) (lf 54885))) (node (node (lf 41758355) (lf 216393) (lf 8601367288536124) (lf 41758355)) (node (lf 50684585) (lf 8458424870280208) (lf 50684585) (lf 50684585)) (node (lf 31329723081) (lf 8458429970553910) (lf 31329723081) (lf 31329723081)) (node (lf 6489413298764681256) (lf 8597237677450252) (lf 6489413298764681256) (lf 6489413298764681256)))) (node (node (node (lf 39657095) (lf 124531) (lf 8175713477752852) (lf 39657095)) (node (lf 42283665) (lf 15419373043728) (lf 42283665) (lf 42283665)) (node (lf 16257413687) (lf 11840970053662) (lf 16257413687) (lf 16257413687)) (node (lf 30253883081) (lf 8459670947676244) (lf 30253883081) (lf 30253883081))) (node (node (lf 9434640309031940) (lf 31777377) (lf 6485628801799204) (lf 9434640309031940)) (node (lf 24874667685) (lf 14182433463354) (lf 24874667685) (lf 24874667685)) (node (lf 21723960600620) (lf 7470929203451944) (lf 21723960600620) (lf 21723960600620)) (node (lf 23374361) (lf 11291504691208) (lf 23374361) (lf 23374361))) (node (node (lf 28097979021) (lf 197931) (lf 8175853869497386) (lf 28097979021)) (node (lf 45435533) (lf 6556132301101072) (lf 45435533) (lf 45435533)) (node (lf 11428729413) (lf 17066889342004) (lf 11428729413) (lf 11428729413)) (node (lf 118467) (lf 6273007517968396) (lf 118467) (lf 118467))) (node (node (lf 9857679021582344) (lf 218453) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 5516420680164066322) (lf 8736602387921944) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 61707915) (lf 7472855764734010) (lf 61707915) (lf 61707915)) (node (lf 8741766846058664) (lf 12665895809038) (lf 8741766846058664) (lf 8741766846058664))))) (node (node (node (node (lf 34315) (lf 63281837) (lf 8386818906552334) (lf 34315)) (node (lf 8140299) (lf 204131) (lf 8140299) (lf 8140299)) (node (lf 8202250789) (lf 13764315342872) (lf 8202250789) (lf 8202250789)) (node (lf 53840525) (lf 7472856570040384) (lf 53840525) (lf 53840525))) (node (node (lf 22720877191) (lf 33484557013) (lf 12941583743014) (lf 22720877191)) (node (lf 5262036981152760836) (lf 13770109259806) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 33468804777) (lf 6767927609027614) (lf 33468804777) (lf 33468804777)) (node (lf 8459670569193616) (lf 28363014180) (lf 8459670569193616) (lf 8459670569193616))) (node (node (lf 21378702987) (lf 201993) (lf 6697697108586532) (lf 21378702987)) (node (lf 8175442375036068) (lf 17069861826636) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 99007) (lf 12804923353132) (lf 99007) (lf 99007)) (node (lf 63069) (lf 6204150064894984) (lf 63069) (lf 63069))) (node (node (lf 76309) (lf 198969) (lf 6627330242932786) (lf 76309)) (node (lf 62738063) (lf 8456775602826256) (lf 62738063) (lf 62738063)) (node (lf 20745735) (lf 17069305270324) (lf 20745735) (lf 20745735)) (node (lf 64342693) (lf 6696319497816076) (lf 64342693) (lf 64342693)))) (node (node (node (lf 5509637) (lf 62772943) (lf 6274108103346196) (lf 5509637)) (node (lf 49627797) (lf 200053) (lf 49627797) (lf 49627797)) (node (lf 15988453943) (lf 7471889128649752) (lf 15988453943) (lf 15988453943)) (node (lf 16383207115918) (lf 8741143242129472) (lf 16383207115918) (lf 16383207115918))) (node (node (lf 7047339141565572) (lf 31780457) (lf 15966582919216) (lf 7047339141565572)) (node (lf 10351222038742022) (lf 13425307579436) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 16524801587) (lf 8457464676646942) (lf 16524801587) (lf 16524801587)) (node (lf 16796599297220) (lf 14526160865322) (lf 16796599297220) (lf 16796599297220))) (node (node (lf 6581132813) (lf 199957) (lf 6626916315456550) (lf 6581132813)) (node (lf 16105367230090) (lf 10464701460496) (lf 16105367230090) (lf 16105367230090)) (node (lf 17071673) (lf 7894104281216044) (lf 17071673) (lf 17071673)) (node (lf 49759) (lf 7331012052807688) (lf 49759) (lf 49759))) (node (node (lf 55913093) (lf 219457) (lf 8177092699136056) (lf 55913093)) (node (lf 15183667753) (lf 7191375148781584) (lf 15183667753) (lf 15183667753)) (node (lf 5911824443228325896) (lf 8738530559816758) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 8671741968485542) (lf 8385581687526412) (lf 8671741968485542) (lf 8671741968485542)))) (node (node (node (lf 43330181) (lf 12955629020815408) (lf 6626776460582932) (lf 43330181)) (node (lf 25677872791) (lf 213919) (lf 25677872791) (lf 25677872791)) (node (lf 24608853655) (lf 7473126079240216) (lf 24608853655) (lf 24608853655)) (node (lf 15192072781) (lf 7895482965728332) (lf 15192072781) (lf 15192072781))) (node (node (lf 53288587) (lf 17143959761080) (lf 16380510395452) (lf 53288587)) (node (lf 14107824679) (lf 30115938356) (lf 14107824679) (lf 14107824679)) (node (lf 13081982624922) (lf 8458839066191902) (lf 13081982624922) (lf 13081982624922)) (node (lf 111255) (lf 6624300948789256) (lf 111255) (lf 111255))) (node (node (lf 28089589389) (lf 198949) (lf 6486179362923562) (lf 28089589389)) (node (lf 23264578189) (lf 7892176377756688) (lf 23264578189) (lf 23264578189)) (node (lf 25952608929) (lf 7895478670761004) (lf 25952608929) (lf 25952608929)) (node (lf 54887) (lf 11014211902476) (lf 54887) (lf 54887))) (node (node (lf 48049799) (lf 216397) (lf 8599305972654142) (lf 48049799)) (node (lf 25950509737) (lf 8740312165951504) (lf 25950509737) (lf 25950509737)) (node (lf 8177095005538440) (lf 8459666921144374) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 33483510501) (lf 6909074999375884) (lf 33483510501) (lf 33483510501)))) (node (node (node (lf 6977933276680327) (lf 64349875) (lf 7331838297147412) (lf 6977933276680327)) (node (lf 59064977) (lf 13423423281176) (lf 59064977) (lf 59064977)) (node (lf 8739121705) (lf 7048715393062942) (lf 8739121705) (lf 8739121705)) (node (lf 30253883025) (lf 14522662278152) (lf 30253883025) (lf 30253883025))) (node (node (lf 45423243) (lf 197891) (lf 8174478674646052) (lf 45423243)) (node (lf 23800925833) (lf 13770118172736) (lf 23800925833) (lf 23800925833)) (node (lf 49641133) (lf 12529507526696) (lf 49641133) (lf 49641133)) (node (lf 31765065) (lf 12665894236168) (lf 31765065) (lf 31765065))) (node (node (lf 28097987217) (lf 208171) (lf 8599303288299562) (lf 28097987217)) (node (lf 46487183) (lf 7470925982226448) (lf 46487183) (lf 46487183)) (node (lf 5840188786643076100) (lf 14181197182004) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 16661580728514) (lf 11291505739788) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 24872563351) (lf 217431) (lf 24872563351) (lf 24872563351)) (node (lf 32662972051) (lf 7470652178059288) (lf 32662972051) (lf 32662972051)) (node (lf 10891856397) (lf 7262024408537146) (lf 10891856397) (lf 10891856397)) (node (lf 29152811) (lf 5992632319232014) (lf 29152811) (lf 29152811))))) (node (node (node (node (lf 71301) (lf 16524141238444) (lf 11428946791444) (lf 71301)) (node (lf 79499) (lf 201065) (lf 79499) (lf 79499)) (node (lf 15718443557) (lf 15413589075992) (lf 15718443557) (lf 15718443557)) (node (lf 6020685853485732934) (lf 7262025213843520) (lf 6020685853485732934) (lf 6020685853485732934))) (node (node (lf 27022135943) (lf 31780407) (lf 12667242704938) (lf 27022135943)) (node (lf 5263726381305709572) (lf 15419376713758) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 33470902937) (lf 8456777481874462) (lf 33470902937) (lf 33470902937)) (node (lf 108227) (lf 14522669618212) (lf 108227) (lf 108227))) (node (node (lf 38084231) (lf 198925) (lf 6909078220601380) (lf 38084231)) (node (lf 8175442375035016) (lf 17070130262094) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 50165431) (lf 16515789252652) (lf 50165431) (lf 50165431)) (node (lf 42523) (lf 7330049980126216) (lf 42523) (lf 42523))) (node (node (lf 7120103941) (lf 198973) (lf 6909080099649586) (lf 7120103941)) (node (lf 16378902432910) (lf 7190413076100112) (lf 16378902432910) (lf 16378902432910)) (node (lf 60661447) (lf 16520084232244) (lf 60661447) (lf 60661447)) (node (lf 31248999) (lf 8385169370662924) (lf 31248999) (lf 31248999)))) (node (node (node (lf 9705989) (lf 62770895) (lf 8385170444404756) (lf 9705989)) (node (lf 21515282572) (lf 209269) (lf 21515282572) (lf 21515282572)) (node (lf 5588619561984091158) (lf 7050088977301528) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 13040393805) (lf 7895344989902920) (lf 13040393805) (lf 13040393805))) (node (node (lf 7048439728771716) (lf 31773241) (lf 12943194355762) (lf 7048439728771716)) (node (lf 24606232199) (lf 13770112929836) (lf 24606232199) (lf 24606232199)) (node (lf 5658706694147429402) (lf 7472852006637598) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 48729) (lf 16795916888106) (lf 48729) (lf 48729))) (node (node (lf 10884489743) (lf 211225) (lf 7331290957248550) (lf 10884489743)) (node (lf 6588487181) (lf 7258445358575632) (lf 6588487181) (lf 6588487181)) (node (lf 17070641) (lf 7190829151060012) (lf 17070641) (lf 17070641)) (node (lf 12391577405141072) (lf 7331286930716680) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 6565383) (lf 200005) (lf 7331843665856572) (lf 6565383)) (node (lf 10703754299201576) (lf 8458012553416720) (lf 10703754299201576) (lf 10703754299201576)) (node (lf 31325523653) (lf 7472305472045110) (lf 31325523653) (lf 31325523653)) (node (lf 16270021161) (lf 6626775386841100) (lf 16270021161) (lf 16270021161)))) (node (node (node (lf 69127) (lf 32409244369) (lf 6626913899537428) (lf 69127)) (node (lf 13078217176214) (lf 13421542128656) (lf 13078217176214) (lf 13078217176214)) (node (lf 8668436978551958) (lf 7473263518194712) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 13040390673) (lf 8458845240207436) (lf 13040390673) (lf 13040390673))) (node (node (lf 72205) (lf 125116) (lf 16793901000772) (lf 72205)) (node (lf 14105727525) (lf 33337176116) (lf 14105727525) (lf 14105727525)) (node (lf 8740173365) (lf 8742238190362654) (lf 8740173365) (lf 8740173365)) (node (lf 126663) (lf 11014210853896) (lf 126663) (lf 126663))) (node (node (lf 23798817423) (lf 207141) (lf 8597654020845610) (lf 23798817423)) (node (lf 45438605) (lf 6766963657297936) (lf 45438605) (lf 45438605)) (node (lf 13288140267680) (lf 8458840945240108) (lf 13288140267680) (lf 13288140267680)) (node (lf 54851) (lf 6624438924614668) (lf 54851) (lf 54851))) (node (node (lf 7656975881) (lf 215375) (lf 7656975881) (lf 7656975881)) (node (lf 8457467242565776) (lf 6062590089247768) (lf 8457467242565776) (lf 8457467242565776)) (node (lf 104011) (lf 7190831030108218) (lf 104011) (lf 104011)) (node (lf 31332864681) (lf 8597924872222732) (lf 31332864681) (lf 31332864681)))) (node (node (node (lf 3359904261) (lf 16271074901) (lf 12116681580580) (lf 3359904261)) (node (lf 7894515137982608) (lf 13426107645976) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 16255314473) (lf 8456090287101982) (lf 16255314473) (lf 16255314473)) (node (lf 28105347729) (lf 14527762571272) (lf 28105347729) (lf 28105347729))) (node (node (lf 45425293) (lf 201987) (lf 6486041118662692) (lf 45425293)) (node (lf 31317118601) (lf 15419385626688) (lf 31317118601) (lf 31317118601)) (node (lf 96941) (lf 17065010292776) (lf 96941) (lf 96941)) (node (lf 56994505) (lf 15964429144072) (lf 56994505) (lf 56994505))) (node (node (lf 7330465535302796) (lf 203057) (lf 8597242509288496) (lf 7330465535302796)) (node (lf 62743207) (lf 12526286301200) (lf 62743207) (lf 62743207)) (node (lf 27567426181) (lf 13769684058164) (lf 27567426181) (lf 27567426181)) (node (lf 27576869) (lf 12665895284748) (lf 27576869) (lf 27576869))) (node (node (lf 24870464137) (lf 221531) (lf 24870464137) (lf 24870464137)) (node (lf 32529540754) (lf 6556133374842904) (lf 32529540754) (lf 32529540754)) (node (lf 11686719445829644) (lf 7473268081597498) (lf 11686719445829644) (lf 11686719445829644)) (node (lf 62772939) (lf 6204150870201358) (lf 62772939) (lf 62772939))))) (node (node (node (node (lf 75399) (lf 25166390023270) (lf 12665897381908) (lf 75399)) (node (lf 49102491) (lf 201071) (lf 49102491) (lf 49102491)) (node (lf 15719492117) (lf 7260508016634904) (lf 15719492117) (lf 15719492117)) (node (lf 6020685853350202382) (lf 8739768852584512) (lf 6020685853350202382) (lf 6020685853350202382))) (node (node (lf 22722974341) (lf 127735) (lf 15965777612842) (lf 22722974341)) (node (lf 15691170269828) (lf 13425306530856) (lf 15691170269828) (lf 15691170269828)) (node (lf 17068248624280) (lf 7471889933956126) (lf 17068248624280) (lf 17068248624280)) (node (lf 15725791765) (lf 14527769911332) (lf 15725791765) (lf 15725791765))) (node (node (lf 54338191) (lf 200975) (lf 8597928093448228) (lf 54338191)) (node (lf 14376785419) (lf 17070935568468) (lf 14376785419) (lf 14376785419)) (node (lf 97975) (lf 7049404466883628) (lf 97975) (lf 97975)) (node (lf 6237280849675981850) (lf 7330462296989704) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 9716662359303172) (lf 201023) (lf 6697974670850104) (lf 9716662359303172)) (node (lf 90673) (lf 8738525459543056) (lf 90673) (lf 90673)) (node (lf 14112034373) (lf 16521157978164) (lf 14112034373) (lf 14112034373)) (node (lf 62771943) (lf 6204150601765900) (lf 62771943) (lf 62771943)))) (node (node (node (lf 18106885) (lf 15195755057) (lf 6204151675507732) (lf 18106885)) (node (lf 25274951820) (lf 213369) (lf 25274951820) (lf 25274951820)) (node (lf 24878343847) (lf 7894513913724952) (lf 24878343847) (lf 24878343847)) (node (lf 15187877449) (lf 7895482428857416) (lf 15187877449) (lf 15187877449))) (node (node (lf 11279883) (lf 33484559065) (lf 13081438616632) (lf 11279883)) (node (lf 86569) (lf 17065547159587) (lf 86569) (lf 86569)) (node (lf 25685227179) (lf 7262020650440734) (lf 25685227179) (lf 25685227179)) (node (lf 42567) (lf 14318369022008) (lf 42567) (lf 42567))) (node (node (lf 10884489737) (lf 218393) (lf 7331428396203046) (lf 10884489737)) (node (lf 8200149541) (lf 6062589015505936) (lf 8200149541) (lf 8200149541)) (node (lf 25954187953) (lf 8457466555695148) (lf 25954187953) (lf 25954187953)) (node (lf 59093152) (lf 6909211901459464) (lf 59093152) (lf 59093152))) (node (node (lf 40185491) (lf 209221) (lf 8177093236006972) (lf 40185491)) (node (lf 5480322201191206928) (lf 7895337473710096) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 31327621829) (lf 8458017653690422) (lf 31327621829) (lf 31327621829)) (node (lf 6489413298765219880) (lf 8174887770284044) (lf 6489413298765219880) (lf 6489413298765219880)))) (node (node (node (lf 10231303) (lf 63296177) (lf 6697694961102868) (lf 10231303)) (node (lf 42286745) (lf 13770105589776) (lf 42286745) (lf 42286745)) (node (lf 7664855577) (lf 8740313239693336) (lf 7664855577) (lf 7664855577)) (node (lf 6056785156821258256) (lf 8458845508642894) (lf 6056785156821258256) (lf 6056785156821258256))) (node (node (lf 10346570253) (lf 126142) (lf 5992772710976548) (lf 10346570253)) (node (lf 7663276553) (lf 16518894641206) (lf 7663276553) (lf 7663276553)) (node (lf 11122667829094444) (lf 6767241756432424) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 111193) (lf 7328125834763272) (lf 111193) (lf 111193))) (node (node (lf 23794621065) (lf 202023) (lf 8175716430542890) (lf 23794621065)) (node (lf 49636013) (lf 8455813530144784) (lf 49636013) (lf 49636013)) (node (lf 101059) (lf 8742240069410860) (lf 101059) (lf 101059)) (node (lf 124645) (lf 11015017211916) (lf 124645) (lf 124645))) (node (node (lf 9857674860046344) (lf 211285) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 7933290003) (lf 7188490004479000) (lf 7933290003) (lf 7933290003)) (node (lf 61709003) (lf 8457468434743354) (lf 61709003) (lf 61709003)) (node (lf 33481396905) (lf 11291506264078) (lf 33481396905) (lf 33481396905)))) (node (node (node (lf 9808650761) (lf 13096848487663668) (lf 13078754262052) (lf 9808650761)) (node (lf 26147) (lf 14594741413912) (lf 26147) (lf 26147)) (node (lf 16255308313) (lf 13215362738206) (lf 16255308313) (lf 16255308313)) (node (lf 32405562057) (lf 14523468636172) (lf 32405562057) (lf 32405562057))) (node (node (lf 7189451020506244) (lf 207763) (lf 7330466055086116) (lf 7189451020506244)) (node (lf 24874666633) (lf 14183106911304) (lf 24874666633) (lf 24874666633)) (node (lf 8740695583) (lf 8457466018824232) (lf 8740695583) (lf 8740695583)) (node (lf 65389273) (lf 6274106492733448) (lf 65389273) (lf 65389273))) (node (node (lf 6040083) (lf 205107) (lf 6909079831214128) (lf 6040083)) (node (lf 50157223) (lf 14038120556560) (lf 50157223) (lf 50157223)) (node (lf 8036632798268098) (lf 15418957791284) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 119525) (lf 15964430192652) (lf 119525) (lf 119525))) (node (node (lf 6484940155332744) (lf 215393) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 7664330261) (lf 7259820821862424) (lf 7664330261) (lf 7664330261)) (node (lf 54893259) (lf 7895892866672698) (lf 54893259) (lf 54893259)) (node (lf 63297197) (lf 6626775655276558) (lf 63297197) (lf 63297197)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x95dc0a63c8854143ed0fa1a890fa78ba55a4b391e2965a575271d32e27150fb43e9e4a93d809e772880a964659f47c92bd966ceb24819425965c66293d90fa792910278f80960279daa7728686964c81a950658f00ba4f5962c7fe2009dca95f9e99961c6ca15165830fa9de995fc09e3c7854543ed0fa772809e95fa4f592be4ae78b657f1a89e2e198a55a4b391e295dd32e1b2a57679b657b3f98e4d95dd1022719e3d95ccae27a2655b440a55a78f656f4cf8a0595ad2b652592e5959cac639365630e788ad43ed0fa78b86a2954e5523ae8ebe3c79e9a20f9e6e26087ee011865d954c54600b803295487ee3b4865d954c546025831e260899611e64cb0259daa00b910278f868679b945b260a51543ee4ca213a5529579e9a20c9e5e1809e923c5a55e7a68ee64409e3e151803202580a61fa9daa7a290ce9518d3e4b391e2516916243e655f3c790de15180321fa655315fa55279786027a486624409e3e1b286ce79b9daa95192ce47892e64248a6e1db49c729b89c5932c57e4409e3e932a55279785ce1809e1a7a48f3615492ba47a92d2956e546955c6ce76a6553208a54f1b29e6d932e54e79788329329e99953c57e4409e3e17386027869e923cd85524ae91ea4b4a54676aa54b025a4f5951c17a19b8641932c57e4409e3e3c790de151803200d80961fa9daa05e866e19092d247a92ba932856278664cb1548f263ce8ede3f89e95440c6ba9329e5e93f9dca440882220ca54379ba53f46a9e9994ed2ba94dd49a4b4510344085ca94bc6ba931526b4bc91e24968341440d1027a6926a94964a70c187c549ad26a7a091027a68f1e1aea52e25389529299e4994bc6ba786926a7a0a52e78ba4ca7978a4e21684f61b886de7a59dbe3ce80be15792be47c9342281653310c899d94bc6ba9329e5e49a9e822939e1a4409e9a3c784f6255a52294ac17a19e89be190a5024cb526b4409e9a49aa52746a9e6d49ad26a94986da78b65274409e9a3c786ba19ea52376aa4bf025854549ac6ba93289aa919a4be1ae9a21440de1a49a86ba9329e5e4409e4a213885a7a0a49a43a91ad947cabe0298f222c1651b2af80a63c88b09945cfea197526b93f9dca1ae926a34fa51549ad26a78665177a2a50b0298f22151526b49a85fa7a48f361aea4ca797916a15f84f69448ee6516910949ae4fe77286ba9329e5e9309e8a3bc8d3e9429e9245aa51644251ff47f9269945c59e3cd84f6516a513478a50f4ad8551942c6ba941cf0a14e650352592cd440c4f693f9dca1aea4ca797830643688561f392f2478945a940a4c27a28ef234f916644065031aea4ca797885613d90da93f9dca0c187ce4bd91ea4ae857e17e9e923cd855193fc6ba93ec09e93dcf1615164f34aea4ef52692f593ac2c677a64e71199e6d938ddaa1169de9937c0161f364db904847948ed3f248e64d737b8d65928e4a24b364d348d94724dc64a3478a4a1933d0de1fb64cb17ca4c73c58539930c0a63c8853d92fca8e77a64bb51c92a592dcff6069865d92cc30e43789821fb64af2609e6d92acf1e929d0de1fb803215144137729cee782a45621088127a69e4a43789821fb80460c5841219764a348b81cd927d1f25068eb1926c97a925c7e21f980323af8545924cdea39e648f13e80be155648b36691b5921d246920d4a24a1647f3c18fc191ec43227989a191dcd8e4a394864f6647328f893d91bd9ae5ea820e732645f4379125915de0a79b883677257635d8a45e9158c9631a978d5d8e46e915976e31c976191be46e71c8c76720646f3298c8e719646b91aa356295a34591aca5e29aa365919de6e29a9e5d918c42a10c87ed917ccb23268c82728645b5c3983603e9b1d915d7765e08c7e5d7645302d8f36155644f90480520c3846d912dc2a62588e26c7461b18a861a3c28fc1911cefe3f06443065819e393643f1378cde3a0643b3f88ac63038ede4198bd1522ce76483cd92393520b522948e482920e4e3927e2d88d860f16437515938d3f5cdfa3408e7908ac22a9094fd33f58eb63f4643337f8e7d90bccc690acbba315642710984a986fc4f613c84fa86f64232e18b6e36e4bab3cd85592e7cbaa3658b9d907cabe3568f1a2c3641b3b991623e164173fb8e4d904c42a10b8051903ce0a1034f8f52793c13e2cf8e3a28f892facbb22fa640b2f28c61901cdfa3338e75900cb222ee8cc231563ff19589e226863fb2c88c5d8fdcce639d63f327b847d8fbc3ca8fad286528926d104cff639343ff1048d9e0ff498b262a3e7068865d8f8d0024088edd8f7d0064098edd8f6c43e12b63d722d89f68f4c7b621b63cf36b8d9a8f2c1562e863c71ed89ae21263c356b8edd8efc9fe8ec4e171008406052893935bcd2635b8e1635263bb10984ad8ede3ba8ed9b7a22f9b058eed88661288b660d63b723888ca6b363b30de8489062c18a0648e4d8ebc09e15163ab13e895619163a70c387e97c8c4f21495da77c8806e0189da57c8df220169e05) (ReplayFast.packedGroup 6 0x4b491ea4ae854e00580024b391e24c7925a9379e4a18a8f0a79789c678f8a5a24191664569e9a437928244966037868f3a7a58f263a98e9e3a282fe440862a3c29e5e1959e2e13e8e9a15f89c678fa6020158096029809e76aa5ea7a29dca05e8722937864a7a09e4a4b38a5a21691e24b9931e4da876e2419076456861a2ce8ae234e8d3e9179e99980c2fe440862a3c2854597fde96963c72276f6443910a58d937c6567869e2e13e8e9a0bf857e2718e9e3a88f361929e924b492d618091ea47c9e5e4ae92fa93764431959e1a78b84fa0bf857e271a442792a5fa4b492d647a91f24ae92fa97f8ea23cd9e921809e5e937c856937854d97fc656440a442792a5fa4b491ea50f92ba7869e2e13e82fe15f9e3e154a48e215886276f9e5e7a086021c89e927a5907e3f7903d97ec65678b84fa956895a953644397e86ca79b82fe05c80461959e1a78b857e73b86ce76a869a923a44276f469b0bf865678b84fa3a6857e4409e3e4ad92ba47891ea4b992d2956864a25389563f787e27a09e9621e87227979dbe299869997ec6ca79b817219591027869e2e13e8e9a0bf857e78f8e9e3ce8f361929e967a492ce4b4860247891ea79792e64cf8a661da86ce76a825e76f87227a089562168a0597dcfde7a565f34b3a4a7478932e26f51df47780252a0ca8277a469b0978769195c6a21959e5e3a682fe15f89c64409e3e1a685d63c29e1a151809697a870a7a08a5a9329a224ad91e23fa932e929a5ef3a689c625389da2709e6d97addaa3a689c64409e3e76f82ea09796c51a6c6a21958e9a0bf89c64409e3e7a4862a1c19e9641f8699979c4f621587c9977e4ca02f9e829778555954d1e60094657195894e1a88f1695464a700b865d1a7d0de7a646571a882fe1809e924409e3e1959e9641f8e9a271869b4329a2d195c69a79282fe1809e921739e1a3cd84f63a6857e271910278f871276f80be15592b6478932e1c39e821959a1e2609e6e29489c1195ddbe271910278f869e1959daa0ba825e5bc469b0bf857e1739e1a1809e923cd869a47892b697849931289de91a6c2fe1739e1a92988627a0869a9528e9a271a4f6687809e25f899211e469b4cb8e9a271869a2729e6d929e5e60bf85ce78684f627187ca92990da7729e9a0278f1e1a88545979c2fe15f85ce78686027a48f364bd91ea4aea5e313d8552155886202f9e821c29dbd3a6cf16198910278f8e9a79b868694865df3ce870e7a564cb13d885a154854e3ce80be7a5871276f4e9b1988e9a01585453a6ce9a73cddaa73ac46277a5ab334e8d3e7a293ef2af93733078b0d4a0cd3a0d0526b2ad8ef234f8ae53a6c6628eb9dca94f86624409e3e19b9e2e3fa8e9a15151073018e4d3a6d10278f866e78b8662271802e029a4ca1979e8a792894e34f84fe436830649a87d10bfe59296d9e6e6ac9e9a3a6a5da00c80560259daa0299e8a02782fe772430352592f10bfcd3e3bc9e5e271910278f9cf273a82fe27389ca294894e7a0830251a830679290d721e87e10c0d0ce4369e4a21e87e90bfcd3e3bc8ab64cc91f2498937251883420d18ae22b991060bf83023788be22f690d638f93ee0f29213484928151ad1060d091fe51a65db3c58541974c71a7a0658396089493a6e5b679b9ab27a6910278f8a6696e9daa9748e8e3a68ef27a2a4c21a89e2e05e864a4b391e24cb9e6e27189cd974cf169748541975cabe2c365d34409e3e96d9e6e2999ab27a689c6029809e7a29dca34f89ce4cc91f2518916644265cf0368db9972cf3e3f265c745990fd970d37696fd44651965bb02586ce14d65b73c586ca14e5ab36ac86a296265ab48ca59752692e9962cf1e14e5ab33c7853a78b8f1e1b29e6e6ac894e2569e4a93380321505ab31b39daa1b29e6e78b84fa271910278f8a6e94a49c796589c62539ab29628f16150803296a9e9a93386a21b29e4a78b895a79b65ab6ac8f16150809e772a58a20fa54d928e4a2192658b9319ab396589c6253a5aa6ac9e5e9629e4a92a9e9a20ca5b56ace5aa96589c62539ab23c7854600c809e9339dca792880a9496553151802e9455ab37a6a5526ac9e49954e5aa206a4fa7725ab396aa596271894e9259ab2954a5b7772809e0c385463af87ed6ace5aa24786027a49e2e93d9e9a4409e3e73b8096029809e76a9e8a7728d6a19b8d3e4589ab196ae59627186a278ba5aa792a5b6797a54e25389567a0887a1f987e2437830e7a6883e77265b796a9e4a96589c625386ca79b8822209a5b37729e9a96bc30e93365ab96586a22719e2e25689ee79b65a778b857e17386027869e923cd855294e8649968d4964ad659713d84fa13f9e1a78b9e4a96585ce797a5a21a69e6e20888267729e9a0c3865693365a313d9e1a96585ce79784fe79284fa78ba552772809e0c385463af8f1e1fb9e9a260882679b659713e9e2e43ecf161a88539271d0fa271a593198a4c5271d0fa4409e3e3c5853a1b286a279b9e2e95692ce47889c5)) (q (ReplayFast.packedGroup 6 0xc1857a7979dca00a9182907901e3f151030019e0a3a6c806205a5412a0d29e0019e0a01b84f23bb9f2214b85ae16d9e3e79786be0bf4657036857918fc0a290742ff0019e0a79ba456201883a7929e9a21f80af437a3a5001d10278f82fe15f8e9a1959e2e13e800617385d67979e9202b8a8279b8a6618f9e82255a55a4b391e24b9876e1da907e7a586ce76a825e3a9c71e76f463f02ba5564409e3e0bf80061739e5e2a09e6e29985d67a4865678b8e9a15f817a18f80061959e2e13e8e9a1928fde1c69e952a0c6ca02b49c745b9e5d02bc0061959e2e02b8fde7a58f1615180961c7a5e9264d20651b469b4638d9a46740af0bf80061739e5e4409e3e02b9e82296865678b85d67a484fa3a6857e27185626868852792a496253864618fd2ce47892e63ab40af02b9e6e0bf80061739e5e4409e3e29c8e9a2718a82688401f192801e3ac40af4409e3e0bf80061739e5e29989aa1959e2e3a689c668880ae792895a6878a0e26640af4409e3e0bf80061739e5e299865678b84fa3a689c602b9e82255a5f219140af3a689c696340074409e3e18f80063a99e6e2648a527a0887a02b8a3292540af1b38ea679b910278f899277a8a527a082fe15f8e9a1959e2e786863e1809e923cd869a98091e24b9a44213e9daa05e864a4b491ea4ae943e155a48e02b9dbe12892827a5907e1dc90420958c26094528378682fe18f86027a48f3615f865678b910213e8e9a1a69daa05e864a4b491ea4aea48e76f9e3e3a99e6e2648a5255449933a99e6e0bf857e3a6865678b9e1a440863e1809e923cd869a98091e24b99e3e1da876e41f9e964a086ce76a825e2649dbe554c7227a052830bf863e1809e9215f8e9a1959e2e7868f361a6a602478932e00189c6688891297ba4953a9c2fe15f8e9a1959e2e786910218f86027a48f361a6a60247892e678f86ca3a98eaf424876d3a9c00618f8ea621ea4993a9c63e19591023a689c61a69e2e13e82fe78f9e821c9872a77a8ea6969817a1189da93a9c9fe633905608d9a2e1d996c51a6d1023a689c678f869a9519e823a98a626884ea7271863e001869a3a682fe1809e9224a891268ca55e4589e991a6c65678b8fde7a58eae0019e1a0bf863e1809e923cd84fa15f86ca1b39e6e76a817a2649e821c89dbe02fa48e4ae869a47a82fa0c391e695c4993195910278b84fa2719e3e2558a5294a400778682fe18f86027a48f361959e2e13e857e79280064b491ea4ae8552923886276f9e825549e4a78682fe15f865678b84fa440863e1809e923cd80064b491ea4ae85522189e829239dbe15580ae50f92ce47892e69108e9a78f87227a5907e1dc90420958c262648251001de1a0bf863e1809e923cd865678b84fa3a6857e271a5fa3a9895a2599e6e7a0a5224ad91e2496a5461928006006817a76a809611985467728f223c783424a09e89951c65678b8fde7a58f16981652378682fe18f86027a48f361959e2e13e8e9a15f8556923801276f864a554c72297d4ea713e86461908eaa004801a155a4f21f4463f19591027869e2e13e82fe15f9e5e18a8f0a3a9863e792885615492ba47a92d24bda5fa1959e2e13e8e9a271a3ae77283061f38eaa192817a948463f3a99e5e1959e1a78b84fa0bf857e18f9e8221685524ae91ea4b49552956895695355530bf857e7979e1a18f9e8221689c64409e3e296865678b84fa3a985524ad91e24c789064568e9a4b9876e41d92ba47a92d24da862a3c29552151872a0158096029809e3cf9daa7a29dca186817a9518b3a192894e3a3a4aa2b8928334f9e9918fc2fe440862a3c2863e4a0a6071518722025a5e9963e58e68852837a5910278f865679782fe4a08e9a15f9e2e7868ea63f7a60247892e6937660313e92b64b3855696ac012192658f2858a0e92552834408a7278f463f3a99e5e19591027869e2e13e8e9a0bf857e78f863e7a58fde4a08556004864a4b391e24b9a6067a582fe4408e9a15f9e3e937d0861db52831959e2e7a58fde13e8e9a4ae91ea4b4928118fd10279789c678f863e1c89dbe1b286ce79b9daa0ba8a660978a165bd463f1959e2e13ea602956a58e18fa4dd963c2fe195910278b84fa980a55a25387e20c39dca7978e9a15f9e3e1b286ce79b9daa01a8a66963876a96a81c148cd49a48c658f4409e3e097a58d980c2fe3a986567869e2e15f92d247a92ba923a58d3a9d1027979e3e3a7a60293792ce47892e63a9a607299a54d95cc02601a9dc9937c65678b84fa3a692834a086493a9de5e7868ea62169e820bfa6023ce9e964408e9a15f9e3e1da872276f825e9554ea7980865678b8ea64a0c17a9554ea70bfa60214c9e1a3ce9e963c98ea63a78e8a797a442195910278b84fa3a6857e2719e3e937864a79292ce4b491e247a92e64c7936a4ae854e00080ae02f9dbe1c89e8229692821db89062409dca41d915a0e9830e0d8861a0148d3a2ce8abe95c528378686564409e2e13e82fe15f8e9a3a7864a) (ReplayFast.packedGroup 6 0x7a69dca3bd8076210852e4a892aa526944650b92660d0833a34e8d3e0e99e8a24f89362c2915a15f860e1768b3a7a49e1a963cf363e165730019e0a007a55678b867279ba55b19d9cf1955c66273ba4b61a49e6e3fa898a39346930019e0a1a2869276a654f1a2867276a9e2e1a4c18e3fa8691951c0be157654325586461908e9e004855d6accd3e7a28f1200c9ab11a4c692197652b2ca80514dcd0ce0019e0a13c8ef601d852e4aa944651990fd3abc17a0734a834338eca3af80067828ef6274d0be3f1915a43f47332ad8d3e2b8401f78f8006782801e1609e1a15f887e16b9e923d2857a03580da00f9cee1fa8ebe4388dba46189423828fcd007de3e0019e0a13c8a8221f8732253a54278b86662749372951857a79b85ea9109e9294a90ce4379e9a3ab929e52592ce5048ffe007817e3a99e953abc00678284f21488eae149652b0019e0a19984f28e9a52a7729e9601d871e1499dbe4a7817e52592ce19053730019e0a3b28f523d29e967a48eee94a49d325380d24dc9dbe43789d27a6654378f8a821cc800678287061bf89827a59e8279b867e421a54194ac00678284f21998fde19192d651c92a614980768e99dc94dcc87e00f87e9274c0067828ef613c866605f86424b594724a989d2148852679b8eaf21093711ccca8221fa52a1cc8ead94aca8221f8eca1f9546f05f946d3abde3e2a0887e0019e0a13c857a17a9e923bba52a78b86661f987e243390de0c583120c39e9a7728076210851e4a792a2525949a4b394124ba801e7a5871a1c79e8212e9dbe05f8ffe3ab89fa27d98f5007cfde3ca801d951c0067828666274929e52592ce51b817e76f871e1c59e967a0a3ab3f7a3a994ade9278f8a8294a887e0019e0a1c186fe7a59e8241fa54679b867e95065471f98ed21aa865d950c9d229492a2965876d94ac87e01187e151bc006782867e13c864a3ff8fde255a5d27a54a8378f800678284f22a094964a789d279b945a910946e14965230c3800678284f28e987ee213894e260854e78b92ba94d8641910c0067829a1f3bda53d516c00678286621a0866676a9e2e0639459554c006782946f01d937301b9dca1199da9274c00678289aa19f8b6e7a690de274800678284f273b8f0e47c851e149a4563be8eee8e99e8a7a488862af80a2356a4222c251f33c38006782805601f807601b9e8a7729daa2af8d5a4dc4b6f13c8ef620e85212a0de1a78f8b6e4b392b60019e0a13c884e2a0854e3a78f3a00480be7a59dbe51b864a47c546f0019e0a19991f31c49e2d2dbde1a78f80067828b6e1f887ea4379e9a47c80067828ef625384f247a9e2e26389827a09e6e294883a478852147ad2ce4ad86461908e9e00485552dbd2ce78f800678284f200c804e0be83160c39dca01d8b6e47a87e63af90de7a68ef6210852a4aa94464998006782884201d9cee0d08d3a34f943f7a292834418b0d481c0067828662199865e78b51eb0019e0a47a91f319f866692b51eb25380067829dca01d84f21919e2e26389827a09e6e9158a52478851d2dbc006782830e77280764b392b67869e3e13c8e8e3a7855600480be76f8b6e2538ffe78b898e2609e8279ba45619f8a5214a91e34a9917751c901f4cc89bd3ffc4f219986412dbc30e772804678f87e643890de7a6800678288420019e0a01d84f23a3852a4a994724cc8fda2db9e2e3f79e961c891bd2dbc70a1979e8219886aa79b8a522734a830019e0a13c884e21f9e1a160855118cc17a0019e0a01b9e8213c929e18c864a1908e8e25389562599f2279b9e4a15f86be78f85ae16985827a49e5e7868f4a21f857a1ccc03e1f846334a78006782806e7a084f273b92d647c92fa18c9e1a1cc852e1478e923b88ef63bb8efa15f85821619e9a7a49e8a78f9e5e46090be1af8fd23f19e6e2db8b863b28f422558dba2749e4a21887c9274c8820c487e91ccd2d647c92fa18c9e1a4b491ea4ae929e0019e0a01b87327a043f33c1893a252888222183f2227e42236e8f463f347330019e0a13c87327a6889e7c88e8a154884e2189e4a437a3a61f989e2915489f3c380067829cee15f8582161858e78f9e5e7a490be1af918279ba4563f18fd22018eca3d18f42792a3a6449888237b8db91ccc0067828ef620e9f2279b85821af9e3d18cd29e18c8006782806e7a09cee2a09e923d2901e792889e45d9f2215f87323ff9e9a20b883a2109e5e79b9dca21f830e15ea3a61f880d603690e22748dba46189393ffc57e437901a3ff517f4609e5d3ffcefe3f18fca45f8b9a2b0a3dd1cccf063d280067829cee3ff9e9a20b883a2109e5e79b9dca21f86be15ea3a603480d64388732908918f4288fc945dc0067828ef63be9e9a7a28fff4378abe8f7489f3d2800678284f273b852e1478ee23bd8efa15f9e9a7a290de2af8ede3ff8fc63f29176908889e0358579407ca827a48f4a4a78006782806e13c8966440852e1478e923b88ef63be857e1f287d27a69e8a2138852))) (q (q (ReplayFast.packedGroup 6 0x3a28e9e14889d23555ab313c92b64ae9496526929e4b485223a38d5550fc006782858619884f27a0885a1af9e6e2079462525929e2dbcb6e14791f27a653375119335498c6c276a4d5705f8649227cf3a980488791989c11f7d1463818fbe465464f13c858615443f30019e0a1b586da7869e82161a4c9007c01e1f783f111acf0e46b43f350f864e21f9e1a21e9e8211a87da2218882213801e0fc889e6ac9e2d2a0d4964a78529227c0067829dca01da45679b84f273b867251894964a7852e4988ef67a4889e7a643f350f9e6e11a80067829cee2a09e8a92b9e2e19c9cee007846a50f8a827a2a4ae78b864e21f9e1a21e9e8279b884e0019e0a13c9462525929e355a3aa4988ef67a49e9a18383f1355c0063559e0992bc0a2265910690791ad8ead43e79b800678284f273b852e149926220e857e7a49e9a0fcd1820fc4a8350f9e6e193887e786887a7a0846a1f6884e007800678284f22b28efa01fa50e78b86722a0929e52594634ad92ce9504a8379b800678284f214b8526498883a15f9e927a6918242f8efe2a052830019e0a19c84f28ea92821904f473a7855d355c06e9384a834498fc63f48d563d18b99227cf0222749d3940929d193c46a10c864d1a7d0de1fa464f274846a00780067829cee1938bd644193727a29daa3be807e2a0922e1a7537b4fc937948bc00678286761a2a4ad1a7c94e0019e0a13c81ce48d922e51c94964a992ce14b869e79b89821909e2d2a0c17a05d9e2e1b79dbd193c46a253801e19386621af86961b089a278b9daa2a0a5111a7c006782883a1a787e92a0c006782806e0078a864b594724a994624989e9277a801e18389d200187ea24d90de0fa9e9a9158a81193c64e943c46a263801e6acc6e247051bb968929d193c46a0019e0a78b864e19c89e679b464f193805678b846a253801e46e89a26aca50e95cd29e52592ce944c00678284f21bda5f6191650f27492627a48efe40b8ed21fa5ab30019e0a13c90be42a9e927a592623f7929e52592ce19151bb274846a46e801d193c9d211a801e19391bb25e87ea3af8ed2438902e42a91b9498c0067828eee13c9ab1193c01e11a9e2e943894e9449daa1938006782a50e79b9e2e19c801e11a89a22a1a51276a806e05c89d22539dea95c82ae06a8bce498902d95cc00678284f21eb857e1839e921908eee4b5a4ba149651373b8189943de2e007a50e76aa4ea07f650f50f846a253801e73b864e943a57a40b650f27492633af87e9193c17a0019e0a01b9e6e19c84f242f90aa4038ffa7a49e964988fde19392d651c92a66acc52e14982fe6ac543f2798469274c46a0019e0a01180320c5830e274943e79b8982910e55a78b543f198801e0019e0a73b89aa1a29daa4dc81fe0b184714dccc0e39352630019e0a73b8efa3bb9e8a7a4910642f902d274c006782830e772807611a83160be804e00c894e13c9cee4dc9e6e91589d27a68f0e272933251c92a6498852e0d08efa34e943d274c006782807613c8ef614b92aa51192662748341908d2a651c933227253730019e0a0c39dca01d846a253801e910898278b9372210a53d6acc58e78653730019e0a13c852e4a794964b386461908fde4a0c17e7a586fa76f49d373b8d3a34f9e8a3c49281273c5da15e489f183918222747df2a79de911ae572007800678287de2928a922a79e6e2749e92183846a220888624593727a6883a2735373437a4ce918830e11c49cf0019e0a13c9cee3bd89ce4cc94724a9852e42f807e3f4a4227a2446b0019e0a1f987e243390de0be83160c39e9a772a45611a8ef601d9ab251a49d300787de2a4a57200189d21f987e2437830e7a69dca91591624dc49d30019e0a3bba572213887e7868f3616389d24a7949694349d30019e0a13c85222748525943c00678284f294347df95c800678284f2969884e21f9e1a1f789d297c9e923bb8f361638526944929d97ce5a622188820079cee183a5f27a690de93391823c0830e227d1262528df62278d6197cc7de0019e0a20e884279ba5ef772a5eb1179de9974c17a07049d30019e0a01d806e7729daa0c384669339e6e20e9e991f7e5a621f9e1a2218882213a572007800678284f273b87de1fba4ce3af8eda7a68ef6274852e148805601f807601b858e7a29dca76a9e92908844e2c18c0a39349d30019e0a13c929e52592b697492aa51194660019e0a3bd90ce3b28ebe18389d11f7e5a621f9e1a21e9e822218882213a572007800678284f200c804e0be83160c387de772807697a9e9a97ba5f234e834249994464aa852e1478eee910857e7a4847a11c90be1b082c61eb65f30019e0a44991822479e9216399b267889ee2959e6d97bc00678284f23b88f0214b9e924a78f36163a51197ac006782807613c8ef614b929e4aa949651192b6499834234e8d3e7a2a5ea3c1a5d197ac00678284f273b8b0a908a5d37a48f361638551969e572007800678284f21f987e23af8eda43780320be830e) (ReplayFast.packedGroup 6 0x1c09dbe2358ea72a09da9235c6926ac801e7978006782863278f85a62354a833fa818e1ab865d260c01e797863278f8a5a1a49ab20019e0a1698666228929e4a8949652692ce4ba876e1da89821c79dbe51b825e73c9e6d260de3e4219e95235c68209788a21da888796592a11a4c01e7978006782863278f894e1a49e8229688d678b898279b881e19f91e2221464f2168f3a19348d70079e5e18c9e3e253800678285a613c866623589e679b88864a794964b391ea1909e1a05f8ea5235c6927a0863278f800678286660079e5e296894e16984f27a58fde19192d252692ea93748a30079e5e0019e0a18c9e3e169931d221c01e7978006782863278f85a62078b6d1a4c94e263897a0079e5e0019e0a79b881e18c9e3e78b866629985a64788b6d18cc01e797800678286321a4881e6ac897a79b46930019e0a2289daa01b869218c801e13c88d6253897a48b851e4a994724cc888679b48d72359e6e4c886922db929e525901e2a09e2d407c6da18c41a30688e4d235c6320019e0a2289daa01b86920079e5e13c86da46a9e2e7a68676459851e4a792aa52594464b394660019e0a2289daa18c86da78b86763bd90fe3aa88d5228c8a240793224d1501f18c86da78b901e4d1dcea79b501f1a488a26ac8b6e4a794962a0d2ce18c89071bda5f6235c00678284f21bc864a05f9dbd228c6322639e2e0019e0a25e9e6e19c894e0079e5e207869295c8b6d1a4c6320079e5e0019e0a16186e678646331a488a248b9daa0019e0a73b843273a9e6e19c9e2e4dca4ea1a488a248b9daa18c801e797800678284f2260818e79b81fe20780560269e8a3be86d60fc9e1a4ad85862a048a30079e5e0019e0a22888d6207890679b48d72288632235878e66c48d71a488d621388a22539e820079e5e0019e0a13c858678686ea76f86d678b817e27186424d194464b649c72928a05240c6d64a09e2d235c8a21a488d615f8a4a25389024c792a627594724079e6d240c01e79780062409e09235c8a218c88d60079e5e0019e0a24099b1235c01e79780067829cee16185b67869e923d2857a1e6803e03680d61fa8ebe4388fca3f18e0636e48a318c88d6228801e797800678289026889a1a23199b1228c8d67a086320079e5e0019e0a29799be16188a278648d71a4894e0079e5e0019e0a13c9cee15f88d678b89c678691ea525929e4c7882a20b881e7729e9a79b955226185263be9e8a0289106907531f0019e0a13c8b6e147955279b49c715f88d678b8692253801e797800678284f21789e923bb85621bb9e963f786464b594724a98522240c82a20b9dca02b9e99228c8a246f48d71a49e8218c801e7978006782898279b881e2939a211a4de8218c801e7979ab21a4857e2359e6e29393222db929e52592b61e39a4e25583f278b48d72359ab21a49e8200786322409e5d241ca9a77a4903297878e68848d70019e0a1a4801e7a088d618986d691048d715f9ab20079e5e0019e0a1789e1a216931e2359e6e297a45624148d70079e5e2169ab20019e0a13c93222db929e52592b6518a4ca78b46932359e8218c801e797800678284f21a485868ea9e1a78b86ea76f817e2409e6e293932225597ee19088d24b4949a95b49030079e5e0019e0a1619e1a16d9e923d2a4ae42f8efe3f28e0646a919243888a21f946937a086320019e0a1a49e2e2409e6e95686320079e5e77a8a9a29799bd240d32225599b91a4de82240869279b9ab20079e5e77a8a9a29799e1240dab218c99b1235dab27a0890279b932227188d678b945e8eac01e797800678285861b59e19235d3220079e5e29386320019e0a13c9cee25599ba16185b67869e923d286ea76f817e19092d2526933e235884e28148d766e9a3615e88d600f80da0359a661fc8e0e4388db9271c78e2409e6e4c8801e7979e822939ab218c9a4e2559e2e271857e517cb6e4a794964ada3a9271c01e79786322719323001a54e78249c7293800678299be69385862559e1a1b59e2d240de8218c801e7978006782890278689c615f85b67a490be3bf8f4a3f293222a684ce1eb53230ffa40e0c3838a1f849c70079e5e2409e1a29783a66ac8006782a4664c99322511949a4aa945e2718a9a0ff830e96b87ee7a690ce3bda5c5271c01e6ac89c6383a50e17899e1943c00678284f27a4919e3bb91f214a49c76aca4ae7a489c66c164af42f8efe3d285e23f164670079e5e297890e915d16694f49030e99ab20079e5e0019e0a161885a240931f13c931e4c9949651192b64aa85521538e8a0008529240ca5e24063ab00783f279749c700789c56acc01e7978006782882a20ba5b1227cfde227543f7a59dbe498cfde355463350f9e1a1ba9dbe1a59e2e05f943e78686be79b86e618c4b6f0019e0a13c8b6d18cc6620019e0a13c9e8225586424b3949618c926150fc69678b86620079e5e0019e0a161943e1bc9dbe05f80be274882a20b881e7729e9a79b90de94849d302f84f26ac8556)) (q (ReplayFast.packedGroup 6 0x76a40db0039e820079e4a0019e0a13c83f27a688163bd90da036894e2599e2e1b786d61b89dbe7869e9602f88623ce855e4ad92ba525949a4a792f61f3800a955852d036c01e79283f27a690da0019e0a3bd88160039e8213c9cee1049e2e1429e1a1bb86ea18c9e9676f817e19492d651c92fa50687ca1f4884e21480227978eb23c98f2a2739e9292b80da035917a4618db9142c41278b801e79283f27a690da0019e0a205800e7a084f221887ca4bf94464b092da1459dbe1be9e963f78f3a142451705f80be3d18651104c01e79283f27a690da0019e0a205800e7a084f21b786d61b89dbe7869e9621880be3ce87ca93c855d0fcc00e7a0801e792800678284f210485163b88e8a3be8eee7a29e9242f83f21b786d61a58fea76f9e1a40b886202f8c1e46a855e76a9e6e4ad868a2548806295a4a50fcc412145800e7a0801e79280067829e2e25983f276f86ea786879a21892d651c85111e6c00e7a0801e79289661e645133a48e8a13c92be4be855214487c90fcc00e7a0801e7929e2e25988d60019e0a10485163bb9e9213c820205f873a194a4ae4b592d246094725269e5e4af933e0fc48d710485163a2800e7a0801e792800678284f21b886ee1be9e2e7869dbe259886202f817e157a53a19444130039e820079e4a0019e0a13c8e9e18c9e1a21884127a586e21be9e2e76f896602f855e4ae949a4b4879b4a0a525104c01e792800e7a08412254a525104c00678284f218c9e1a3a7801e792800e7a088623f79e2e1b79dbe02f855e4ae949a4bd86963aa87ca201841297a9e6d18cc6d61bba5f678b45170039e820079e4a1458f2618c884e21888527869e5e1bb85da7a58f2a7a48f024608fc61e688d518ccf260039e820079e4a0019e0a13c86327a586e21bb86fa78b9e1a76f89663cd80be05f9e921948f0242c92d651c92be153857e161917e3f146333a8800e7a0801e792800678284f23ce8f2a7869e921b586ea1789e2e76f896605f86524b592d251c949a4be933e1f587ca27183061fe9dca797918296043f30039e820079e4a21483f22979e2e2598a05145d1f218c9e92145a5251a4d07a40f45170039e820079e4a0019e0a13c8806145867278b86de1b59dbe78680be218858e2ea91ba14a463347c800e7a0801e792800678284f242f91aa79b8952201851619c868a78b9daa1b786d676f9e1a02f886215792b64af949651c929e4d0866214aa4ea271857e1eb45170079e4a0019e0a201800e7a0895213c852e4a794964ad92ce191890278b9e1a1b788629519dbd142c55e0048651003c00678284f218c857e1459e2e003866619c86761439e3e79b9daa1b986f21bd8a7e7869dbe7a5858616380be05f8fde3ce9e5e7a4850a19492d651c92be506855e21388d60079e4a0019e0a13c9e9a1a490da3ac450b0019e0a1459e2e003866678f86321b99e1a1639e921bd9e963ce8fde1bc9dbe05f80be19d9daa19c9e6e143850a0079e4a13c91aa7a690da1a48eb2509934a4b2920215787be00946933bf9cee2ac8ab67a28c1e0268b062c38b861198d65145c6320019e0a1b686fe78f8582786400f18c800678284f200394724b5890678f8582786871a1c5943d003c63215f801e792800678284f24a992be50685161a486e61bc86f67869dbe7a5858616380be3f78f3a7979e921578a86213800e2359e99003c4f220590da003852d235d18224e469314592fa4a9863215f80067829e3e169858216b9e5e7869e920079e4a0019e0a13c86927a68816436852e002807601b87d27729daa256a4e51a4c88a0019e0a13c918247c852e1a482fd145d2fa18c801e792800678284f23a48ef61449e9a1459dca0c187d2256a5251a4ca7a24e45170019e0a3bd9e9a3be9e8a18c85163a384f2028a41e2f58c1e76a817a92846330079e4a0019e0a13c869278686e61bf871a1c59e3e78b9e9676f866649892d651c92a618c489f13c92a64af8526000854d1a4c6922359e6d1a4c69278b801e7928006782880619c889d235c01e792800678288d6228889f1a49e2e0019e0a4c789d24a79dbe52587222279e95235c69278b801e792800678284f21999e3e1bc86f676f9e963f78f3a92392b64ae9496526929e50588d646a9e9a3bd90da14a800f0038eb1235c01e792800678288a3205a53d1a4c01e792800678286da1c39e3e7a58f3a97892b6525929e1a4868219f9daa79b897e2a046930079e4a0019e0a18cce9a4c7401f0019e0a13c801e797863278f85a61a49ab226088a24a794964ad88d6786901e7a091ea78b870a9779dbd47ad01e7a088d678686926ac8982228929e525801e7978006782863278f85a622789d297f501f2359e1a1a49ab226088a24a794964b392b60079e5e0019e0a18c9e3e16984f2216a4ca154854e78b8e9e96a48d72359e821a49ab226088a24a794964b3800678284f21bf871a1c5943e78b498318c9e3e0019e0a19f945a79b48d70079e5e18c9e3e29686922609e2e) (ReplayFast.packedGroup 6 0x478c8b2466517f418906a3b7517703e8b5d281cb6e6748dfe0e98a0666f913e43a953a446911629699ce66c91be46d8e763f8902e27c8cc61e699ca3cf8e624668e9224d8a426324f473498ea70cc8d49296d13e2964b6f2818ea5296d10e4458f45281d13e46d8a5228184c66324a0722799ba294953a3998e8a13484da67497d25aa836a296928652893f62db8a066754b6f32d86563948b6d296c422399848608390726724a532948a5a440c9f2407d13e46f4a5b29698ca3ff8ea73a999bd3ffd13e28891bd296cea666f889e66e8422397913e43a953a44699ce66c91b629687d25f48e0e24b919a3cf8f5b3f887993d1d1b63aad04a4138edd3a9d13e54e91b63f8879a41391da67547d33708d260da833212287d235247bb52893f510ece0e1ee422b0e58229087c43a08784a93a4c8e23a448d73738d262354e9b502935d3a5c4d690c4e933498dce0da83320f0926e49c94a252792864f0848a3888d493a3ce063ec91993a2cdfe2e14bab1968edd28aca2a0e6a3d92e1c4e239f4b6f44699cd28bca2e0bf4b0f0d4834a0144a5b3948a5390c99d1281d04e4128799278cb222e949d339989fa1088489273c7b621249c72d989c34f089835279385241c7b625d490352193c5235cd4a0f088a34f0949e49c489f44f8a1246f47d34f0949e4a247cb3cf91b51f1d13e3e48ede41291b51eec38a101479b44391163b7477750292951c0d286528934d1a9cbce393469f37c9191195cdda39b452701f8525191cdee358455f2ba8d61145c8fa37983c9144c10a4ad949648544133d68f5636e42ff45491bd036cee64588f7d006c69e437804e3b7400f3d68655002c01e792800678284f20369e3e104800a1a0867e76a9e6e1199dca01d88120c1800e006852a4a794964bc87d2436a53d006c0da78f8006782800a19f9a1e79b400f73b80da78f8006782800a1999e2e19f9e6e1988fea262868276a937216b9e923bf902e428800e470400b10480da78f801e792800678284f20bf85161449e1a0029e9216b931e4a794964b392f215787d200683063ff8702772455f14580da78f8006782800a7a485ae4c7929e525943a4b38512786841213c8eaa3a8864678b87067a5907e40f400b145800678284f21dd800a3b88f0614b807e7a2400b0369e3e0bf85161dd800e7a0855e79b8a521449e1a104801e792800678284f21a99dca1e6800a270932e52592ce191870378b870276f825e938400b13c8e8e3aa80091e6c0da78f85160039e821579e6e294841245d92f91a9c0da78f82fe14587764c787621449e1a1a99e5e17a8f4a104801e792800678284f201d830614b8e8a3a38e923bd87d27a692fe46094463f19442428903e7a54777145800e7a080da78f855e79b8a5210491e11a9c00e7a080da78f855e79b8a5214584120079e4a0019e0a21485a61a98b6d157c51610480da78f800e7a0801e7928006782855e79788521698a5a4c786a74a794964ce8a05157c51610480da78f800e7a08a621579ad22789a21145c01e4409e490bfc0da78f800e7a08a620bf45130369e3e0019e0a160801e792800e7a0886210484f24c7929e52592b64bc854e00587c50bfc4120369e3e0039e820079e4a0019e0a13c82fe76f8512786871e1c09e9678b8fde19192d252692ea4218775144c862160876a4bb9472144889d0bfc0da78f800e7a0801e792800678284f20bf9e1a218858202f876a95a854d0bfc5160bf9e5d18ccefe3f145170369e3e0079e4a0019e0a1fe85a61da88864c742ff0079e4a0019e0a145881297b82fd145c4120369e3e0079e4a0019e0a13c86327a5870678b817e3ff92d64b4947252692a64be92ea1459e9a3bd90da002c52e00287d118cc4f242187764bb92e651c94964a992fa50e863214b800a1f48eaa3a8903d18cce8a3a3903d145c0da78f8006782876a1dd857e16085ae41d90867869e927a58f524608f023f1441300383f37a0801e792896678b83f21c080da10482ea78f80067829daa1a09dbe097851615f85a679785ae7a48f4a7a0801e792896678b895279b894e3fa86aa262865e00e857a22484ba59f89fa5b4855f2a59de9145c0da78f800e7a0801e792896678b83f21c09dbe1049daa0978006782806e1a082ea2549e6e13c8516149931e3bb87fa7a49e5e1aa85ea5aa45170369e3e0039e820079e4a2599e2e0fc870276f841276a825e05d8006782806e1a087067a5895279b92a24a9949a51c92ea48d8772072907641f8bd63fa86aa7a4850b3bf902d104c00e7a0801e792896678b894e2a043f30039e820079e4a2599e2e2549e6e25380da78f800678284f2786886216083f276f87127a58f3a15492b6525929e3a9800678285820079e4a1a088a24c743f30369e3e0019e0a78685820079e4a0039e82218895279b896678b894e13c820202f87361538ff24ad92ba525949a4a791e60fc931e1ee841276a806e05d85263a58025104c18e1a9865d0fcc0067828682481818e)))) (q (q (q (ReplayFast.packedGroup 6 0x23f8dda3498e52688833243d8d4a4f0949e51f927245c8d8a0f166433fea3a998fd9c26a0663b075805198dcc8a69c663323483722354e7b3398e7998bc37268e662b43a8699260cb162fa8b5e2609399989c9c22d666232b290ea35764579159171987cd06053840236c8ba5986d18a3d8909d985ce660da8489984d4420f2660f52193894a5d00e6724e9b4a58e9a29d660b4d38a75981ca4666f52fb51c92f9980d18a3bfa5c997fd146248919997ed3b269d652352892869489a3a97dd15228f91bd687d05246d8dae08f9a1d97ccf7603f8ace2d965ef29082fd97ac1ae2fc65e39379381977cd2635165c7357931e2bc902d96cd0f623565ab03f828d969cb162d864e33198e667a58cda33ca59669a9a7269b93820838b162ec94a293865977a58cda69a99d269c65830839a7195ccdf24ec656f4518922464655b44f91918ecce66440a3b1955da6e2b39a75953e40269c51fb00993f247e65470da83c1950ca3266f653f324a5274059a6d78fcc663228ca269c9e3e69b6523399a3b2944c9f266f650f0ff84020e2893993ccdd639b8c6e69c8b224f153cf90d92794d9d40a4f352574d9925593ac3ba939d44249364e34e98c31937d4a24e964d71d7875a5b943cf281816a78d80f603f97f50eec3ce35e83b9932d1921a68da6450913a3bf8e4e3f98edd929d13e296a44f46290e61f159db51093554eccd2a4ec531f34a931d157cd2a15759d33dd8dde03f8b163208b61670d1ce69f59bf41591c1514d45651459bb3678db646458cb3938ffa4058bd15f4d1423e491895aacaf2357541b4c591914ecd11a35953174038ffa50f4c030388ba5281d9d230084e26748c0228199da66f931666e84ca13784d663296aa5f4836a27492864a494a2515926e4ec851603e99c237e94194c5ca2e4c559d391399d1928cbba3935dbf2eb8e4d673d1224448edd671c36a2354c03913a4a25f48a066768de692998ca0da99be23e8c0266e89d24a194a249b83ca674a4ca37e99c203e9dbe5aa4c03674a4ca37a99ce37e99c2364843292998ca92897d20da99be28199da23e89e611c8476393831e9358e5a6718c023a064d728199da37983c249c949e4f08d263518ace4dc99c5932ce7e67464a74c5839a290a3b976fd9be28199da4749dbd928d9b6674d9be28199da47599d1919e41211b64573e3947d046c1320468051913d316910d15228691bd903c422903641f34aa4d5903c86e25d93124cad49e4ca63db3498ace350632302081fd795d4a24c359d71eda32166dce0239f553b418a3a94c5de5628199da27a931667484e23a08e7e3668dfa38099c25f491ae46d8f0e4298fe26758fd240b8f6a33d96aa05a80fa77b53d752893d6363531779589ea66d8a06676953a47399d646b8f0e3fe9346632a3aa4c591be1088a1266e63ab452914e3b753471319345797d1ae3f88f0e40b53474d18a2236d91bd267c9e62675e5779799b628199da66f88ce47491d667599d213784d613296aa5f48946632837237989fe7a599c205a80fa0f29e5649b94a24a18a324ad99b97a5ccfe7a4cdfa39d53634d993617a2d4564ec5e5f66d8a0667699be23391d247599d66748e7e3a08dfa3808d0a670816a5f489465aa80fa77759b303e83c9506ce6628199da474941a67553170de8e6628199da46f89f2284a3b266e928e521931677299b178fd0522c89e1b2ee8c51772d12e230a3d1276ca122768aa976fd9d673ccd0a3a05cef0cc83bd2eacd3239347db289899e26887da2ea5ceb3d28fc96acc1d611d5a1f3388c5d678ccf239d4f9f3e799cb3fe8edd5fbc9da46b555336183bd51bc0fa0ef54672b3a1a510dc43601454633748cae39b529b4d99299517d4864c5545b4ff9443521927550fd14244e8edd509c9e646b541b39d8c663428cf23368cfe5aa99c667299c22ec820e2c58c31501cbba4f1d05231453870dc8a024d05347288a3b91eec7ba4a153433768e5e10892a612250e734c90e5281ca0666f933f44f8a1e46f533b3bf8fc94c8cd2a359531f2ba8d5d4bdc1f23328bba30852b70de89d1498c39a4984b6f34a8d5d281cb6e292913e281953a4ad918a46491be46d8f3e4bd91ae2798fe23bf902e3b781f234c90e621e87e224d803e0118032133a44d4bfd40a50152f744f8a064ad92f346292db42891b54b4c4de39f52cf3f890a214252bf0c387e14adca0638397d237c99ce36f91ae27999ba66c88e20cc91f2632836a27492a78fa83c14a0c36a2745263130a3b948bca46481d0564714b6f2db91f2632416f2ca8db905ac16a00a816d47cd13e47aca4646f47c73e787c52dbd6aa47a97d20da913e28191be46d89f22db9286528934e47c91ae26a8a7622c91921a68e06463cf3e3bf918d47ad6aa44f8a0638391be46d919227c88b224899b60de91ea2db9286528934e29d91f31d990566754b6f39989d21248b6e66e51eb26a91ad2dbc20e6728a32294d0724724a0728197d229484d62db99d1479cf62) (ReplayFast.packedGroup 6 0x13e8649190c4fa190465313e86512b7cab62b74ae32ad8ae12b9cab62b94d4f3498d4d148c4f2148452f13c852d30cce6230c4d4b3498d49350cd2635044973998495121ce661214493399849130fce6230f4c3b3988c3930bce6230b4c373988c3514ac4f214a451f13c851d480d40a48051ef51c91ed487d47248753df52693dd504d49a954536f526936d497d49a49752a352692a14e7d4564e75253515925148ad48648a5407521948138fd49e38f418352781814e6d49e4e6530752793054d2d34a51253f34d294354dfd34a4df53bb4fc93b9490d3f249052234fc922144dd44644d53275119325499d44649953e752593e5477d49647753eb525943944dd47644d4eb35078eb14f9d4123ac53e35088eb14f7d4163ac4e3f4fa8e3d363d3de36353db4f98d8d48ad3da36352034f88d8d060d22a0604027480802547dd1f600951ef47b80254f0cf36156c4f615653a70de848b39984894e3cdda39bce5e39b538b10984be0e084ad4a1ce668ef5277383a5fd10ec92210e464734a864549ac07a49a47df24787dd467cf1e9174aff2af8afd2c2cabe2c2431b34d831935acd2a35a4d6334a8d612f4cac62f44b032af8b012c1cabe2c14b372b08b353e7c006782401f0079e4939ecdfa39e4f7345290e51d8cdfa8fd465713381e6075822f0148b0e0df8401088c14e13381f20b9822208b8b0e99b8e4a9048aee30843cf28197f219583ce6a087627a59a6a35796d23dc8e7e3a08d9e319a5963368cf2938938269c9a6e63694a23988b162eca4264e9820230c4f7335796d27a59a6a0408de623f84ca35998da49ea4e25158e764e38d9637a99d269d9a725019a6e3dbcc9a97c4d5f1379cf11d8d7f20f39a823798a0669f8f6e35796d21eb80f61d88f9e37e8e7e39d84ca636836a4674d5f1378fd64b48e8269a8d9a37a8c663378cf604091b669d9a7269b90322b38e622c58bb230ba5e22d943cf5fc8a0637f92d239f8e765b484ca31980f66368e660f39e966788cda69a9a6e69c8de22c58bb20838c324e994a24e0924649b8b620a285c235943cf5fc8a069a38a0637f92d25b49a7e1d897f203d87ae39d8e7e13298da0da919e05a9ce269a8f727908de23198d660f3927649e91825219456493938e0a28b660838aca69c8d5e331a555467ce66319a3f63339a6e69c8bb2083828a49194a24a193a61248c3627c90324704f9f05a8fd27904d67132a68a0f24d473d8869923ac1f211d46579888d665fc8a06351a68e69e88ea5fc8a065b480f655a919e69a8cae1959146450913a68e83729918e5269d911a3e746574679a6a3768e5e4f0a6461958d864ff94864e292762d883ba3d8919a37ca67669d53c355a8e5269d93b337c93b1467cdda3818fb2466919e4519a3a0dc83ca49c949e68893c23a948eb5fc8a065b480f669f87ae1d88cb6688913e23a83ce8bd9e363818b924664d4769e8a06351a68f23a9a21351d56a9a39a7e9a49a6a0408d4669d8df24ec911a450913a3e7cf9e1a64d479a49a6a99d8d459a4d56a3818fb2341919a4678dae450913a2e58f1a672668f44fa6829a39a6a0408caa9918e5269d8df244691919a3ce064649a2243a911a97e9a7639488d59a2c36a636662f98b83c19a1ca2e69391be10889f29856623359a62269e66830da8372636926268e667f2c98db999ed18a43a88b2235a6770cc9a2199cc0520e3a42599bc1f211b666b55a831e0d7834e0f083660da98da130822a49f66671218e3630c66632c88cd62e9665f2ec8be5996d3fa52793c23498d4243a9189995da3a0dca6473768e5e0f2945a195662322c97f2988a6454eccd2a44693b2357918a0d78f06992d0162c166235fc88b237c9a7668889360cca621351ce523498dda0ee927252793c23518ace9496647688893697ea62328b901e97b9a4e27c98da4d0c36a4d065fb0c7833297e653f381a35f3ec91893a9cdda43a911a69d8d263948ea549fc21e0144d672528d65498ca424984d6769e8d66366927e5fc8a0669a9a823dd88fe98f91b64149a7231e90a2429a35d49fda8269e8dee69d8e52281a53e5fc4d675fc9a7a359927d5aacb123004d676a08d66670531f0dc88754c3cd2a44896a91f2d14e1f24d679889a762819a2234a88fe376956a4c791b6470912a454914a27c9a3a0dca64626a89e669387e677287b64c3a16a528845e4c0947a49b8d660f290ea21185ba45c664746b9122990531f34a956a4149a7298c8d664c791ae69b845e4298c6e861663344891123aa66239888a0596cc33296c6623394a53f23f9a220cc90f6235a632523c36a68ea5ee636527f69ea64669d97f22819a6a6a0a63e992912a34a81023dd88fe376915268e83720f2927a49f9456502938e523a53e45ca6222d9664b28197f26a0a63e9929a69994c1e60d7846d993c47211d835e0d3a639992c1023dd8dda39791b640c905269c8c7a2c58b624e0938a52894864e993fe30b8e1a19566475fc8a0669a81026a08f76)) (q (ReplayFast.packedGroup 6 0x3e74d4769a8d3a99b9a6e2c08ace83748870c68e525fc8dda0bc88b202e83ce77a8e6e05493fa4ff9a6a3e3a60e5108d4a0ef90ea3618d450eada8269e8e525fc8dda39b83ce038831a4fe8f8e977903a69b93f6937a48202e949652798d90c6cd3a0bc80ba0f397f255a831e0ec9dea0478136054a41269aa66e69b8b0251942f302e8e8202e9a7a95582f20c698da6a0956a861a04a98f83aa69d42f30bca5566a080ba0f3825615fa18677a861617f860a054a1b2841a15a69a8f6601d8f6a7c888861df65ff2ec8c310bcc0ba69ea5560bc831a636a66669d956a86183aa812656338d8c310eac22a0d7834e014893e0e6821d0c6d7f2376836a861a5fe0f042f39999a7695580ba55a831e86182f2636842608aa65211b81d624f80520e6831a21e84ad0bcc0ba5fca18601783aa0c780e269e80ba09583ce15fa68669382f23959a6e07c9efa0bd81d217c860e48da106958a1b19a1c43227984710bcd7f23768e6e4fda48202e83ce108848608087920bc666769ea5566a0949a98fce525fc8dda39b93fa3e3a45d955e55669e661f2708b5d958ceee92e9f21525d3f64fea4de3e3a5de2b2903a2bc9a6e69a81f24bd8c2252582e669c8bae0808c31955c0ba0f3a1862479a3a688945a69d911a95c942669392be1eda171516da225fc8dda394833239b945a8ef655347e93e147bcf062c1456f15ba561217cdea39d40bb5fc885e6a08de613084de6369a7a0da80ba33e93fe51091ee935e2220f251ef5fc885e6a0a2225fc885e6a084de69e80ba33e84c263680eb03a9a2133ed38e39591ce69b8cfa69f40eb0da8de6095956655893f64fe93fe920a4de4e694420f0805e0c891ce69f8d063388cfa69a9a7269b80ea2c58bb2395945608491ee48d81c22fc525b4779259670d16635240bb5fc885e6a080ba88897f213098da0da84de69e885e6a099c299140bb5fc885e6a080ba888c8f268840bb955a4d61379a7a5fc885e6a0a22298790ea75f97f213098da0da8e66137885e6a08de609583ce15f956a4fd93fe50194420f0805e98b90761eaa2f61df92ee48780ba44aa55102ed1724f580ba2d1810998be63e69e62235fc84c2636836a1379a7a2179a82379a22251093fe987d9c24e362238d89a2299a83c235a8842942a221955d7f213098da0da84de69e885e6a08de622ca5fe0f2a5560f065ff5fc836a49b944292093fe4e38e2224f848a97cc9f20bf655793584de69e885e6a0831e24f99c298790ea5fc80e295588b21379a7a2179a8237983ce55a8e6e4ff940698391ce69fa5f297f8d62366a55197fda6a2b2a5fe3d89172988cd822d6661f1379a7a2179a824c88d9a98799c33959a6e40599c1987d7f213098da1379a7a2179a823798e6e4fda4829a165ff1ea9016947862197cc5620f365c710c899d965d05246d65571379a7a2179a8255a8dee4c8893e45491ce69fa55398c91b5938cbb230b64d75fc84de69e885e6a08de669d8e5239b93fa3e3a43a917cd4a914d0f6688643b5269a758f1cdae46563bf0f397f222c891e98b54972c48b1669c823a90a54872ba8af144dc3be434c8a29774d473518b6140ecaca2b38af269a50373648eb32ff8e4d2bccfbe2e7485f5fc84c213798da69e836a37694960b59e3669d885e8ef4adb4468b6d2b4d7f269b8e564e393fe5108dda79283ce5fc8fbe2bc8af6151862e22ca66a95c485f5fc8dda69d8e524e393f64fe93fe3e3944203c9a6e2b4885e6749a69217e4de9208d265fc836a399915a09583ce15f95665588b3a3418cd63818fbe2e89a7e69c8b122ec94564f58c2e02c8212521a5de35283c22b58ada434885d2b4da765fc8aca52840f35fc8e524e393fe51093fa3e393f6937a4823498dda0da8e6645695665588cee3328cfa69a9a7269f80ea03c8b1651593d6084949a9778d4a0f08ad2434885e30b8e364408489217d03a40d8eb244d93e221791fa106a615525d49678da3c52f0cc220d38bc201463f72ee9a718f1d7f21379a7a37684c2636836a69da3bf394938e4ff944299d83bd525c4de69e84c26369e365255e4b6888df20f397f2446a5fa95c83c20d788b222f8b0668e8faa790d1464655e374469e0b95c9ce311791ad525d7f23769a76394938e4fd93fa920a4de3e3949669a949e69b99d32b394a399da5dd527d7f25259a6a038836a0f381f2526a5de2b28b424bd9a7251582021e482e9526e6765fc549703897f20da82560f3857e55995622ce8e063efa6622e98b9e69c8b122b29456977821208594870178326042941248654832c88b9551dcc5669c54733c38f124628dae2e543930e48051518cbe630ba4de4e55457398a665512cd2a97147d339487d1511c19290e520b378920950ece0a9874f6f3718f6d3a4ce663a4543713499b51a4cf2a1a4542322da3c5507c74293554173979461149cefa1494d5713d8d55502c5a2914448f399848d153c4f615347d713f87d51f3c4fe1f3455713d8555154c4f6154464b) (ReplayFast.packedGroup 6 0x39594164ff944298393fa3e38cae5fc80fa3768ace5258b662d78d426a08d8645a83c9527d01612d54970f38fb62f044b769e80ba5b4812e69a8cae5fc80fa3769a7e12d9a6e39594164fe93fe3e3a60e51099d269d8f66521cdf295c911a0c78b6e0ef8aca4e7cd862d7527b02081fe00e815d12dda7e69e84b63d9d1ce6a044b712d8c0378d9a7512dda7e69e80ba5b4812e69a8cae5fc80fa13b84263768e5250593fe98391ce6a084b63648c023d88b622c5a3f63934c0369e812e69a80ba5b48cae69f91ce6a08bc33d99a2112dc12e69a80ba5b49a7a394941650392564ffa60e5fc80fa32b800a13b8426376956a2f084b63008f622d88b122c5a42a69c4c0302e96d204b97f269a80fa69e8cae394927912dc202030828205781ae021847a46aa4c904bc0ba13b84265fc9a7a37696d20f3812e3008fba4e79a6e3288e5639b93f64ffa4de510949669d8d2a37b9a2212d949e521915236e549f5fc9a8268888f23768e5e68e893e0dc912e4479d7e5aa93d5525da7a4e79a6e39597f237680ba5b48ca239b93fa3e3812e6a0a67691754670e69465521c39a1f78202519ca3a12e539f4058c0149fc0ba78f96d1300c12e98b44b736c8c0212d4c4f9058c4e2f4412f02e9a7a5b483ce3ef812e6889e3669d8f66328a5253d9d7f23768e525168e6e1a693fa3e38ea504bce060f38fbe5fc9a7a37680ba5b49a7e32d812e69b8e5639b93f64fea4de4e68f6649ecbc20e7d13e466412f69e80ba5b48cb60f38fbe5fc8dda55a812e69d8e525168e6e4fe8f8e0e7511f0dc88be0f24f6702e96d20f380e22bc8ba62b28b122c89a722ec8bea0968c311f7cb122c887dd33ec37223683c9051d7f20519a212f0c3ce5fc88b2247a655051c01e3e78f6620483b904bcdf22ba9486157814604b845a2f04ccb2c58c311f7e5fe69c47ab0238b0112dc3660e683ca22f9a390e7ce0644f919643aa67635240bb02e8c6612d87aa3a043930e783911eac4de12d456f37f8e7512dc0ba69e87de69b8c9269a8c660f3815215b8fba31b9a721ea84b66a097f23768b9e2b2a66237b9a7669b8e563978cca33ea4f231390c933ed3fa3e394a1332c2ea0268ad33c4a5d51f7d01615be62e12dda7a02e83ce15b9a7e3ed901669b8c9231b9a6a12d9a7115bccaa3219a6a69c81523818fbe99844b70548e0699844372b3a5de2f983af4e793c90bcddca693421f152862102ec21e6a097f288880b903ace5a2b3a62697740bb02e97f20bc80ea3409a6a378821e10d8cf669b8d0a69f8cde69c9a823da83ae9a083c10ebcb1649ea4362d68ace0eb443799d83af69d823b37a8e7d08ac1e611f421f03a80f337f92d103ac2f202e97f269e80f233e93f693780ea0d98d860dc836a68e98da290915212d820208e9a720eb91c903ad7f203c9a7a37682f233e93fe51080ea88883c103ac0f20bc80ba0f397f255a80ea038811e04d82aa0879a7a3768cfa4ff944293540eb5fca6820c782f202e956a5269a7603a98da08a8426994846e0a781d699c438f0e3805103ac31e5fc9a7a0bc80f233e93f692080ba0f3956a03aa686693842212284861e489f2280820268e82e2454856207581e615b839222b40eb69e83ce02e82f25fc80f233e93f6920a4de3329a6e39588b203aa645087c3660da98da087843612a40f369e9a8252780f10ebd03230e40f35fc82f20eb93fe5108dda02e80f203882aa51983bd0ebd38e394949669d40f32b497f237682f202e956a03c9a760d7834e68894964ff94428efa66a22f9a3a49f98da0eb836a0ef43af55a80ba0d7834e5fc9a2237682f252593fe510a66a22f9a3a49f98da0f393f6937a48237c83ae33287de4469e4a2db47df37c8cd63ef87de69c911e35685462e8862e2c482ce6704ccb33b8cca07c9a6a69c8b16670527f08a839a49f59c351582021e482e1525cdf24e38e5669b903b4468c122db40f35fc8dda0f38e525168e6e4fe93fe3e39442352a5de43a8aca40e9a6a2b39a6e9a083be07c82f202e83ce1e480f20b882366364ad30bc80ba0f3956a2b4811e04d82c29194ad35258ad202e9dc25fc8dda0bc83ce3948e6e4fe8f8e352a5de43a8aca40e9a6a2b39a6e99b842603c98d940ece063efa3c62e84ad35fc8dda0f3945a247a3be69d9a3a49b8372920903a2b441ab06a8051527da820c7949a525e57269d4ad337c8d620bc80ba99b846e0b38ad1519c3660daa426636503b10584321099a4e6368a02122488769a831b37e8e850bcc0ba3a097f20bc831a8889a810c6c88602ea04a0c69a760bc82560f3857e5fc95620d79a2222f9a3a451903a4478d5a151a1a684187fa207852601fa17286592ae92c846648ea13a9749ef940ecdf222ca1b62db919620b8f06151a105221d7f20bca2220f380ba5fc82f20ec831e77a815204d811e0c69a7655a9a8237ca412358932299b83ab3c68b050c6da7a5fc8dda0c683aa0bc8e5239b93fa3e399c10eada7a6a083aa2214f6700787fa))) (q (q (ReplayFast.packedGroup 6 0x221da7669f812e060a4326a08ea669a8f6a5fc80ba5b480fa221939269ba67627153935fc945a10998da0da841669f812e060a4326a08ea669a8f6a02e96d203e88864e48d9a3a08cc646f9a7227c8b161228b6290d9291516da7e04b818290c9a823a99a6a3da97f202e96d203e888652689c669b93923648d9a3a08cc646d9a7239390322c58bae2d8a5e230b49c72b38e5a271a5dd4e4c12e39f4ea704b8145060da7e69e81820ef8f652f0c64611b8af679243bf34a83ce95c911a37c835e2db83be11491ad0efd13e46291064e4418369e9a7e69d8f665fc80ba5b483be3819a6a03e9a7a69f88863948e6e4ff944298393fa3e3949a35281823d88bc10efda7a02e96d25fc9a7e2218e5239b93fe510a60e4fe8f8e5219a6a03e91ce6a08ea6516949a35283be06083723d89e4268e548769f9a7a521a62d525d0ea352548722183ce3ef8bc1519c09a2c14887319812e02e96d232d8cb22219a794ecc36a08383be12dd44212d538306181fd40eccf23369a6e69c8ace2c5a61e350431b33f83190bccb1608384b69838b61060cb662d88d3e554414737e8e7d04bd7f20bc9a6a37880ba5b480fa060812e31981466a0903a69e8cda1329a726369a222c5820e0da88f298484b540ec2f269a818202e96d240e94164c5ce56949503b0519a8202e8e6a13b842640e9a765fc82f269a8de25b480fa060812e319956a4ffa60e5108cfa68e94661289a2223c83ba0f2831e3618b5e2b28d6235a8d9a98c91c540ed7f20bc9a6a37880ba5b480fa060812e319903a69e8cf233684ca69b9a726368ace2c5820e0da8b5e98384b540ec2f269a8182528a525051c2f2060956a0519a764c593b1051c18204b8c665259a7a33c81463969a6d359caca0c78d61300cd860f2414706083ce3ed8d265fc82f269a8de204b8c6602e96d239c8cda132814669c98da44a8e622c5820e0da94850bcc18204b8c6602e97f233f8cd233a9a7a13b9a7269b8dda1098bb23958e6e4fd93fe795a4de5108c026a08d6669d9a2223c82f20c783c2361837230c9a3a08094650bccdee55a932298ca5ee4709a3a27c8a360dc82f1359cc026a0818204b8cfe69e97f23768c6633a9a6e3958e6e4fe8f8e526a45d300c18204b8cfe7829a7925ac08e057418340e84ca0609a7634a97f23009a82379938269b812e40e8e7269f8c6602e96d2636836a86c9a4e688842223c896a69c8cce69a80fa359926e920848a2809a3a559d072558d15246d496b0da8de62ec820e121928e4a494065109e8a0f08c3630c831e360932243a907a45c418340e84ca4e09a6e39697f23009a82379812e40e9a7e31980ba5b496aa636812e4e0a3f636980ba86c9a4e10897f20da8e6644a9a6e3968d263009a823798c665b483ce15f95665588bb208384864a2928e4a48e3e510945e48a9e8a2c68b1e30d903245491c268e89f22368cfa21d886e0f080ee155830625a92ba50481b606063f740e84ca4e09a6e39697f23009a82379812e40e9a7e31980ba5b498da0daa3f65aada723339a6a03e8ace3daa4525aa63f769ba3bf2eca1a7083a221300d03a1328c014e4cfbe3ea8b05240d7f23739442240a3be98a8d49051c3ce5fca1a646683720514c0330098da4e09a6e40e8e5a8fd9a6a2b3913e4e461b310c89e686c53935fc80ba5b480fa37398da0da812e39c8c668698f622d996aa4e490ea484919222c8d658fdd38269b8e5a5fc836a04b903a39c83ce3ef913e869538304b903a69f8c6602e96d25fc8ce63319a6a69c80fa3788b169059a823da8b624e0a482937a3f613298d9905d03a132812e40e8ce669a8cc669c8b165fc8de202e96d203e8e7231998da0da820e12d94420efa5fa68863f70da945708394558f1ca3646f622346f91b627c90321248c3605bde8a4a440cf033816d869d7f299e919978dc332235503b69f812e02e9a7a13b84268698d1a3478bba78d9a82483812e888903a69d62235fc8dda04b8c66394945a39b93fa3e38ea64648da639361b346b8e4e3c38fe640b61a769e9a7e7828f6578dd1ce69e5e0b04b8c660f38fbe78d869a5169e0a69d5e3704b8c664468bc269d59c330681fd44dcf8e9148d413a9cea6688412f04b9e362179a766709a6e3969e9669a8ace02e97f25b480fa15b9a8237984ca636836a90e9135837c8a20ee5e3769f97f204b856e6a08de602e96d26709a6e329885e39d9a7637e8e5a69a80fa3da8ace5aa8b664599e364e45e4b06281fd670d7f204b84ca636836a15b9a8237980ba5b4876239d9a6a36699c203e91be27c84924a3944233e8a3e68e4d8f363a4362d85e3f080820e9535e374848d65670c2026705d7f021815d674c08230859c30839a722ee907231656ab2d9949f2708d41521d22a12dd28e4eb9455051c91e68e412f02e96d25fc9a7a13b8dda109812e69a80fa32b84b65279a6e39594164ffa60e51094a269d8146521927a6a08cfa68e9466030815e021808e11e91aa35a54a302e96d2) (ReplayFast.packedGroup 5 0x31986a651dda8243d93934e48d491a9cc6602e831e3828e52370956a3ec86a62e88aca97793933e393fa39b538b3618c311a9c35236b8da22ca8b2694f8b0e90486a61e64fa30c79a6e02e8e0a69d8e52370938a6a088ee43d8d4a4ef8f8e937947e4e48f623e89172975912a3608b9a2c891b669c9032516cc6e938539369b80ba3828ba62e78b2218f9a7231b9e9a89485ba8e8538b3ec8ba62e78dae18fa53d44dda7644d901669b80ba38284020e098da4e28d0622196d14e2ce0a1008db22e98fb2943513702e8e0a69d8e52370956a12f84ce63696d24059a6e3288e6e4fe8f8e221831e0fa8d4a68890ea43d941a6a048873288dc23948e6e4fda4de4fe939a92088863349a722ec820e30c8d8612184161089a4e279a5ea11e48873288dc23948e6e4fda4de1f793fa02e8e0a2e688862b291366a053170839475221c0ba3828e523708fb22218ba639b8b2298d47df2c8a5821f7503b2b28ba1221c0ba3828fb22e98b9e36b8aca996412f69f9a7a69d812e3d9422328084224e9412f69e812e02e8e0a088412f02e812e22198da3a9ca464e2488769f96d232d8e523708e6e4fda482221422f0e1822d302cb9e2e98aee2c48da22caa41276f8c31088d56a08848875b49e3e221490338d8485221d01e27c848e12484220de9a4e28b9a390f3cb22345412f69f8f6602e8e0a55a812e088d13e08891b60efd06a3d6422344f918a46d8efe060cfe240b412f02e956a33b822102ec12e02e96d25fc888606083be90c9e966a09a6a39f8e8203e8dea3198cf269d9a6e396a45240e43bf221818202e96d25fc9a7a24083be37b9a6a32b8c0a69e80ba5b489020ef8dee69a8cae5fc80fa3668886060812e55a8d2a46d905263290a600e802e0579de90efc9025fc9a7a22181820f383be302c41610998da4c58ea50f3c0ba5b483ce3198cae3288c8a69a9a6e69c8fba2f0caea52043bf5fc80ba5b48bc269a80fa0ef9a822409a2223c9a7a221818204b8c0a0c783ba51093fe4c5938d302cd2a3938d6211b809a3029e492f0c88606097f20ef9a822409a2223c80ba69e812e2f0831e4059a6e3958e6e4ff94420f083725234bc334a855e2f043bf0ef890149fd13e462490369e890269d4ea70da8e6e4fda48266f89f2122490302e96d222181822408cae49f9a69240d49a394888639b93fa4ff8f8e3528902271e4526a0490322181820f38fb6240488704b97f23768de669ea4326a04183060888604b8239)) (q (ReplayFast.packedGroup 3 0x10889e669348ef302847a68890f623b91aa8d84c0b5b481ae07f828206481864c5488755a8fb21a68e8e443911645099c91a9da763948dc202e86a63ee88860c79a224059a6e3029136319947638289323a38db6103513702e86a63ee9a7622190160d48b9e403a5d5302c0ba3828e5237084be13398da5b48ca239b93f64fea4de3e387de40ea5dd221c0ba3828c0a100943a36c83825b48ba66368cea2219a6d302c0ba3828e52370956a12f84ce63696d22219a6e33a9e3e2e98b2269c8c8a39b8c0a3e8de8a50046a702e9a763948dc2281901644d831e0d49a2214d8fa2) (ReplayFast.packedGroup 2 0x2e814204a814e30283ee2214c0b3ec80ba49d956a382a41211ba68640581fe01187e292948ef0e0a4251f7d56a02e814204aa4120558a0605396d20388e5237084be0f983f663688866a0901669b8ca239b93f6503a48293792561f788ee3349a722ec820e30c828236181ae121847a))))) (ReplayFast.packedGroup 1 0x23bd56a90496d202e846e9a1901669b81fe328818623b9a4e3948dc2636842239ba5224fd4887))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,14315832778760),(2,27952979976),(3,26757124263),(6,8636282449259699),(7,14311925769224),(9,7316170302288301060),(43,32931145365),(46,13217264861228),(51,8670227179314823),(54,12674429190720552),(58,960818955081270725652),(60,65389201),(70,6836301899043977),(75,2217651987036582740012),(81,59085472),(90,13766483845257),(91,171807),(96,16524812327084),(98,55122571),(104,28238763659),(106,955710431591010212580484),(135,8174891678371879),(136,38401764895),(138,12940775334533),(139,1995748793305388355716),(142,59091616),(188,491939214894153164399112),(191,97463),(192,199475),(198,32405557920),(227,6836714885155972),(228,13356179985540),(231,33481142456),(234,16863704746628),(235,174925),(238,19248976242696),(239,33484562114),(243,4331351331427421840),(252,7331424369669640),(255,12665898739848),(260,15903245291158),(269,850138490639013679636),(270,17135753573012),(282,117436),(289,19657937923086),(290,19662099985430),(291,19662099985422),(292,19662099983374),(293,10066995192540174),(301,5064866169173584910),(322,16524142549164),(324,5316783586016496644),(325,9859947972275208),(327,10277415978813956),(328,10280715588489253),(329,10278584209918498),(330,10280715587439108),(331,10280715588487684),(339,20210784423430),(340,20217230544935),(341,20217226874374),(342,10351222039006726),(343,14872049193620),(347,65389264),(390,1173364647401716808240264),(396,17074703682728),(399,32936921749),(400,20486200251914),(401,28641167508),(402,20492642702858),(403,10351841726713381),(404,20492646372874),(405,3897946379811885190),(420,49152840809),(422,33484296376),(423,17144231340728),(425,1140049304904735584976940),(448,164639),(460,5840788570236004868),(472,59087561),(477,219935),(486,17144094510274),(490,14595962014345),(494,181023),(497,17143693693634),(498,119527),(499,10774259140945426),(500,548690875448853006136345),(501,10774259678340626),(502,4151347050877644442),(503,583653214708889792160235564),(535,59091664),(545,1178095714556764766896172),(551,65372859),(552,174873),(565,2092913038010362900),(570,14112767685777),(571,152989998442472678443342445707308),(576,19663844813838),(577,2898338761752727808538),(602,7050432593597062),(608,435270817099997948942344),(610,16105769883291),(612,208757),(615,25550480538),(624,174921),(625,4474338065268375596),(627,2842890372702675954196),(628,19662509981206),(630,25953132704),(632,8177645703238280),(641,23129511976),(650,25146769567),(651,95927),(660,64593598),(662,33484563138),(672,48846477),(692,28507736708),(694,33476946628),(695,11406618723912196),(696,11406619797654020),(697,11406619798702596),(700,8775229330510472),(703,15696548434117),(704,14595962014340),(705,15695473642116),(706,15696547383940),(707,13352152929414),(717,15833181032070),(731,32805857988),(737,59093185),(743,15970888681608),(746,63804570),(752,4186954943791209161),(756,16108059989642),(762,5984022775561750540),(768,9857681042977288),(779,11759150178276422),(780,11757088458443790),(781,11759150178276366),(782,11759150178274318),(783,11759150042745870),(787,4312844007964745354),(818,11757088458445326),(830,9859951067148808),(848,11970670340647492),(849,34624953508910391582354408426237351956),(850,11970670340647444),(851,11970669802981396),(853,10492233063878159),(855,63292049),(856,29046966420),(857,29046901269),(858,32805062804),(859,23380216293908),(867,285798488128400087401901064),(901,1173142601290717876267153),(911,7516303143849202714),(923,24202299093072),(926,30252831392),(930,65389249),(932,2092665373828857369),(933,65389209),(934,10102389892739120),(937,81561),(938,16662522611906),(939,9434640316897796),(940,28240616090),(977,6128983214411508249),(982,17144095820994),(985,4474338064734650412),(987,5912985871642284561),(988,64087730),(994,12674635349135400),(995,213845),(999,14311925762056),(1000,181071),(1012,17074703667368),(1013,30251761809),(1023,65372831),(1031,127678),(1037,29180140186),(1038,8177644761321541),(1076,9893142582298644),(1077,13150433142418),(1081,33081648818),(1086,44912805),(1088,127551),(1089,28239563418),(1095,9857678894707208),(1117,3026854114932902867473),(1119,32543459522),(1123,32139219112),(1127,17075369240229),(1134,151333),(1143,7009925527627107332),(1144,17144228196409),(1145,17144223945273),(1146,126111),(1147,16039071025796),(1148,127647),(1149,7172055114212445188),(1150,7298155903778819076),(1151,207637),(1152,7732335187937758230),(1153,64611006),(1154,3479087575113048270856),(1155,56988826),(1156,221977),(1159,203529),(1160,207625),(1162,7588219999861902358),(1163,64610975),(1164,201485),(1166,207629),(1168,207631),(1172,217873),(1173,221969),(1174,4992312894565125124),(1175,201493),(1176,48053905),(1177,204565),(1178,22280833894933),(1181,33481125529),(1182,3681986010541005449),(1183,33484296408),(1184,19662509981209),(1185,19662508932634),(1189,32543984834),(1190,221983),(1192,201509),(1193,10103969626205204),(1197,19662509993503),(1199,25012299413),(1203,32139221164),(1204,59093137),(1206,64611049),(1212,17144231355096),(1213,27836909713),(1214,203571),(1215,220001),(1217,213813),(1219,30792592073),(1223,5588619561984085017),(1224,32805857940),(1225,204601),(1226,213819),(1229,204605),(1230,16524007542952),(1231,127681),(1232,1749582148462719508),(1233,98975),(1234,208751),(1240,222017),(1241,219989),(1243,201541),(1244,28239541389),(1246,207685),(1247,208709),(1248,7189451021032068),(1249,1749476389053805076),(1250,11757088458419726),(1251,24202299088921),(1252,2093089445217869844),(1254,213837),(1255,5911824443227778568),(1257,19662106279450),(1260,416307545857999120638472),(1262,207697),(1264,10351428197436934),(1265,16589365548230),(1267,168729),(1269,7444104811786046486),(1270,7786378383466204182),(1271,7083676930625537058),(1272,7281835314229838882),(1273,7011619336587609122),(1274,199535),(1275,15696546568836),(1276,208745),(1281,215929),(1282,20217629262857),(1284,7081983121665035268),(1285,24202299085329),(1286,8777708605637816),(1287,8456088395735593),(1288,5552520602782034452),(1289,125115),(1293,59081369),(1295,17144362944706),(1296,215833),(1297,16662251280013),(1298,4403973595019449004),(1300,217969),(1301,3085761198471216114705),(1302,11759152459979334),(1303,215863),(1304,1016231068905857649732),(1305,15695473642125),(1306,1081191693958719480836),(1307,5047132827281795089),(1308,8776882361311433),(1314,30253618330),(1317,11979535153146388),(1319,11583642247670340),(1358,33214548162),(1368,122039),(1369,106167),(1496,8458432946446417),(1524,17143962128088),(1531,64062139),(1586,8493892463309962),(1644,5047132831443332113),(1645,59064473),(1646,33484271767),(1647,123582),(1648,7365372880950404),(1649,2092913038011937300),(1651,16867739151042),(1652,7332464050639493),(1653,1755761603414925012533),(1654,164633),(1656,32405565645),(1671,63282833),(1708,12940776907403),(1848,64045717),(1850,8460291593556135),(1851,5047133655674399752),(1852,32405536913),(1887,7047339814490758),(1897,6907425749764101),(1906,5588725115503012374),(1926,16383207119558),(1933,2092913038017704470),(1938,7402760035179140),(1941,211767),(1943,16524806027436),(1954,217935),(1956,59089097),(1957,63292105),(1992,10280714513697284),(2103,23440864323592),(2153,4434362221878586385),(2156,16520913712812),(2159,22860613667),(2184,4434362221878586382),(2248,7189451020506249),(2263,8777846453809353),(2281,32528492181),(2282,33213237442),(2283,30646815381),(2284,19687204994586),(2285,8738942885097529),(2286,25543392918),(2287,4434362222281239569),(2288,4476101559684493364),(2289,64583327),(2290,4186954117812408985),(2291,8706509853774489),(2292,2861373215942148647446),(2293,5588619768545176086),(2294,6128983214411520585),(2295,32541082797),(2296,32541088450),(2297,16105367230107),(2298,147225),(2299,10103969626205192),(2300,23261685900),(2302,16383207117454),(2303,25550477978),(2304,27836912270),(2305,59088585),(2306,16383070510219),(2307,295535712162958065967578646),(2308,26078940292),(2310,12674428250394664),(2311,32805065364),(2312,20143009196076),(2313,21516594318),(2315,15489719176334),(2316,65389216),(2317,217929),(2319,59088529),(2320,98999),(2321,17074703682760),(2322,4474620919341420601),(2323,4494257384350385330),(2324,3464824556602294316),(2325,6147175325250924600),(2326,4474618169488599049),(2328,63530651),(2330,7331431376265281),(2331,2291726979639946567695),(2332,17068250198680),(2333,5174290599591316502),(2334,49903274),(2335,8742248285573317),(2336,211743),(2337,147217),(2338,122073),(2339,10351220562611727),(2340,30254932128),(2341,12806297311397),(2342,6733227524708517),(2343,7155734524663464994),(2344,28240091802),(2346,16861283309733),(2347,33347166887),(2349,27295045803),(2350,203557),(2351,30646815373),(2352,26486067365),(2353,45174949),(2355,32932193938),(2356,166669),(2358,6838707347852420),(2359,211791),(2360,11759150178277958),(2361,144145),(2362,18767939905544),(2363,201523),(2365,45173380),(2366,45173397),(2367,46484117),(2368,199467),(2369,31317905573),(2370,51730597),(2372,123455),(2373,25009673866),(2374,28506688165),(2375,27432946341),(2378,7085760042308740),(2379,46485669),(2380,25550747314),(2381,201515),(2382,153383),(2383,17144231355081),(2384,123579),(2385,9857679023157780),(2386,45173389),(2388,276136600307031751799606276),(2390,33484288184),(2391,16860746438821),(2392,11757088457373198),(2393,55150234),(2394,156455),(2395,17143955549849),(2396,65383060),(2397,51728549),(2398,61711514),(2399,32928516757),(2401,30651271812),(2402,32928518309),(2403,6489412817049899047),(2404,44124717),(2405,64611023),(2406,7335878509758284834),(2407,203559),(2408,199463),(2409,5912387943879447048),(2410,4902736167321215500),(2411,32932193941),(2412,2182985030565114390),(2413,49631397),(2414,44124813),(2415,204661),(2416,191301),(2417,49903282),(2418,8460704588861608),(2419,8670227170405511),(2421,15696548432516),(2422,44124804),(2423,11969020535539732),(2424,171849),(2425,5516420955713332775),(2427,93855),(2428,93759),(2429,183),(2431,11757088459230222),(2432,2301059780721770598568),(2433,123551),(2434,14500436403843120),(2435,215881),(2437,19662099985433),(2438,1740131925475085002514480),(2440,5912916810046411332),(2444,16868681034434),(2446,6835820727438468),(2448,33215072450),(2449,1750639122732821512),(2450,8495128609391748),(2451,3843905591481803398),(2452,14658763825797),(2455,11687544483519044),(2459,14109008013457),(2463,8671258779161238),(2465,49102996)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s38701,get4 s38701 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s38701 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4f38b65389c20e2c5922a3898c3199ad072470666737983c1998c23a51f665b10c84752a5c9ea287878e2aa8a1e56799be46f8a96452914e8f766571f990e246f59cf67397ed993c9ea960525f4978341990cbca014663f37b855d98ed3723f98bd198dcdee2e9662f3b18fc198ac0920268d6108ac35e08a66273bf86218d8e41299347a3319892a1e89b1e31e8c926ce9b324148bba3148dae46d47a331987a224a95ae0549f0e3eea3624329b3a3f88f1231ba3aa6cc91be3078a8a0bd6363334a361987cf824fc92b1984cc6631b8c92609981e4148fba4326603473983197ecade4db923d08ccb3208c8c5597ac09611f421f0dc944251783ca21d80e208765d33bb9f22966d1ba15565831e89309955ced24495f0f0549f0d8fcc1ee8fc5e9f0259e9d954c1e698e654f1ed9945949c0ba2b765231f990de46b650f280837a77284224c6877612564f310984714c2c4da2aa49cf352930a27364d74889431932cc4a34564b32ec8c35790ddca7d882215b4c3720da98f512cc372790439746f914a5b491ad0e3c3960e3423708d84b1929ca7a46b646798391622d64d8f3988b163636457372a456352645f46b8a7a46f645333d8e8190ec0e22e65dcb0de9dc990acf3295464173b4902d8a6c42a2f48e4d871c42a1f85f631dd931969cda72125538b3968ace4e25dcb2809dc94a9c37a4a993a54eccb164ec484b352930a2125f3f7e086768a6523792e92357c3cfba3418b9d7c2e516671d9c67c39f0a8a2868a7cf5f0f199868219f9f497c2c67219d9f6d671d9c687c9f0e19ea1c5671d9c67c2868687459c719b866a7c658db19986827d84ecb3b2912551fc92a6364d6f27a8aa92d1ce526714b3f3498b3e4ef93d23e393d6484947e0f18b4645c4d4f0da92a69854b43028a5d510dce5a2ec84352cfcd2635b8d4e2d083c649b92124f594922cf4b432d08b524f5947a45c53b303e93b18fdc37a0dc97cd2e3ce5a3524b732e38b7236e63b38ec8c55273c9b627363b31c88c518e8cf1e44943af3968bf20eb8d497a7cf167a7636341490c97a7c6ce1515e9b2b3a5dd790c36a64c5e3f02483614c2d3664c25e0b94d92e977ade9e76b82727f15dbf33b81f20ba46472bd835e19147bb1ee9a39688ce063ec8b952a5ca8a2a59a2246f91ae4008f0e8ea5a8300b815d69fe59a039802569ecc4a3465a774308e7569cc16e30e5a6f795926d69ae3a61fa847a011803207f58db5f48f0e4498eda6365a4f5f48f0e10c8a1247091be3f88da6959a3a92cfcb3e45c5a3b3948e6d688ca8a2a59e5e4704a0f28398014c5d3160884a532878a51672cdb612e58db28798013e6cf9a3eb8edd600d7d25fccf0e54ed1be54e91c15f4c9ea46b56d33c391255aacf0e55acfe23b753e34f8937a2b74903083890230d55533ef9199196c65a26854a30838485380ce026008dda6aa4e033738dc260140bb4df92b1007c01e02e8e0239f80ba135801d417d0664178edd526cf122c1548344b88c245c501346d91be40c89f24048c39506cb3636e4ccb0838cc94e2cd420eb8bf549dc02a0944beb3968bea0eb8d41404d3b64a6848d3edd38a1214fab920848d10ed3f639b401f02e801e10e8df655a83564c88f6f98c8f6727191b510ec0ba007835610e4d472c88c5110ec01e69f9a7a95c8f6504bc386100401f0078faa04b843a69e49c7403a64110eda76394831e370843a3528f8e4fe8e6e69a80ba32b8c7a32496d269c901269b443b02e9a2269d956a43a90f65099a82383941a5f489224af8ffa4038ede44e90e5007cfaa04b9a7a49d9a6a69d8e5237080ba9a19a4e4059a6e3248ace0078fb66a0a45235093be4f29e56937a43652091b64708d9a36d915227c84026889a3a038939e772401f69d9a6a4059a6e2b38c923948dc2281801e35093ca90d843a6a08f763db8b5a5b48b166879a7110ed56a29680ba38392f1007da7627190ea3fe8a0669a901669b8c929a19a4e02e956a383843a5f49a2268e87b635196d203f900e3b7913a439918a1f890ba00f8032058801d523c09a2c04d4768890ea02e8e0e5f4843a3fe9a7669a9a6e2b3a68655a900e14e8afe3b7913a439918a1f890ba00c842a35188428914fb738389323ed8db6101527769d812e69a9a7a3ea901669b8ace3948dc23248e6e4fe8f8e35090ea4ffa60e4fda48202e956a12f84ce50998da5b49a4e108927628189c6383893250652772b380ba3db80fe6a08b668ec8f6249d9a39521cf1a2c2548340c905269c94772c5a4e13edce0e3ed8932466545708c8051404c3524bd90122c2543b3c48b094bcd13e4bc540f2c594553eada7a69f8faa3d953171ee8e6d3eac12e02e956a3ea514324c913705283fd3ead13e46d8e0e0efa55a24ca6013a3d13e46d4c0b052840d23bcfaa3b7488744f87df41c91b51a9d0ea50941433c8a5d504bc12e69e9a763948dc202e86a6050814e04a96d21f788866a088ee0c79a2243d8d4a3e393fa4059a6e3288e6d) (ReplayFast.packedGroup 6 0x95a85557c4d37e4895adb6b6a0aa20da2096b6c80a201a061673c9e6996580336d91b61c691bd4e2d38a71c8c7a728489b0c4889a1fa54e332794e15fbcc7231f9c6d538cc8632a9c654e2cc6e3249c810aacc5231882aa3474adb37c8ad92e2cb8a3c1808e2c2431b135831936ccdb22dd84012aacdc64e2435b3bf8f0e462413337d81320d6840108bc35637d8d624c88f1a994846e99b81d62c1814e08b8401250d0da97947b33fa8f161a8902d0e5c2ba0b58c21087d8022af89ea46f8d9a407821e0e5879f0d58d61087c9ea407839608798022b191be3698e4e2af8ed63b089ea36691c2407a44235887b211090aa2a9902e1e78941087d80246f8ec2470902a0879a4e2aa421f40a980200d8ec2151902a53889ea405980246f804e087914a91097ee5639a4e1fc57ef600957a600901e56191be3668b86473957556acb3a3f055a7881868a7e05597565a2367e986828c155975659f7e19f9f29565c68a1a1a201563d58e565a2a21a29f41565c67219d9f89563e1ca883867a7c4558b562a23219d9fa1562c67a19c9f25503e2ba7d5868a8765393163859687c4ff342886312aacff22aa865d4a9c0428ea4fa73c584b214f4d6f4238f812aac04a8ea4a973709391218c86225989528af48638da895a8b347bb37087b9087c9ea46f8da636691c2407839608798022b18abe3938d621b887b327a84422aa421f27a901e0e588621ec91be3698d9a910899a6008ac62af8e4e35884420d58aa62aa8942087879e55787b655648631989a4e56991be47089ea366901e0e5841e35b940e538958e56592a6874980246f91c227a958e1989a4e366901e0e5841e35b940e53895964a995a667190163e9a442218958a2a587fa39f8a9e8aa48638ac88621bba255569d1c23f8865e0129801565c952256959619f868a7dc86e27d355977c7a1d61a186e287d558f47091be27a9a4e366901e0e5841e50390163e995a6473958e5658e7e56a55af3318e7556ad5d260055a75759801565d1be36984423938ac6600558f46f8d9a3588abe60054e327a901e0e591be3698d9a30793721138d61503cfe2198905640b530f7b886727b752a719889667e6867635ba2293e9d01e9108fa657098013e9da4e4078fa61ed95da600525f025853547dd47e2504fa740795ae6004e2f087894135bcfe23c58bc312c85452aec66619ba20a7a79f852a5d5ba47395bd288c5f614d4a13646a54e64c424b1089dca2808249283d1ce6b849d72758a0e88588328174a0f20b882a82d49d78caa0aa210a2091e9c7a67c486667d947a719d866e87a47a37d0a2821a0a1c912cc0368ea424b4c4932a25b421f087a6622a5947e24a824a6469512473991640389d5092e6622a5892a12c95ae47395a22888249157cc36131ce1a39b44b3288947e46f8d9a4708fe28ea841f4488f122db424b1e984c635b42430928242014441b10c8479087e6622a584b208791ce284947e1e884b29988a9615f8fa6283841a5fba45e56389c5106e6622a58a1239587a20de84b244b8dd6397947e34e88b22f0938e99193f64ffa4827959442157a666944805e985849238b841e10680b248a83422ae92592f0d47e448911243aa6622a58a1234a8c6631b8bc24a3a51298584163938ac63db4bc312c87a244ba6622a58dd622c940645c8f622f04a0f5688a0e6b94fa7395837a44b8dd634e88b24e18a02088928e920944251793f60f2887621b8e6e01780b61ef8ca2324810a49792192f0c7a643290525668ea9284e6622a58e561e884b237589265388a0e605822292093f639b91ce60c87a6984421f12ca6622a589260879822405a601087c4b29988a96473947e0879b2e56889ea46b902240091128ea8ede21cd06a46d421f4058a121e9a6622a5947e12c87a244b8dd622c95962839ada4e18a02088831e4a394060878f623e9917221c90ea929421f087a51e3db8d69284d47e37b930e4059596275c87229e89133db91ad21cd1be470904a8ea47a324484b29988a964739aca28799bd157c4f613f887112ce6622a5892a24998362449ace51f88b212c855e275831e2f089f229e8a8a985a4824fd91f61e88a126d347a32f08a8a12ca6622a5892a249983622c891215789f2985947e6b389d60c78a7a92093f61e891f73768e6e3959b3207c847d2f0e64e12c4a1332a8c9e6c7a63e6cc49d737695ae4e192a66ba89f2470906241a99cd157c4b224a84226ba89d6284a58112ce6622a5892a2499836376891212084b256995aa6b3947e34e88b25c38bc2503855e9168e22107841a39ba6464ff80ee039944247d83c24998341157cdee376928e92094424fd83c24e3831e395855e6cc645b4e9848627c820e99c540f60d8dda120a45a99183ca388926e503a48227c93a52f0cc663288cb632b8c8a6cc9b4e6c79b3a3ee8dee2f06663138a661503d70e64698366c7a45a37883ca49ba482937940e99ce66a6ce4e274a49e8a4a38e663894b673798f6a03e83ca)) (q (ReplayFast.packedGroup 6 0x3698d321fb88a9982cb2a037540f053a60a50365d72e98b9a3c1a5d55e2d05646d549f3828402101815624e4b5b3298c9e31c9789045cd263968e3d044d49e2d64003044800204541331e7a6d604c83a9902c246902412b0e1812a10066d70d593219b4ce7e36691e9632ce4e2b198c9955ceba95566cf416a3f99b2c9ee46b66c7454914a1fa40eb0cc80e99acc23e41c8c5d7a6ce5a7a664a716ba4a508bc4ce08b5f431659f41092c7b609240eb37180e951ccefe51c616f379a6b15fbcfea85b538b53893893c6cc865fb494320089412a5ce522a54db33658db133ecde633e4d5b3c68d593fccf3e3fc4a230228a219b0cdfe956452713c85259afc3323768e5235293be920a6159aecdea358664313599b52cccc5e3168b3299066b710984be11c4c4f31e8b1630b419f393819e3134fd71378fd5518cbb251866b344b88da45c66af34b8ac2383913e36e661327ba61108dc4c210982359aac15234366a33768dce58c669f2af879e3b68ec25f4933e449660b3b38ec23f3958a3f163cb0528fc9830c1ae11f4b6f37c8b6d81dcdea2db60732af8ac23b38ec237e8d022e58b9a0548fc580bccee1f45fcb275a0c21fea071688c5f614f558b34187d1503cabe2b08e0a2e85137562940d397ce0a2af8ac23eea3c929fcd2e2b083d745483d522ecc661e1901622e8c6e32495fd22ed61231e95f91e7cdf61e7489b2b18d2e1098e4d1f4cabe2b0814e3828b991eecac62b093c51e1cabe2b09a211a9c5fa99c450710883d90e5c6a64768ede9a48395122ce0e34b8ac245183d70e28db90e5e68e2af8ac634b8ac257d913e4078ada3a389f257a83963838dba0d9889a0e0980254683d61338e4e52e841632d83db1ee84890f5cd2e44f8ac23838dba0e0951a0e295b2407959200d83d60c7a68657187b61bd872241c95e60f694ba4509542150a3f2007874a141a1e90f6c20e7f243d734b913e2b08e0e36e838254683662af8ada57a8e52370901e27c8ac61e183da0f5a55a39390ea105844e35293be1bd872241ca4820b895e6125820e52e478734b913e2b08e0e36e95921e1803680fa02e24c83e25508542770858a80a478734b913e2b08e0e36e838a56c8abe2b695ea3948dc222c88ba95683fe55090ea44d815635294ba5778f8e4fe94150e5cabe2b695ea40789f25648e5e00d804e53b83620cc83961e195b228ba5ee1fb95c65469342108a03a20087d11e1c33227c88be2b18d2e9a195c6393934210995190e5cabe2b695ea53b8332370901e2b18ac228f95b20dc88be0f094424ff9a3a3198caa32d8c9e57794ba5788e060e58b991a9cede9a48abe5938786567a07657b913e4078ada58c8a7e54088e21a94a7f27c8ac634b8ac23838dba127838a54b95ba22d84ce39394ce10584321d993a6574a48226ba6091a9c9f257b950229fa69e5748a3654b86a63a4669f37383320f094424d5926e92089ae2748a7654b876613094cd29fc36a0dc8a7e54b60773b78786567a6925938036013804213495029a795d21fba44256e87b622fa6a658c83629a8833224a8a9e150954615ea0759a9cabe2b666a3540959e00d804e58c83620cca0a99a7cede9a6cac634b8a1985bc69640b4a1b10c8e4d1e1cede9a4964e1e1913e4078a1a85b62830e88db985bc9f22af8ada58c95ee2b18d2e2b0959e46b8e4e43aa46210c8426574952e26b8e925408e0e36e838a56e87b685b4a1b28689e62af8ada3a3901e44f95ee34b8ac2574959e9a68e0e36e838a56e87b61bd870e00d8ac634b89ee393854655d84561d487a68a0669b56789f258c80362b18d2e01395020d8833227b8e4e151842654b8e922a1e03a205a02929fca4256e4a1b407804e245c97a1fb47873b7959e2458ede9a4964e2278786276ca7e407478701387ee9a4964e4078a861e18a1a56e478757487b61e1957626da31e22e878e55149173b7a692593803601380429a5892a245892e1fa8542551857a56e95025678abe00d804e2b696320d8833281d87b627695d181de096817858281d669727a8aad9a4d1d247395ee9a3ca1e0874f975788ace57a4bcb0898bca3154d5b3568b0938eca3246f4973446942525bc97238e896d23bcf9623b56e332396e19a2c02a00e81fd4fbc09a3c493ed9a0cc12947540b13d940999ec0c605666774769c1199ccf0a025853d264c9924ac666f46e854d999c4229856663022853d996d3ea50a66534ab9222041664f3b1902d991d0be1eb4b930318f5215e41632e4816198fc0c6030872d987d9562b39949984c1ee11d41c309681c1980c25a02c8105979d1ba91665833bd90da43f656b02da369953c0b615665133f78649929ceee41f8f2a9878521917d07e3ca8f81916c0be8dacf3a15562cf06182518a8c0be3cd8555682cc8a32d9a09880d3f668ecdc268e61f74fc92c982dc0c20945e0b78287697e0c06e147486b3839199219c86a36288657dccf2a3bba61e7d9c06e7c85e0b78286497d0c0be3cd8772) (ReplayFast.packedGroup 6 0x1f7d1ce47593fa9a395f21f7a7975098f0e235ca3254e47df4fe91d6473a68e23597563759bbe10887de70e8e563288fb639b9c4a4fda482559a8351f7d3fa23591ce475a68e5d587de7128c8a9e547df57c9022400a3aa1f76797375820ea159152a0f672f393a5b334a8d3244944c74a4a4827a293f61318c314fee542475a5b29a393fa571a72e6ec53fb9a3a5b29e591d637593fa3958ca239b93f692082225e2915256c89c54fed0164fea59670b65b39e58dd6322820ea158da696c821e40589f2a138416a17684f3698d9a0838c8a3ed848e92093f668e89c62b18abe5858e4e1108d6196cd1d696ca84da15d1b646f903227c855e1238e2238d8e6e3e88c35a13d5c69df65b39e5820e3228dd61088fb696c915246d91be40c89f2157848d3edcc8a3958e6e4fda4829378fb59e5e5429a388d647597265bd9e429de97112eacbaa3b753c73888e6d3edcbb2359c20e3ed4baf2eba221157d2929209e8a4fd855d2efcce24f148d797d84da13391d64738d669e5988257c9c3a6dd81f22359c5234a9b027909bbe10c8e4e4088bbe9eae3aa38e48d747391d66dd88da0da8e529ea94269ec90ea0c788d59ead1d64739b769e6dbbe7909b019e5e8623db84da97d8d6696cd1d6a1590166d99e426eb53fb40595e22714d6797d84da47591ce2f5a5b234a8d6657c9b766c09e426ef8432279942686c8e4e444912207b90069eca3aa8e991b6269905e9e64d6796c8f6e97d84da13391d63759a1e4fea7aa37591d6136a5f696c9a1e5e2914e4528d9a403a79635953fb3959af66b49ac231b9315359ce563fea84e2ec8c6e39b93fa4ff939a5108be6359a54596ce5f613684ce47591cea189c526209b760da88da96c6863456978a369914aa16844aa17ce4e2b189c5a16d1ae40391259e1e78630868574059af1a14c3322d165b396c9b01a13d5e63b7684b707a8470daa84323ca5b1a0bccaaa0b683f6dd9b029439bbda0ecc86706672b327a7293aacf723aa68376dd82226ef5b6397d9b61a0cd01657c682f31e9c49a0ad03255868271f2a4454e8c8ce23e984123ac9e610c88ea4e84d5b0288d59a08d0f63a4681f07c82e1a06d34a4b268170278535a04c37a27f8491a03c67e929680b164a569a01c75e1d09a0da00cb229ac67ff2c58c6a2d767fb0f193ce969529b4ed929a12167f79fd8caa31e9bf59fddbca3219bd59fccfea26267ef0daa3ee12167eb03080519f9c06214a67e350e8c21523cc165234cdb336848d9bfd41e9bf875e5af67df3be852d9dcc18a2f454772b3a7722bacc6a51d412f2ba879d046c22e37d83561e7842e10a8afa014811a04b67db23e8d4d9f5c1fa11d4fab3ea934d9f4c8ce23988fa60467cf27f9b599f2c79e9b8835602383fd9dce7729ef67c72b3a7bd9f0db762309b019efcdca3968d419eed05641c9cc599fd15699f67a30838bb29e867b71989e499ebc9de11e412b38284ce0d5864604a879e2afa7ad9ecc43227984799ebe41208b5ce337a9ce24c84f6f9a68f6d9ead84e79098399e6c1a62f453a3357a79a9bd4bf332981be4e88bf19e8c49205ba7a19e9c9a23fdcff62f451df08291dd9e8cc7630c4ccb3268bb2332679f36991b59e6c4de9c2652b2b0a5290a3cc9a0a353a30a192564e8679723c88da6b067934918289921d2460a143ab37aa62a0ea521b48c92192fccca606f8bf1336e4860a147974148cda9228e751cdc5621e5873535fce662ec820e31da6fa1218d7e9e3ce3e4a2451350280b6144678b48881099e1ce4a11e4f6f3db94259e0d1fa4b1677f27197898feccd68fe677b28f99bd9ddd1ae444a3dd9dcde8a4f25adb6b6a21a8c7881282e676f10485799dacec23b38fc1077c1de2c3676728792059d8d7de03f9671050c0a6050675f2c08afe947808e3c1862d9d6d0a646d67573c48afd9a5c4e29a54fc71f286313b1ceba3b18fc59d4c09e150674f3c397ed9d2c30e1fb43ab37a93220eaa6b99d1c44e3934bf792d8e4d2fbcbee3868bf59c7e71e39f51ef2df91ed9d0cf228eb673f10c89a19cecc46393673703081599ccc36a52854573c38f1235a422708994559c4e3ea999641f907a7119b3c23e316424f09380512e3c33243d8b8d334ccd29b3672f4148f659cacc6e71243cf2e883ce2e7672708390119c8cc42345671f36691bd9c6cf122d04bcb2c88bc99c5cc5a3188b2234767139478d695dbcc925db66d737da6d59c3c4226d665d72caa5d5512cdee51264173afa4159c2c43207b89de11d670723988fa60749e337e8cce27867038ffa6f59bfd41e1d38a059becbb2083848605b8c311d7c75e1d48a059bdca3286ca6f336991bd96cce5a96c434f0d3835e014451727e836a999a3ea14547374158a3e1cd5e3f11c9e3e11d63ff28c84328ff41df10b81de11d66ef2b08d2e36e629b0118d368a641eb34a8189076c1da07a80519bac6323bfa64d9b9c6ee1b991c99b8c79e37d83aa9b54e173668db64548e159b7c38603766db))) (q (q (ReplayFast.packedGroup 6 0x3e8a5c150dd4363e8a4425d3543759c8fa25d394ca50d9795532d69a5e794ca473a77e5e6569b3e88aa65d356735cca5965a69716280842259c97063e8974e53297665e5a616376a48279093f65e796de5f4977a2968e565e68c9e39b576759c97165c18fa25d38e8a1388e7e3a0979e47d81463669dca5d99e5627a91b646ba69651e90b643a979a3daa16d965cfa24d1974d5e1c9c642a91b5515d45e8f54fa3a4694565e594ca47591da5e7979a44f91b69658a5a40590325e1a53e5de8c6e5d98dd22ba8fa239b691b515979639596de5de5457515979e5b794ca66fce8e15b99be44f8dfe0ef906246b89ee0d6902d515d1d25159799a45ca3240769135fc91ada43d9be15b68e739f8d923668d9ea39a4250f4ca420f4676337fa75b1328e7d66fd13e9d643d30e699bd0c2c3d20c28361092c9b609256df5b7a5c39a3974d5b7e5c2415979a532a7625e783be44f901e40a942646b91ea27c8a3e5b7973226a97065a697161d484224e96763970905647497999b4c4ca9b465c35329002408a8e9515d4ca9df527f37f927d4e9c8b63a693a54f8cab64f853235158d6a4c88c1e37b9465623cef297056b762396b604080f65d9588f9d8988da42cf062c26907198902d970cd3e1cca5c2442489336788920036903204881a84440d71ac8539003c00e15e80d636e65e79798529991c6be99163372108836204a335a3fe8fe01d807e83168ff819807a88b68fb3bd884201d8529a3dceee14a43032158301a3cc58614a4013155801219268ef414a8eb8ea91b513ac4ea66d59b337899b1921c20e4a6a485837e0de7a6413337d812a133811a04c68e706791b50cec3060ce68e3a3583ce34743871348385a37cb262e868db012803607f68d73818dfe3474bc72f18c61857e5761508f0a2e847cf6d1a50e70245c385785c10c0e5a20c0a54e3a887cd7c4df122b768d343787e5125c4220de8a0212568cf1378239046c4ce04668cb02c805a0968109a31ceea502a86f2b7936e4ae635318283f6056632b83e866684c59cb06799c9885e352885a336207a3298d4e86e88f87fa8d4686f1fd880688945070de85050e1c3fe103835236a8386a1b4aa727a84d224b8a1e2a968c331983d9a2fce0e46468af022a6773c28541984c0be15545c383ba0f6170a109818e062206a225857e15e16b85a6862615f85785b68525a0b844a02a34fa101104c412506525b292a7d28ed44c310984c2984433f496833d359e4de9208d6538bce2e24f455f322a89e157933f4fd933d66fc4ca8ee53fb2d48add4f1c6a293d51c7095a8627088cb2716510340c9475123c42227e848d04be7aa04b91c64408c8a32d93c64fe842227e901e4059b3626b8a3e32d8c8a6cd962a3a38e0e0959b8e4a188b60efa48295691ae4d3893227b8a765079a09500c8b629d53fb405a8ad4f1c4d24059c49440d1c604b91024f193fa68e91daa28901672f53fb4fe93c6440812e4718e0e4fd9402920945208889d20d9a6ae407901628f8e8e40c913e6e383be1d9a6194f1d3fa44091c6134812e66f93f668e93c566fe4820889b6a5e4ca3e40753fb9ea910247184d26ec91da4059bf5440c20e04b913e440a5624fd933e157903246d5103440812d4f1e8a2710533f124848e35e93c54a6e4de92093f9471c12e39a8482095933e13b455f4a4855e7a28d7230e4903083a482937a56227c91c640c890104bc2561f7812e32290165e4412fa2f84d21f7812e405a8a504bd9be108a8be13487de083a676958848e4fd84c668e929a476a8c204b901673468c34059c9599dc4d21f789f228089fa0bf9b7966fe8be134a7aa1f79bc26fe8c8a08399be95893f668e9c0604b9bda50584c6388848d66fc9f266fa675a2fc25639a8482a2ee68e13b51f747d893d51cce0651c5e9b3719e9969ae46269a4b3f3788b3d2d9ccb22d9443731f8435389cc82389636308aa361260cc6a26068b744fa5959d9d13e9d968b33048ba1131cdd232b820e13168af32d8c8a6fd51df08191dda2ad75a47697a9a29dc4e4769cc9880cc8aa27a201a28c35695c529b715812e70a4c37083929a30d685746f89f20838c8aa158d7a35ca22238d9a71131cb16131689f322a5619eac4329599022400a7a9a14c8bea14506f41b8c61472ca32472689b4158e8da25e5da1b456b75ad80fa681689325e88ad5e4dcca32d9791a23deb609ca001a22cd3634c87e9a0eca2e6b2682fa0ea82e709683b32aa839234c0f623483c9958e4de920820e124848e361a561a21e55293667af0c7a7ada20c8e623e9821a00ccd6a00687f3828a7d2f2ccd62f2687b08895b19ebc1ee9eb656734ba565a1dc74e0a168730f98629a1be4123936863a18974232d9c25a1add8219c9d61a19cec23b69125a18ccae32a97559ebc4329eb53774999375a17c7661d39a45a13ccb63229b8d9b7c5669b7683f3ee8b95093cc1a3038c51091c24609368374db942d4fec20e240c9023618c39330cbba3308d45) (ReplayFast.packedGroup 6 0x48893f27c0a13e7f08b3a2d4a75684d5fc3906a8ca3cd9fc21baa1157c0dd2242f8efe905902e95ea58284a89869d25ef77bda0ea1a2a1317bdc67a19da0f9009c66293ea0c2009806a1988f1603591aa5cc869975fcf86935810d71de75211f4027198806a75f802671d81ae7afe4fa11f5c77050a1367bda13e3c580e28eb80d646aa0320ffa12e8508d3e0ec916a62f4027198806a7bd8f1675f8142038867a7af8026864a1ae86aa3ae035a0460ffa1820ec916a6c94027198806a75fa4fa19e86627bd8f1605080e2009a05281080d60ffa03e459a04e2d49f024308b9e8128bde71d5f0340b89ea3f89efb558a3b57bdd0be17ea6e96c9d8aa06f9679009c67a3c5805a198802686880d686383b25cca4c686e857e1728b5284880b60439216039e5a250240272ad817a13e805a03881ae34f94ca06f926a11f937e03583fe62780e600983226c95d7f75f9ebf198a57e06b91aa11f5d7f9079b9b198a4f94c8e13e19ea19901ac6624c8806a6e69ba63c5946a8eb80a60229d7e19ba03284d9dd209c91aa8508d3e90794c975fd32201a9b9a75f91aa7c15d7f4c8806a6e9946a0229d8e0299ef61988f168eb9ebe34fa4c615f9d7e532874e1d5827e7be9f027149b3e51f88327bb5f0342990ba7c09efe3ca9fbf45883f975fd0ea3c5a3ae9075ba76e99ee21999edd6e9c68219ba0e96e6d8ca1a19a0b19ba131632def219a9ee151ac66293d406b4c8a1267b9867683b867a85386623c5a3ae11b842a10ca03601aa4c646a854615fa41e859802a029808a8559dd634f8ef2532946a06fa7e609da14649a9fc685687e24daa6963128562968a16295aa1194c8c6627a79b9a913a32a11984568cf9ba695e902e279818a46a81fe6328e4e4c88032020809a75f9a0a859a0ee3bd9b8e851a77a1f85a0b1999a0a77394ca099827e7ef8c46841632ba47866a8ca633f8cfa44f7498666747633f19884666e98f1275f8f0e3b88ebe279818a07f80321fba33e199a1666e3a1458cfe1126e3a0f175fe102199a1556e9e036199a0294ddd3760d15b9f2ce815d6e6de9e849a0ea198867e84c846680c9d2227a818a46a81fe8509322026884284d8d3e532874e6be5b8f34f807a51ac306436881a51a59db6768a756dfc9fa69fc422a4b55533819146247955103bc0ee69f5b7775f815e020846d0d3c34e95c571f5c79e996d6d13e9568e8e443919a3f888ed0d5c35637d84096b4c9fa2338e9a0885acb2c58c8230e59f327a9ad164bd13e913413b11fa3f207ca415048c12204ea885611cd2a95c8ada0289106526571f4efa4de2ba47471d1a5a938ec3be3a3441f38e913e6e9a68e6dd841e9909b8d107ce3a366841e64ba75a38ea68e6dd913e6e39ba5107e68e6dd8e3a44f9ba61079b8d56fca761c09281107ce3a44fa68e56f9aca24f841e5c789e6a44571f9a39b766119b9e5c78e3a44f9ba623e9b5a9f3928226ba4828cf934e27ba85e29d441f9a38e3a44f893e6b28d9a39d9b766119b9e5c79ba623e8de636995be27ca70e6e6841e8eaa8a26d684224a0851626ba7da92080e203e80f60c7934e6df99f29ae8a762df873ea17826618a89ee1c5a009a28c43295e5b9f38e8d9aa2892d26e768a338e913ea495b8f4759b9d5e6c0fa66c8a720a24e3b38e91ea64b4e3b5e69b9e9a39b7638e9b9a6e3984646f89f26b288e2a49897295c9b5a0c793416e3e8a2a494e3b38e979a6e79acaa489ba6370a68e6dd95be6d6a7ce10891be46d90320ef87221bd9072418906a46b9b8e27ba8565c7a822611a92f238a92b0cc8d4da08ce0ea2f918a0d6893240b8fca0539dbd9c3e68e6dda64261188e29c3579b9a39b766b2a642611a6d264b88e246f89f25e69b9a9c3ce920cc8dce43a8d4e509a70d5e6daca9b4992e46f89f25e691b656f8dea738841e444917d5e6e642611a68e6dda43208e9ba6a089b993fbcfee2f448f70da88f65e644e31388239a49e9226e966e3046812a9b869239a391d66dd64032eea4022c88c220a48b993c7cf1e9d453fb3ba93f9004cf3a3f780113a7c6c21ae9f25355e5a2940a48e3a78d558b4c60e3f261f712fa4253dfc55687d8f7d78be2d22d49e2d891cb528915da70199da5a47e126853867283b4a3728d901d068e4b63fa81a2197691b27f89fa6d768e76408ace6434407100860a101683764599421ed992d9bfc74e534474b9bf801e1d299fe1d596ad1d2c7461d297559f9dee60969dd59f3c9fa9f3673b109951a9046697065842609465c383ba12619d9ee5965cef69f9620b129a73969cd0ea3a4579f03e85155e6c0f6373a3ee999571745b97155e5cf3e3f883955dec83a8825767203a2155d3d74e200882e883574f88688168c7573317ea5055c5d1668e257072c58c820839a715b7d0ae3a343fb0178ee62d48d3e2b8a8363e143df0fe83de36e53db0fb93d9035c5f203553db021860a0a9a735363cb163798d8e4f6916e48499b15a6c426132a8e559cc4de3a154cb)) (q (ReplayFast.packedGroup 6 0x5b8d9da66c541f4a082225fa4fab34d8d2a3919e3d138cfaa68ca89a9908e0e2488e8e407913e3a9907228c906a1bd87224189aae462a8223bf8182697917e34c8f721f892be10a937211b84e26ad98ee04b96e5138cfaa40789f268c892e00784e2281a89a3a386f6418a6421c8906a6ab913ea08941e46b89aa22c8e0e29d935a514907240c91da98696e26a75a5f3b69a5d6abd116443879a697c39655e5a5b1088d4d691da2a69798ea6df9aa968cc4e23ea901e9a39a31690c0860d85a3328f8935557c3328374df337c8ada446a5724628f0694f835e992529b44691ad3eae68e97d84e224e4a8b2a2821d3e8cfaa29d48a3083929a9e443c722883c51ddc0f6108a7ed138c4e21dd82fd138cfa2990877640784e1556cdce6df547f1eda40d138cfa224f84e247d4fa31dd8fa2007901e51f9aba47491be6ad9576271547f1dd91be4078fa200791da4759abe515d5862714fa31dd821d24ac0fa837491f0cc971d23bce5639b477722c947e24a891e24c945637f856e90c8fa2556877653788ed556cdfe15ba43255588ed3e8cdfe15ba43255688ef3a3913e38e906223b477737f856e90c801e27c87762918e8e28c913e415906268c8fa255783be23b4fa326b84226df93a6353831e95c9aae03c87663e85a333a3906244f8dfe15ba4325438e3a23bd1ae462844a23b99be639cd323ac47770dc8d763788dce2918e8e28c90564189a328f5931a1dd822254398de6398e3a5125a333a39062415955e6969a520ef9449515d47e24a801e24c891e27c88b268c9a2a69098060dc9a462918a3263a9a5e108a666353928e35d9455691c31e0cca5726aa5a3300791da4bece8e28c90566029a626919a2e4be8dda4e19b7e0c7a5726ab547f51f9a32287801e47491d66ad95769df5acf69098ea7909a5d68cda326b38a1e0075acf6ae91da28f8a4628c9abe69298f2699978a0de9a2344a99b72749f628f5547f51f99b6007547f51f8a8a08e59b7292a64291c52fb29198ed4b5c0b22d4810a9358f891f5c97a1f9402313e86524b592fa92780221f5588f3f890aa40b542f2dfa2d147bcc1647b53eb3c194654ddc3b2017810d039cf2a3e080e650a510b21387e93dfc07a623473301e87313a8c66294243030c18301354d26a01e8d3e4dd4a931789ce9252c60e4608949276c6f646d453b3bd8b5216ea5964aa92b296f93f243f8ea23e1450b42f85090ffcf363df402701a802614e9ef60ff867677491aa85089da1828a92811a13e458910a354894a21083ee80c510b14e83fe19d806a198802677489da1829ef62a487ae42a8e8d276c53a0ff867601a9ef60099dd246aa14284b916620b8d521a68612276a64514ec02601a86623c58f7a774867a778a3ae0359dc2777853a17ea4f60299de64fa9df220c91094fac66201a8f163de8026774867a46a9de1442ddde77b916e7709df21a68d3e9079b4114ec66214e4f7b0229a210ffc02601a9ef6773a0ea0ffa10a18489ea99143ff3d883fe84190c246aa1124588f7a0518d1627a86621eb860a055a0f61a690727be4f7b19890c29059d1e06b8d1e90c8e7e66d8d9a367816a27aa1b218285de83da3b622aa74a918846d0ffc3fe2ce8b4a840899302394990ffd1aa27aa112458908e3d886620ff87ae182869a5ea81be72e43ff844908e42aa10e3f78f2a3de942a4fa8691009c06a0099ef626486760ff4f7b3b991623de4b6f36b91890ffcb6e84291aa84491620ff90c2841827642a8e8e53597850ffc6622dba10a46aa11245880e250ba0f61a6910a80a83fe0ec9b2550bd1623b98a921eb857e176a0e63cd80b61558f7e4b2907a4fca10e3e18fe22d4902e3c4a101442c662905a10a46aa1124589d1e83d869a27aa1b21eba74a189a0f21b98562200a0fe6b39b0627d9ae92dbc66274790be3bfa04640b8fe295e845283d91aa8449166038a02a0ff83b244249930099ef601680e201a866283a899280c91aa8508b6e84f90be3bfa04640ba12e0ff8fe20ec9166442ce8e6c94b6f3bd884216e9162a3d92aa4aca5be4fc910a43f8d3a34f8ea284da41a2cea755264c0267bd91aa01a80267bda0ea8508ef67c08d3a2dba04684b882e16c916644289929654b6f850802683aa13e4588b6e84b869a20b8d535c381be6cc4b6f198806a0099ef683aa14284f916216e9f023bd8a922dba1363c48d520288b062ce9fc250a942e96892a2965881684a830e80da6d6252893e176884e8458f369536037462914644e87e92dbdf028508aca2dba0357c0c02683aa1423bd866201a9ef601680e27c08a929c6a13680d915a811a13e16e8b527f0942e4db93fa2f7a13a430a8d639fa8e1811ca92183a64580dc06a198a03684f90be183a6e980dc0267bd806a2a4a0ea3bd866201685ba4588b527f0942e4a8936e96593fa2058bde84aa13a279a74a430a4157f0cf863e28f3641da11617687ad7c0e142198806a0099ef683aa12e20b85b2459a5964aa92ae4aca5be) (ReplayFast.packedGroup 6 0x3e8c3a421828904bc89e04b83822a289fa108849e37f933e22e94e615b914651b8c660d992d252a820e53f94f253d54ff2eca22153cc76253c9706531d0323a3533f0e0849e990884e37f913e6764ceb33d8e7522ee642127c8ba3b68ed63b38ec2a268396592438322e812e0e0849e5404a8b22e952e04ba64253648bb22688ba476a89a54c48bb33a89fa10891da22e8a8a0f683669ab48bb2278c6631e8c8a22e960a1f494d12a2d13e5e28a8933ac12e22694da10889fa2af8cea2b694fe0f6901e0de8a3e5394ceb2278c8622e95050e0c3829ab412f226812d2a2cabe2b69639127d13e1278a8904bd5124a0a4824fd842227e836a2278abe3b58eda3b38ec254a83962b6a6a253188ee2af8ada04b961a33a961504bcabe2b68ac604b933e40581f258ea8c2308533f2af8ada53494ca33ac8ba0f6412f227804a0108256322820e4cf812e0949a3a7f6960233a963923bcc6e23b552b37f83a644f901e28f99d9544c3a62af80362b18d2e013901e2b6913e54a8e4e544836223889ae0cc955637fa4322a299da112888e82e555744f8ed63b68ece3b083965e29531531d4c637395276df959d543c36a083979953ecdfe67847873418785531cabe2b69631127d01e127a43151bd1462a2489f51b94fa22795e62af94c65898dda475962e9a6889a4078ada573952656689f269f9621531d46e53e889e579950e58b91d258aa69a2268d5e7a595ce54994c65e795fd543d46e013804237f913e9bb950e9d695ce0e8913e37fa6ee90c946e53e889e5798abe00d8ac634b901e2b68e4e566830a223962211288e226b833282e550f28ba3c6676546f543889e57991d6476962ea269629227da4e56695ce51b889e58b9e424d19525543e64258954df2759fca1ff8812889489f227946f91095b52a2cdfe9bb4607181a8ad227c89e3a29625227c04e3b6884e1fa959a9a9962200d889e57387b651b94fa0d8833222fa03a2a2a0a951bc89e573a6a65888ffe9ab95260d9842228083da22e962a3278caa32d961257fa02e531439b0e6a6ed507ceda3b08ed63b38395158c5621eb532323c9e35138c36a138519b369844a95e517720ba5953d6cee62d48731389d3227bf43c737183c67a64ddf0979d8d363df6a7c586667d14c332c58ace2eca7fe9788c31234c0fa2344237291823535ccace45d4b1f0e0a1f50bcc0fa377836a0bc916e12d48d3238955d21dc8e20cca54521bc202336486b378946d1a7d3d64efa7c512dc20e3208b160da84b666c45c337e8b85138cde203e82f10efc86a1a783be138886e4b48fd635784de366a71e91491b61bd906a1c6a44606085c23c5861d170c4e2281a4c6170486f1a7a6d20ef8d8e5ba98f221b8e266a4486f0ef8f5a6a9820e1a7a642603836a55f95821d89e966a69abe2ec8c761d9a222369912a454a1b2692a91a69988caa04a5629e884224a3926e35c8b1e3368c3651788d206e81b621d886e8da87be9e04f5b1a783be389a4066a44e270ef869e990980e0da8e2669992824a3944266c88ca97d9a49389c3be561a795363c69e99091d23638e263d6957a60296e663b80fa145a7966984f5b4748d8e389869e99087965b697fe638a54203e85166954e271a78e267a587966a14e271a79a8e9019aa1363d1d21a78d8e3d68e264669a8e1d896e64749a962ec869e990980a0da8c768888da6454a1b21079a629439a2d466c69e9909e9655b97f69508de66899a526dfa50e6a29a3e08e9ce298c9561389c20e3894f5b63b9e966374d8f474869e9908d8e389820e63b97ae97d978a95080fa634912a63598ce33e837269ba3d5389d6e659fa5425b196ce97d9e425b24d8f2c58dde474869e9908d8e5b9965a59fa5425b196ce6df928250d929237a9e8a4664d8f37791d297d8d8e10798ee44b8f5aa044d8f97d8c823778e621a7a6421388e265eb98d295088fa03e912e0dc978a63598ce363914a1ed87e675e4e273208b161a7a64250792927a28cca30c8e364048d9a44a99e2389836a5fe541fa04941e9509a35466c69e39d99e2319a5fe5b54f5b0de8e250efd7d21a7a64240789f2138a6c244690ea00783be3d695725558e925374f5b1a78dfe138913e4668e8e1f28f5a9b043bf1a78dfe9d684e23a3a6c254383bd104e5ce10441133718ace31a8b1604457d33a2869d5e5d42626990dea16533f08384c6a27933d515c4da2ab53fb795a3d54bec7ee229469f1a7886b9a3801d1a7c86a1a791d64769abe407913e55e84e238e8a3e107a8be60288ca4be486b415869e4758e8e51591b51a7c69e21a91f26ae4e0391993ad21ac69e4d1801e474a6066ad469f1a79aba68a886a97d9acd1a7d5763a383be1a74c0b01993f91a7d13e21a84e21a7a8be380980669197d200744e71398c0921ad8ea6019a4e00784e2509a5423c39ab64749aba44f8e8e443979621a58eb693801e9509ab64749aba4078a3627c98ea25c94266aa9a7268a59db010804e0e8a6ed5fac8ca)))) (q (q (ReplayFast.packedGroup 6 0xe083660c6a5ee0e6c43a0e68dee58c8102540804e379952654b439b0409502533804e23e889e0128042454839a9bb952e13b825227e820e7f3888e7f543830c6a87e10e431b013843a040889e03b83820c68e5e56295ba55194ce1d68ea654b9ad226c901a55d43830d995ba54093a20e094ce3418abe2b0889a54b978a1458d9a90e438327d889a406952e55d842208389b21d38fa10d9cfd62af80362b0804237e849e33f836503bc04e4758101013c12e040804e227843a59384ea275963e5938e523708e0a507965256294d63228e6e4fda48229f889a570822254d404f04b804e9909509013c10204b843a7a5a072535889e5948c8e1d98dfa275963e529894e2ac8ed63b6804e0128ec201087629d6961e54d82522ec8e5a12589fa108820e0da838223d8d662c68cda88891a2469954e40b92464e581b64548be60a287821fc95c22b580ee1ef9ff9275c9d65938a165428dee3b58eda3b38ec27a5a072594a3c253589ae23887669d6953630ec9fa2a9c4222a2c20e3e849d72758a172af879d275ce6a13ad50a3768946405961e23b889a4fd9536920928110ec4ea04b843a04089475079652475964923fc8ca66c44eb10e810204b84ea58391d258244eb040843a13a84de04b8ec239fa8ce9148d9a46d8182a19a6c913ae6d2990812e22784ea54291d254144eb13a92824a39292510925223f94d647494d123fcc8254344eb54d91d254c443b040812e22780362b18d2e012804210e84ea357a64205789d6405901a07f83be393841628588fe23e894631a8a8a52b80fa1d381be76590c276a4a8b31a88fa3788ac634b8e4e1058b162538abe27e84969f6831e9ae9436a4a94b1285d4aa53694f6320874e27e820e06f8cd9275e75a366922d251d4c212d952123fcb1658794d654d8c6a125477740683bd13ac43a13a8d5e52f44eb10e810222790165a6901a57e951e0ef84c731d848727e842208381be1d38cd910ec89a040812e227843a04091d654ba77a56e9e42567443b59395365838dd2108901658788ee4fda4829de9286570410322681010e2cdfa9d643670568b99040d51a108810252e812e57d889e3b58eda3b38ec20d995ee0e58dd657c8fb60e2436704b95f60d9954204094ba227820e1318de623f8775040c366550812e57d80363b38ec2010843a57b84ea53b88fe3f595de3f381663dd8102798a5f6251443b04b95f639a836622789d657da606546843a5778b16375901657888ee4fda4829378222516a82a56c443b981951a55095f65038d0653b87de23f90165788c6e861a77a251436704b95f62278abe0d994ba12194ee13a95ee3758a167c395de31e90165788e5610e90165788abe7c395de2c5a482937945a40c956256ca6060889519285c12e57d836652e848653b84ea275e69257c44870d994ba04b889e12195f22758d5e57b49d72af95f27c395de57d8de631ea8325788e56226951a39b93f6920a77aa1e44870d994ba04b8abe3b58eda3b38ec241d84860e5a0729da95de137a8ce9148f9686a492f9aea57e81d448741d836652e812e57d8f6a577a0729a4436704b95f6227836657c892e99094ee2b18d2e39384163238036010a73a083836a0bc8486577928e4a4876205194067a295e21128bb292c91ae888907a43a915285b95b124bc36657c812e9a495f5131e64253b449f2af8ac213143670d9849e57b44c737e8cfea0f44971088495127c89e00d8ac634b80427a5901639395de57884162c58c82990a73a53b84970daa6f90d9c89e0d98e5e5778b163228ac634b889a393951a105820e1319012125915256c43671278abe2b094ee0d980e203e95de3ee8ba23669789127ce560e2d016578436753b889e322812e57d938e4fd93fe5108cfa56c9152227890297b951904bd13e127838a0d9812e227901e3a389f240c892e57b95029108ffe56e952e67683721088e065c1960524bc49e04b889e3a3903244fa68ea15892d247c4229cc449f9a3849d1e1d4de2758802205a061127c36604b8ed63b68ece3b094ba2a2812e12795de0e294ee2278abe5788ada3a395ea5649032247449f04b83663b58eda3b38ec21e1849d22ed3f623b43d788583d65de974d0f5e216209974d0e2caa60e288ba0d9812e22794ba0f5892f22695190f5d5ee3228abe108837a28083da1e795e90e2ce0e04b8d2e2b0838a0f595b10e2e7660d9894e3b58eda3b38ec22858c3a24b8eda013838a45192f9285ced63b68ece3b08a1630ec39610748bb0d9812e227a69e3b58eda3b38ec222e95ee31e8abe2b695ea3948ed63b68ece3b08396a0c95e23e58bb230e93962f94c3b93794c62ba4a8b0e5a83122ed5de562849f0e595f10d9e64204b83663a2a762546436704b889e0d9856e3198e8a53b849e03c94b9127c36a2ec84225318c350e0c36a35f4367108812e227849e083838253e8e8a53b95f20da8c8e52892927a292521d88365127c38237f8e8a33a94b90e0ce8a57843675778b16) (ReplayFast.packedGroup 6 0x739d5619f9d663bb85224ab923a34b8d2a34d890e02385de2e08ad24fb80527588bd673e817209e81c9243ca9a737895275281ce755867e7598502757890e1b483bd243c1d275180c62549d4a16981de0739d5619f8eee14892aa4c980820ae845a7468d062ce815e0e9890d341c95275285a607781ce755867e3bb85224ab937a0749d4634c8d2ea0386b675a9d6e3d496a92a6dd662549d4a16981ce755867e22c850234a80e218b8a062a68b021b449530749d4625486ee75a453b45a8539293c2de748495340ca79d229dd5a29388b23698daa75388a625488526d441670208da2364816605682c22e54b032ce8b522d59d5e5239d612a6c06207785a614792ae48881d2751a4a62459d6a1c79d0d245c0b20998109177c08e34a9439073c1de0749d4622c8d2e34a8d363698d924cf9d1a01d891673780c674885de75285a62a69d66a3d92ae48e91aa75b919645a9b4234f9d5e118808e73e80521a081720738bd62b44a9b34a85ee2e299e67578d3e28ad1aa75b490f45b8a7224345df2459cde07781d275185de0b48a9a28a9d6616d91aa75988b23698d9275b919645a99ed28ac5de99149174cf9d1a07781d275188b234c8d2e34a8daa36480e216c83b210297d660a91aa75ba8fa34f92ae75792222458f4a1788f067528a2a3b79cfa09c868200097e62ce900a9d74a2b34a809aa4291ee2ce9d6209f8001245dd6e22c8da63649d66465916a60d47bf1189d21077c81e20a93a275541d322c854a9bc81d220787fa45d87be755897a75341d39bc858634a92424ab92220748efa3bd8eee7579d6e75993ee2e29cfa737806e02d92fa04281062ce83b23569d19074e6f207486f249081de2159d4e9bc8d322138d361fc897a755894e4aa933624549bf0ae9d21074d2429bc81de2159d4e34c884e34d87f225e9d5625392aa4cd81d2245dd4a299867e26f41d316192420749d5e01f9d0e9799d6a1bda6f1077d2424a7a5a29bc8586154854e3ce80be75a872274341270218d2e34a8d360d899de68683e604981dd1eacd3234d8915074d2b24fc92ae488923a9bc858634a926273e806e28a87aa755868a3419cde02d92fa0428b3a2c08bd60744d0734a8b8a7598f363419d623fd8b3a35b4ff73908d2a4b64d0734a8b823048b011ead26273e8d2a3418ff67378b8230487a93fde6f202d92fa3fd93a3746933f1179d214bec25a4be4a2b9bc858602380a27379d1a02d83b23fd8a2a4bec27274386f27524d074989cfa01b85867588d0602380a27379d1a02d82763fd4d077589cfa4ac93f24ab92223908d2a3419d663cd8d6e2ce92db9f88b01341cd2a2e2a90a7378b3a02d8d05498cd2a4fb5243490858634a8efa3bd9d5e75b93ee73e9f821a291aa7555243a3c922f01d806e7469cfa1169d2145dc7faa229d4d410c08234b8d36061a7e93ffcd125d89d613fdc58a018882a0eca652a3c4fcfa0690413eecc2a91692c649082193edccae32d9c713e5cd2a3934f77371a3d939bdc1ea109aed397ce5e3298c9e5da4e5f5d78cb671b4e5723888e66314dd723499a1363d1d265e43d70f5974e88543d75d983d535fcfde95aa53a1924d0709d810933acd8e33aa1ee19ba1cd33ac68219da28531bdba69704bf34178e8d2f9e5662af84429ae4ab303e9e8d29fcb522b8489336d8891298c066a31443b01f843928ac05a9804a173bc9b8d044ce5a04440ef37880ed275c1269b749270b4a351157c20e15747bf34d87bd23dc5b245d47d721e87d51ccc0e276946b73bc87311a9c6b61a946ab1aaa7f1069c1a63fd47bb1ee804d22ecde29fe48af1d58bf110dcdc610d489f73882391efcdaa9b6475b950a7011a7cdda951457718783f618844eb15d88ad139e07e19d9ec9127ca621db448b0ec810d10ecefa94985250e6c09a4fb8c1e98d94990e2cc6e5e343837b49eda2009ecd03dcdca3498e622c5869d03bcc824ec404f9a680f603b804e227a68e571838a57491d25759e9635783810e2c04e9a395c647580ed0e0e64257294b632082f253a40f722680f50d9c4ca28a431b44b83724f5410324984e503dc04e04040ef0d9804e040a69a03d80ee0c6804e3a295c503dc31a03b804e22783829a680f69de95d503dc48a53a8dfe03d92d252d40f7451820e323876624092460a280f603e953e55495c90e0c31a0d980ee37f913e99099d90d9c0ee9d8831b013831a9a695d10c6c0ee0c68e6a3b58eda3b38ec20e5804ea4595d50c6e89a03b412f3748aea93788b9040e69a54540ef013a69a576404f9a380ee0c6804e10e8102227838a04b82560e084820d9a87e0e643670838abe2b08dfa05184d6474950645485160da80e22e68c6633994fe586412f03b831a013843a040812e0d9438b0c6804e0408382474841e79095a10e0c0ee0c6843a0e095320e296490e0c102474804d0d9d1d2534a072592431b040804e475831a013843a04083820d995021278abe3419152498952e14580e24b68b9d127c43a)) (q (ReplayFast.packedGroup 6 0x163907a7dc408f0589d52034801675b80c201d8d2a02394862ce89260729d663bb9d4a16b8ef64ac83424fc8f3275141d30a98292056d1aa1b44017034801605682a274841ab0238ad1056c01605c866201d81ca7598eee210852e4ab937a034815a06a9d5e1ad8b4a75882d674841ab03481723918e4234b8d36023834275180c607681a9056c01610e80d1005c17219880760729d663bb884214b929e96880d20589d520059d5e0569d460d0860a07443430729d66034808e4ac93f234a9d4a3c48b0a2ce8b820d0909675841d30729d663cd858e074a61274341d3034808e058849e754415b034808e0589d5217980c607481590d0ceee1638f363e0401705c866201d81ca7598eee210852e4ab937a4aa92664a7a5a203481627548d3234d8d3e1ad8b3a147857e1799d460d080160c193c24429d4d072c0d205c86620589d5234a86162e29d5e01f8efa07284ba74681de75b8d3e210852e4ab937a47f86b62ce851f05a83a60d144bb0348d2a0588a9a754449f074a735072c0d21278d2a2e29d5e74885020589d5205c80d23419d1a73e825601f86620b582d20a89d621b49d0e2f791aa05d9d6e072a4d249a449f26f80d110ec2d2748436f2ce8169034c51e1ef843a7589cde12e9d0e09a80b23688e42315836e7528162754849e18380d20188ef65ac96ba4ab8c7a9e247bf05c836e1e29d49169cefe2a444bb737836e75286ea751858a01884b910ec36e7529cde018843a1ba9d4616284bb3bd929e968917510ec36e752816275485a67379d0e02c849e0db9d4a4318162754860e034806205c86623908da21ef851e7488ef64ab92222939d5e10e8b3a3468c623cf8cb910ec0623918e423688daa043843a0e98bd613b8d1612e86f63184a4f4318e423688b7e3c1942e3468f3e31847bf0db8a4e752451f737836e35b9d49127dcde759849e2d5922e758449f7599cde01885ba3bd92b24fc8eee1279d6214787be75a449f1279cde0db9d4a05c827647b451f759849e0959cde01885ba3bd92ae488836e75280d20589d523918daa1479d0e02c810e74883a62a784ee1bd84b9147c36e75290b6759849e09580d23688d92312a4caa2c8d19127dcde01885ba3bd92ae488923a0db9d4a0348172198851e7588c1675a849e42d9cde2ce8b0273e8cbe2f581ca05d9d0e0ad9a7932fcb3a2938d1d305dcde018836e7528eee16e8ef64ab92224ac93f21479d6248b87bf3ca877f41e8f81147cb56127c10a02c80b674386ea751436f737806205c866216a8ef64a892ea1279d6209f836e75a908a1dc436f737849e758827e01885aa3bd92a24ba92b24fc92ae4ee922205c86627368d221489d664258b560db8f8a475877d127dcde127922e1478522759451f737849e48b9d662ce8cbe75a449f737806216a8ef64ab92222459d0e1479cfa09c810a02d9d461c79d6a421849d147dcde16a80623bd92ae488891674380d20a787be7598c16147849e42ba4c9127dcde1279d69147d076932851d305c1721988c151efc5aa0188ef64ab92222459d0e4ac93f24a7a5a23bba45e75a871e1dad40a75140d3737876a1ef80d2759922e3cb4f331c7a45e75a4f2f737876a0349d663bb9d4a01885aa3bd92b24fc92ae488891674390923e08f363ca8f3275140d3752806216a8ef64ab92224a7a5a20589d523cb89167438f5275aa80a75185ea3d280d255885793d4c5aa0188ef64ab92222459d0e1ef937a05c866242b8c4a1c79d4602d810a09582727489cfa1169d1a3d48ffe305cbd6305843a7574f530589d522df9d5e1ad81de75b4f331c79d693cbcb3a3cb449f01885aa3bd92a24ba929e9688172198a80a1279d461c59d593cbdd4a1ef8cbe1489d6932fc06216a8ef64a7a5a20589d52a029d4617a8f4a32ecefe42e8fc91efcd9239d436f09f85aa0188eee4258b562458f823e28cba042800232f8f2a3cc8f2e3798bb20db922a4eb8c3d1dadcde0589d521da8f521ef857e18385da7599d4602d80623bd92ae48881723698d9239d86c273e922e3fd810948bcd2a2ce8b527578c129d54f533648a9e39f47bf73787be3d44ef705c86620589d527c88ef63bb9d6e0779d6545dc6fa1ba9d6a95a9d453d4c17235b8f5245d91ef1b09cf945dcda63fdd2fa46f4f5334b96ae5af91d25b08e3a3a3927e148cf3e1484d6f369858a356e6e675147bf36487bd2c0cd2a2c04d0734a8a9b34d8a630fb9a41249c926748417305c8da646d89531bd91bd243cb5229847bf39f82de39d476b3649a75169ca9e74841df34c8d2a3c0918244941d30fd9d2105cdd4a0ef868205c9cf9073cd3e74641731ef9d5619f83bd058c1d275181ce75589527528a6619f85a605c81de4a892ea0588769177dd6a148cd3234b8efe55a416375281627439d56299871e1db851f4219d69058c256097826609b9cfa7379d6202080c617b8161077c95275285a60739d5619f81de48b851d05cd22e74881d27518a9a73780c62549d4a16981de) (ReplayFast.packedGroup 6 0x202c08a0b8476b46a87691efcce2315476b43992951b2c08a93d46c719ba0968298802826462f18ba0868ab881a8a7462f18ba0921ffa2a518bc832200a081179df3219ba1e5177e35a82f884288745bf1cf827e099a88d166d06a45391c9156e48a39f453308ea6420d8452f23099d512eca5a12e451f25f898a2fd45133eba3cd134cda667244bb381913e8d7449f378a60e5108c022d7448b122826e09f9dad122ddd609a9fc5071d232071443b19d867a74e440f3ada64d0ffd10e43943fb01685110e1cfe23cf83431e691ad0c0ce062e642d701395390a9de667898966791415b0569e15077c8be03541db996903d074c0be0ff415b056a271073cf4e2cd41cb218a33105cc09e99d416b1b499c60ef41673c5a625058de3a168a305056c5ba8704127052879218b4103383a56d035c7b68c740d34218a7210798822369c61023c5968a840773f7a51241f8f2a4b7934a40f401701d80163c59d2d01dc01674b808e01d808a96140770059d2e02380d27548076180812501dc01674b808e1b29d660059d2e0238da2364a50a2e891aa93e9d6e7469cde0059d2e0349d529429d5e2d4807675285c634a8d3e3d69a064da85ce9688769034c01674b808e03486ca94240d373780d2759801674b808e22c810274683b23648daa1028da27578ba22d4981e20c8a29034dcde0059d2e02388b20409d1a0349cfa03585d6023801674b81271b2a505040cd2a34d8daa364809e0d8845e10340d775180b60168076752827216f88b202383b204192160359d4e1ff8301035cd3234d8da636a87eea2487e9034c01674b8f0a02380961b18545023dd5601d9d4a0059d2e3918d3234a8d3636a8d9202389a226987ea213889621e8a0a7519d5229980d273e80d60c781260278362737a5da10384ce09c816218a84d6532882604097527578a962d38159049ce4634a8d3602283620f98475035ce460348479023c0d20238d3234d87ee755801674b8e4634a8166027836211d84d20fa88a6754408f34c8d361fb801674b8e46023884e034816a754888a75180d60278479035dcfa01d9d4a0059d2e976812617f9d66737827201680d505adcfa7539d560059d2e3698daa22c87f622a8162737808a174a5d9023c08e0349cf9049c60299d40d30059e9e74b408f34c8d361fb9d4e755801674b808e737808a97685d217f9d4675488561fd801674b807606b808a976857e7529d561a18e460498479023c1ae34c8d361fb9d4e75580760059d2e0349d460238162173816a027a896a05416b06b81673918479058c076752827203881ae755801674b8e467548a6611e8e4234b8d2a34d8daa364809e0d8840e0e184ce5bd408f0059d2e1fd808e1739d51034c05a01d9d4a09c9d561a18d3234d87ee753801674b8d2a03488567548162202880e0239d1a75b809e0d889328e8416301d9d4a16480e20059d2e34a8da2364816205981429468c122e941677598f3601d9d4a16480b67578b52042816648541630059d2e34a8f0a0408602077a75275799e60739d6d034c07675285920059d2e0359d6605a99de034816105ac01674b87f602381631809d51056c076752827201680d6759859202d810a485a5a2156a80a3c985dd040c01674b8d3234b8d2a050a51a942a5764028f99035c076752859202d801674b8d2a4f092c6488810a2ce8b529469d5d034c076752801674b8d2a34d8daa3648a661fd9a1a5bb9ac214c81020d898120ec9d19023c01674b880a2039d1a3c79d6d01dc01674b86ba0059d2e023a58a01d9cde0059d2e023a57e746805e15f85ca17c85fa7519d5275980b63cd80d27578b521229216968855a21388569579d4d034c0169429d2d023c0760059d2e3698d9275b808e034857e17285f217e9d467549d664658ee645aa7427598f3673780b63688d927578ba20198b523e1942a50ca5a2488855a04388be6c740d3005a81674b408f0059d2e391808e75485f20349d663c2a6720358479034dd1a0059d2e0239d5217ca4c27578d3e01d9cde3688daa3648f622d48ba203484022a7815a4979cf9056cd2a6a28e4206b815a71a8c220b790c21eb415b06f84ce53240d33688d9201d8f622e89cde7578b523908d2a5ad9d220b182de73e9d623088bde71a408f01d9cde746805e0059d2e34a8daa36488b20ec840a023857e17285fa7519d6602d8f363b9916a0fe9d5e9468b3a75f408f01d9cde0ec801674b8d2a369a4c27578d3e5f7859a35640770059d2e28880161ae9d2d005cd2a34d816275480d20058a627464017748808e74380760729d66005815a751858e3cd80be9668ef5059e5a2155415b369a6e5005c16275480d20fd808e743801675b80760729d6605c8502752815a16b80820ae8ef64a7a5a28a89d46179a679023c01675b80d205c85020239d22059904205641670589d5203483f6140817207480c20729d66198860a05a81662ce9cfa1be86ea75a9d46))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,9293627408785417),(3,4439649310553493671),(4,5378642594998538279),(5,55399466),(7,25814925356),(8,539329297474124327441930),(9,7189315729775117),(19,105667),(26,7189729393057837),(29,3912687435142666),(35,20217631886863),(46,166693),(52,2291726488709076120113),(53,1737314859203776507445),(57,1035020967602978573833),(58,960764735757185739289),(59,2784586084132881),(61,1118157802722487996950),(64,33484271257),(68,4088545417140809),(69,7516303142908367898),(70,14664814113425),(72,3627732807755309705),(73,8175441434194577),(74,28641145489),(75,7572182309449),(76,14663326968977),(78,8566320366954641),(80,28507736741),(86,2143214871364120891942),(88,2143215221273492738599),(89,15760426880136),(90,12942928595084),(92,31316855445),(103,16452194219151),(104,28234569899),(105,27702433451),(106,28507736713),(112,4829407945452687876),(113,13832683062039556),(114,2143251675183973431355),(115,16451656322694),(116,2165675699789123087),(118,24822792639590),(119,1737314859203776244249),(122,55909003),(135,99006),(137,7296516234747524),(138,14662523495045),(139,14663327232657),(140,14321487258247),(141,81553),(144,7296517979840132),(145,14251008269956),(146,2181821884297139231),(147,16383072373901),(163,4902630614198654984),(169,1755833668441002243592),(170,1135567160955963372047497),(181,59874494),(188,2182562408059122193),(192,8775229331048584),(194,14590177782404),(198,3811435706829984263705),(206,9714466960714244),(207,397288140450902393228292),(208,17142617048252),(211,17139789010054),(213,14661984791688),(214,33484819160),(217,30248103583),(219,11565311005257),(224,2253823699325828737036),(225,17143288923324),(226,2217325329197302061584),(227,13352958760068),(229,8530729333014641),(230,8177094602594952),(234,7931148401453197),(235,1071499419523528271884),(239,88108),(241,785376304128700459016),(243,1135511821040401456898184),(244,59076255),(245,8597930794108981),(246,1750392832935080982),(247,8669813247656601),(254,1894047872303766025),(255,33484826290),(257,3897349347014421652),(259,32272914604),(260,4439156316495236758),(262,25282029708),(263,32260022326),(269,3981685824983572),(270,7436843795895821),(289,739295614101978627601),(290,6203463698522641),(291,19662509981198),(293,739295614445572338193),(295,7586881547922321928),(300,33213237381),(301,2784589441151505),(302,33483494082),(304,45432465),(305,1425851153596562961),(308,8706991291186842),(312,1876317633397928465),(313,1626381143147302636052),(314,8671255282675350),(321,1750392832942435871),(322,16111683855020),(324,8706303695344281),(325,4261783715721736),(327,8247599844120747),(328,62771923),(329,20075359784997),(331,1755761607469777579573),(332,15483396236420),(334,2111383733986675209),(342,62505632),(343,3876957338484241),(344,4330223641182686864),(349,4185544539602240153),(358,118459),(361,16523999666855),(367,7328126363509257),(368,59085505),(375,2253931997923705909301),(377,2253571004612508670500),(385,61164169),(395,4401999415700646442),(401,55939717),(406,16174627780250),(423,9858297498448404),(425,31319214733),(426,49632923),(429,22280832846357),(433,590826360340754685047351309),(434,45173385),(460,13491065852421),(461,32394531470),(465,4902736166918562316),(466,8457466570416177),(470,104635),(471,11842328232497),(474,8671947848776370),(477,123436),(479,6489096157976891432),(481,8597655107217461),(485,63292111),(487,55937177),(488,1644936749329871821354),(489,3212766672973224491),(490,28370107059),(492,32265819813),(494,63283395),(495,8493685769052814),(499,1135437346168111588195854),(500,14320680120977),(501,16655798596275),(503,21640823327),(514,3176350573678631045),(530,548644650502140644844564),(537,10911423485731878),(538,9856644067895313),(539,1320385537884763464204),(540,126183),(541,5047133657292357145),(545,127695),(548,8106861544951447),(550,99999),(551,64078549),(552,1984404021099373064),(555,2038869295147262478),(558,491865409691184547768328),(564,1533938095216669201),(565,59868347),(570,30248091793),(571,24202298039885),(573,20081805642249),(575,5046604515971968017),(576,14548061422108177),(579,7225763712521),(580,32402408636),(581,4758337853920645636),(583,10068167183053329),(586,1533938094001367057),(587,15490522110117),(592,10774465837557287),(593,17074701305409),(594,8636208618234520),(596,64609969),(603,11052161512006698),(604,65383099),(608,850138279326084241416),(612,27432946313),(625,64873154),(627,280906061057060826057562644),(629,13629179370631),(630,64585393),(632,15973171958408),(643,7894097440568372),(644,4474127651742705182),(645,15721588245),(646,55153851),(653,65369759),(660,64593601),(671,5840366359381545476),(673,3212344186721561108),(674,373667590336722186810385),(677,7984500744212),(681,373667590336929423441425),(682,4087239075467788),(684,2143357926889411850769),(686,3320915998990948907),(694,65383108),(698,22967089928777),(711,41759374),(716,4294759445659458692),(719,293118359199224309131521044),(720,15696548432533),(721,2093088959872381460),(726,7895474917122637),(729,1118066216630608997393),(731,17143959761095),(732,8671395412546198),(739,6129158860989295129),(740,16448426692233),(746,8248979203130522),(747,4438689969036078094),(751,16589230017681),(752,17005177559205),(753,16386830994574),(754,27835835019),(761,30254925473),(762,1071499419523797518348),(763,22825623914508),(764,17143690272450),(770,22279223282185),(780,813190783305485917192),(781,1016014860589587770385),(782,729819441938946866705),(787,11759152459977801),(795,6204153852401709),(816,31998188233),(818,11757019470249489),(820,32400839310),(822,738988346639628114956),(826,3320853479591800877),(830,19257708261896),(849,16383207118025),(851,1587452352362197524),(852,4121803489292309),(853,13689750181400079),(857,7442766772962079761),(860,1549749397164411139404305),(863,2001149307240846345),(867,4474618577632133662),(876,8211798062871188),(885,307522461532389530389855089169),(887,2887238926039522824),(892,17144230554306),(896,3092013497195602152516),(901,4476274585912027281),(905,4185966819975155757),(907,17067308298292),(910,65399490),(917,4476025540062769717),(919,4042416641282449992),(923,1002989831802859663929878),(931,127726),(935,7330535982516236),(936,51726893),(938,8601580321473714),(945,17074704208552),(946,17075374246100),(966,7895344994361935),(967,32927468181),(982,11407790846519817),(985,63298754),(987,63285947),(989,11970670339856969),(990,15691842407049),(991,4230174511228949),(997,55940250),(998,8530729728574633),(1000,600638190020214928398),(1001,17005162877093),(1002,28369305752),(1005,4330647011117537297),(1006,1025254872427242722310),(1009,33349030568),(1011,10387101273607246),(1013,59085457),(1019,16451657373322),(1020,33348768424),(1028,4434362221341717518),(1047,16662251282114),(1051,15902035250318),(1088,4309706535677499977),(1101,3753621256284446765),(1104,8772543756707985),(1126,33213479585),(1137,4331350711309991953),(1143,3589081871039508782596),(1149,17070932978840),(1158,137993),(1165,150285),(1174,17066897736249),(1181,7258857692533893),(1190,65383100),(1193,33213237383),(1205,567718889554801260761604),(1212,33484301016),(1218,13288409751697),(1219,3068228997557279244),(1221,1750639675718790687),(1224,2183829940423897622),(1245,4758338403678032390),(1250,8458432946422353),(1252,3392910653373043239),(1257,600638189952170999322),(1265,44911236),(1270,12736898866825),(1272,539329297475363698656260),(1274,16039071025805),(1275,55675533),(1278,7444102815021820438),(1280,5766898775895075376),(1282,39487557129),(1286,2273100447006618365062),(1298,8601510926979756),(1301,13288140267665),(1304,1984826306456751172),(1306,43321389),(1308,33480351945),(1309,2183831177381321289),(1311,295535712162958065968365078),(1312,6777679134029016629),(1318,27432946308),(1319,2291023927168291122324),(1330,28491950096),(1336,7262026296771153),(1342,33483506381),(1358,59868350),(1366,2995146326294041),(1379,3392981442373903405),(1381,4185967232828887085),(1385,2253679091003568709677),(1386,8742248285587529),(1387,30255718093),(1391,600638190227451559449),(1436,30255718545),(1446,59087007),(1460,12528164811287),(1463,33483510481),(1464,345333391439504313953297),(1477,8600954972960825),(1479,3876132708717076),(1484,31319218341),(1499,2217217242806245169680),(1505,63276209),(1506,126193),(1508,127671),(1509,4476064857836049562),(1511,2182315153502777873),(1530,345333391439435594476561),(1531,16523329626795),(1532,64324798),(1536,85655),(1553,33476153498),(1571,16454610150060),(1586,3392699276957342220),(1590,4401504215877573157),(1593,32669801114),(1611,8777708605637810),(1644,9856648229432337),(1645,2127990070149660182),(1647,33479301314),(1649,6626779440683053),(1651,49102988),(1660,13012962407476),(1666,3392699266219923981),(1672,4451847477872836118),(1678,47270111824),(1683,99003),(1686,1587452561877381652),(1690,4366674994937026704),(1696,7047339142091398),(1714,11759150042456590),(1718,3393193098364350517),(1750,17140191686825),(1752,13769684058166),(1757,3608519804668940934),(1766,43330093),(1767,5357938585176137),(1821,8034978689794188),(1903,7226632553438344),(1906,10915478337514015),(1914,3176173414194881038),(1922,978832084474884268042),(1931,1921998196476869644842),(1936,8322989976095),(1958,23376050819604),(1959,84621),(1967,12942390411404),(1981,6626366317419021),(1986,1737350825342747612205),(1988,9330740770671108),(1999,2253679302109797833253),(2000,2021310365301481487),(2009,10280714513697293),(2031,2111386003336866313),(2077,32808217284),(2093,7258857692533897),(2135,3898195765886259332),(2139,13237654558633497),(2161,25012299419),(2176,3418735867608593),(2178,7403108342513295),(2193,1921997983236976035849),(2208,1163698193148614210036870),(2214,31461054611),(2216,20217629527567),(2227,7258857692535430),(2253,8597929955969557),(2264,7507628108358278),(2266,20218434833926),(2280,17075377121445),(2284,14321487285439),(2290,2217814751798360351369),(2300,23261685905),(2301,8736602387934743),(2302,16383071298190),(2303,95917),(2304,3898442679941695633),(2306,31998184587),(2309,32677927084),(2314,141381953524390904523374726148),(2324,30252810385),(2325,1118157804029904973844),(2327,6489096157701104168),(2337,1984404021099373068),(2357,185097),(2364,25274957460),(2371,4261370867760654),(2376,25281785011),(2377,10315903189158404),(2378,13839362495620),(2388,13351212358278),(2389,33350342356),(2392,14536653850295825),(2394,20218434833929),(2412,33350338771),(2420,970293083384113794052),(2421,1996074744839822970500),(2425,1025597568283200200196),(2426,12941449570437),(2430,9541847003204100),(2434,7083486392946823),(2436,20217226874383),(2439,1958964517782580133918),(2442,29046938245),(2443,8742248554809544),(2446,7402901637503626),(2447,16378902418055),(2448,115353),(2453,25550220467),(2456,15691170269833),(2457,19662107328025),(2458,106174),(2459,20142064946694),(2463,8142461598002838),(2464,28104034981),(2466,14041896524423),(2467,193),(2469,14177053777542),(2470,100027),(2474,2217651881828673725065),(2476,27971652753),(2477,25274692244),(2478,30254925972),(2479,1071661547869930533913),(2480,33484292792),(2481,64841362),(2482,125101),(2483,16383207117969),(2484,115359),(2485,64072345),(2488,14663326966404),(2490,8742248278743208),(2493,32265828012),(2495,4330326505487098413),(2497,7047336037483065),(2498,25144148113),(2500,19318509944345),(2501,2217904611242115932302),(2503,59079840),(2504,4331880128472782480),(2505,4434362221341717521),(2506,4330716830105901632),(2507,17075373446298),(2508,10068163423646225),(2509,5921439236297348),(2511,25550747306),(2513,28238752397),(2515,16868537623211),(2516,30645766805),(2517,28507738309),(2518,59093151),(2520,65389215),(2523,3898511325723962502),(2524,8247601861334669),(2525,15834118977709),(2526,123575),(2527,123586),(2529,7332463243241612),(2531,5174431337616544794),(2534,2217074605982281133599),(2535,122067),(2537,1903696732397534786698),(2538,105147),(2539,25144140309),(2540,49096844),(2541,7402756276291629),(2542,16454049120334),(2543,11971017158466116),(2544,4330223564931235897),(2546,7508316920037529),(2548,12527377613369),(2549,14112771096730),(2551,10278585284708868),(2553,3176173276195987983),(2557,4330717391811289658),(2560,54366865),(2561,2217650577381043495469),(2562,20218437193225),(2564,19662508932622),(2565,23129574037),(2566,188199),(2567,7224912419036296),(2569,33349030600),(2571,4330717392616596032),(2573,4330012463664752158),(2574,16517802519604),(2576,4263160526942742),(2577,4263160526945817),(2578,513530793883064147939442201),(2579,4330716142911122449),(2580,2093088959743933977),(2584,4330505730185798208),(2586,3808369376994810405),(2587,10386271933336068),(2588,2143143165961454301845),(2589,4902735617156455436),(2592,7188073526886969),(2595,1921636923615767436297),(2598,127729),(2599,14537822081400337),(2600,61711547),(2601,4476029261666370126),(2602,4476028293151244816),(2605,65397455),(2606,15414813339792),(2607,17144231325849),(2610,9293627406424585),(2611,59091601),(2612,32932195507),(2613,8777430504675472),(2614,14044990873741),(2615,8178677567555720),(2616,1178087050759530154631304),(2617,3826100226458150942),(2618,32005277890),(2619,16592860716738),(2620,5263726725977360900),(2621,10281059184822788),(2622,20081801185813),(2623,6909078241572869),(2624,8596278272615957),(2625,16524141238317),(2627,65397473),(2629,127675),(2630,4474127646628019743),(2634,813190148403008123929)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x163a19950ed43688387fe81954371fe882a82b459f16d859e163a219056c15a50d858e1689e0150de23679c858a89c45b789ca1c216da26150bdf360989fe550ae26e785826a7f954231c39539485c70689693920744d573559215478d1e27db45af09a9ffd0f7c3de24f458316b8582165a23516be1c216ba271507c1ee0ef541b866a11e7d09fd10e3c38e909540f9dc92f90c2c30a36e53034c09e6e09b9db54e7d39e7f4540708e83ab11683a94fee1c27f8a236299a23d4f5cdca2fa53c33cb8d9656b53bb137a4514ede6fe57c50e70de90e5016c05a04241c3070a009136c4da71d53b30508b7e21753a74e99d9e0979db54e9c26609c9ead4e8c27279d52e710a8361171c5c6164a2711dbc4a213b40137899e76785876e4bb92e6967a502004539f0999de1003cf4a461800d16ac5aa78085c688d45ab16b85aa79c533f2ce8d1107ec1fa0ef4a072b08a052c1cb3a2c149172d489154c0c27e099a0153f3cf3a3f3a5694bec446393433b0ec833948dcefa01f858a02d8b4ea1ba3693abc0b209a821901bc06e48d9f6501bc06e3ab52eb1c682d53d6e8fa02e8f59486d0a606049170198eea245a4d6917517b45e8fb73288fb50e2c38a5e041c301681c248689153decf161ae8f794b7cd564a7852545ed17a327976d45ed78232a975d425cf12519400f45e800d070c17607048df42588dd3a5e7069124ce33a588ca33852db37388754b5c66207f52d3020a73549fc6621eb4f1b3c69c7e3259c9d498cc965df525f5ef8c9a5ee4ef76638ef66685257654a40665252430209e4948ed7be5f18ace5ee5233108a78d48be61e653486b03e8de2983944221a522b7e4a21a19da2a913ad15613a51ff6bc8ace6bb51ef88e9faa19da2c121ad39e21a51e378e825a7ff51cb3f7903f02d8f3a155a81a40f5197198866619ba0fa9529ef1460c3eaa1c4e0351d8e022ba4f9b401a3de3e6a8dd45fd1d25ce517747497c9414d1d2619504f4749ae536ad1d260c4b332498b3129fceea29f489336a88910ffd13a0ff504b413904a414804e3b7510b3a3904a413a8b60138799439ca0251f40e716880e5431cdcea4a4e1744f8e150c6cde60c6449731d849542bccd690044e332084e1377ddea9f98266377509723988fa5ec508b4568a4a24fa7d285e507f41c9bf53c1ca4654e475f1d78f061d09abd410d03230f500b5e190c21ee4fff2b08ac62814ff727f93a53ecc9fa3e24af30548af105bc16e2ba469f238869d3e2e6162388e99338c8e26b14adb0138ce22494a9b2b68abe95c911a3fe8a993e0cf7235b4f77315804d30ccc660ba4b733718c6a30c48df64688e25f348c72378b711c0c7022314f538dfa232163a26d3d3cbc63444f33a3999053cbccc67864f071d79a153bdcace65e48c71d088c535ecd7a47049233c48b9d1f1d1b6401a3a90dfc9220138e0e44f8fb246087c664b8d321f8803e0df94193aae17a29ca14d3a5d82e22d984135ed0520134b731d08a75104cb7210446bf1af83bd35bd072013917d231c8c629d4d5b1e083bd212c7b6508884a4c08d7a35d93f9348e7f6702a7f66f4a7f631f9bf1341cc7a6244cbf381918932ee4ea0a04c533448e75312e7163454c1740a83bd0a2ccb237880fa083828a1384b630838b1632090110a2d07a32c8b166b293ae4eda60e4958b624248289300c14e8f24bf709ca149296d1da7004a07318804d1dac76a6608a069a39c311dac76a4d19c3128dc4ca3a042f332082f11daca06660876a5a69ca91daca36281998258591d64769cb272b913e3a38a5a97ba8b6412904e46ba29a1da4a37281998228d969a72ca54272a91ce72b4a072819caa3058a0672a91d6a269cb1281cbf672b8a0672c8dfe300913e357856e53296de4788c51300ca063a59cb1281cbf672b8a06990989d2fdcbf64749cb12fdc0f25328bf697d9b852fdcc026278bf672c8a064749cad2fdcc0262788ca27f8c4a72b8c522fd9ca9314d89e1e59c9a12d9c6a33f856d312d61647699be72a4c039909caa4759cb23008c174769cad300c9fe2fdce8ea2d90321579c99281e54223e836a6f892824a394424759caa7a59c6a5e299b236692d253246d367186d22814b8b022a5d92dbcb6e2e2867e1a09fad2e2d5a68c34b6f88fa2061a19f312d7ca628c386668b1483f816883e8814b033aaa8e92a7c8428bb47a77459d362069d41195c1e60538e0a195812a97547a31e987a12a6d00e4058ada50f80a294f94991dac7e21da4a9378e86727874a673b991620744a6319c867e20da07d293c0664b547bf2b187bd28ae2967df867a8c14a238bf9f7619ea28d282c66e1a1a2bd26fde268b0a80a89549a37679faaa029f35262c97e262867219fa125262e0ee19aa0e925fe0fa84c866685349272b08ac6314804d230c18e19748ab3658b6d229ce5a3dd4897225a21a8aa86668bc4897225a28619fa1cd225c67219aa1ed222d11246b47bf2b087be013480b7a7880a93d486320ca111) (ReplayFast.packedGroup 6 0x1298e8e3f1858228e41d307491622db48572158011251dffe098a301215cf664708ac61c28a05129c0121b691c1074d5960588ee23c38b6e129877a89681d27ff477b1a093f9171ca823fa85c51dbdf6e09b9fa11cbc4a62db472b09b9fd1171d02e167cf0e50942ab1a88f167a793c68eb802e0aa453f00e9a81129df362999ead128ca1a0f3cc4606942ab9eca515097c27a097a0150a8c476673a3e50a5c18e8c841db74e9d721a09d05058c59e128413f44e94b250f40d31b3818667040133a3801101dc1620f3a259004c0d204f8012022807607684a617f8aae0a88ffe1f1a4f5076c0d2004808a0aa861a93d407704f872a01d80d2004808a0aa813e3c5872e98f91c246d9562452914e171861a0ef853e15f85fe076859e4ed8295076e25a8a2a30a8c1a2f23f7907a076841e8c38856957a2e5186d1b6453914a3c590061f186170e5894657c45c71b3818607f8c1a249a3e1129c0d22e28011128e30a41ea30501dc01218180d1004c076004813e171859e0f380d21cb9e9e12891b60348f1608f804e1f1a3aa12983bd01dc13e1ca801204f85c616783ce0aa80d27a784b2128877a09c9e2601d9e71171e25a8a2a30a78ea306058907a472459f42190928e143cf05885c5004c2aa04f80d200483ce1858fc50f3c0d204f82aa004876e0f382561cb8a3a18087ca18689d60a78cd60ac804e3aa87c60ef859e421a2c219b9fa91dbc57e3f143cf00482560aa813e896a30a78e83ce7db8fc615fa56a4b192220168b3a9118f4246d43cf004813e034a5ba15f83ce420a3020a7872d004c01204f8729004c9a2034876e180857e0aa813e3c591b61f2914a26f801242183968b09faa8d3877a3f6817a19b8a72782401312c84a209c9e26794866e29c8011275d1b636b8d9a2498b9a1f1a50926fe25a8a2a30a78e83ce3cea56a3f790820e592ca8c090024d2904634549a303486ce02582aa04f872e06191b607a81fe3668dae3068b9aa09477b4e89fa91dbc2aa3f145c71719e15185c602515407705e866e01d459f1de92ee96789a219b89bd129c66e3f6a2568b0903e78944a37ea9f367d291ca76743cf523a259076e25a8c2a3063ce81da03642ab0348f163fe901a2f091b50a5e4129368476460876d04fc0d204f86ba1e4a4c504fc0d2402829604f85fa0aa83ce2a391c10f3c0d21ae82967af42ab3de86ba3c591c246d86f23668dae452914e3ffa8ea8f88bc694289d60f39762165a37e8e0907a12c42977a780d104fe52e034c13e05a80d21cb829605a81ee25f83bd093e29a95440d33a3813e1caa79e04f816a1cb818647091b636b80d240090224dc824e4a984a609440d349091b636b9562470813e05a872e061859e034861e188a63e12882521858e4a0aa815624f4617188861e24f857651f44a312984a211c83ee24f40d349091b64539562470813e1cb859e91194be18581561dba17a86780d285354bf490813e05a872e9e7859e15f94be3458c464bea19e847a1328539de242191c952fd1b6453a4464528dae36689262e6a3de07a548f8a2a30a4729e39490d01604f948e05a5083420909a8c2413f1678792516813d1e3c90e8df413f528813d10ec01610e9d050d5cc1a07dc46a275413f1ce859e1e083be1e3900a29191b636b914a07d813e1b484ee46b8f0e0d589d62ff8c12318a3ce34649d740b8fe631243573c38db6184860e0d5912504fd1ee3ff913642084b216586d213b89d60f9813e93644b35d597aa47597a107dd1b636b8d9a9e7878207a81f63068d1634784b24908ba107de79e1e091b63668dae4538c5e07a94b62e581f62f4c18a4be8fe63038bd107dc78207a91b636d8d9a9e791ae3c394be2f5900207d93724a9844e101815e867a11e83ea196778923686454bf5d8a19552dc6122e6a44507ad3ee307809a07a81fd529dd3a75c8666005472b28787294e4e2367e986768af4adb88aa2b219d9f991b4def67bc459f9a386d21678e8e28e459f16786d21608e8e3f146d316793921b494a62b68f65529d016523cffa406900ea36a8e94e4c59e16090ba2498f65160c58289693928c147c740987c5167c59e516c6f2470459f402859e4e9d4a228ed4a628e91d24769a1128eda0e4759a15167c59e28e94ad167c73a1678a3b4029301167c59e056945a0fd84ee28e8935411cc2641153035288fc516ac5aa87c9e3a16ea305293de3a7ffa2f28bfa30645b8a4d16bd30216b9e39165c59652351e34e991e116bc5ae8c0539f4e7a14d165c5967e8825a805459709d826a7ab416305885961649e71016c0b601654b30e5954952bc15a0b49459529d9fe67e91ce68054a33a386f64074faf3b68ac635b8a05397ccb239744b31e0a8da2c88fae54e90721bca40a46d8bc612c81fd51fc3ee11c546f51b947d16dd7168ed459f16d859e8d2858688d548f79b9d9e0989db5521d46e8dc947f2d59e6951bcb4a2d39e71519d42e5198262806858e7f854677c6858e7e9545b83ea11e)) (q (ReplayFast.packedGroup 6 0x7dc24e004a68e01685ae4788c1a34590723ff87c607d424f3a380021c6901d074c24e07441eb0e297a1074c1d20008f4a18c81ea3a341d3074824f42881ef3ff8f65074c1d200085ee178801207b8ffe3a3805a47885ae1f1835507bc00207acefe02341d300085ea1788a1e2a841633068d1d004c01200081271bb81e9004c1620498011058d056004c012058a5ba031c0029a39802074a79e5588e8e46d8a3a3f18d9a16a80c69db41d39a380021c6808e40791be3bf8a3a4548b9216a41630588ffe3d9816200081d207ac6e647041d30748162004800247095621bf816a3a3861a14d91b600a8f5615e41d300081d21bf9309074c01205a8f16136416305886ee0004163000870605a8f1602340131e4801104fdff219d9fe1006c85676740130068012049c7be3d940770198a7d006d056004c0769e78ffe00091b647087c63d5914a8f885661bf801a173816a11a902e3f98011006e68e000807646d8f563ff914a8f887c60ef8dae36695624708e8e9e7825615986fe006902e3f98bc6049801205a412715f800217585d294281622e88a4e0708d0e79ba36e805a37e245a381006cf163bf8f0e006408f41c92e901dc0023f8856641c87061c6804e0b58a06408824e05a401b04985b6225401304da551000c01241580029a3801a96e8aae3f18a3a160815a1b082be1eb401b000a68e004801a02380761eb93a641c930252886fa40a8d1601694663d44077004a68e000801a02380763f194ae28e408f3f886ba3e9895101dd4a2006c0029a3825e004801a11a801200081ee07a808e04f81d225180765af413f00080123f88d16a35906601d813d023c0123f88f3e023801200081ee0c281eb000a68e0978012006801207a84a60e189460bb8f164098f0e17183bd0bbc1ea00480020ba82ba0bb41eb000a68e07a825f3f1825e28e41eb000801207a81ef408902a93182ba05a41eb0049e5e004800207a8fe240981ed0bbc54205a41ef41c8d6e44389a107acfe23cf918e335804e0d0401b41c87221c48a0605a400300480021be801200081ee15d86c23f8801a18482be02081ea1bd91be3668db63698dae2e591ae7928f0e30393724a992fa1138406057401b004a68e00081ee15d86c21b88fe216581ea41c906a52886f601691be3668dae45494b62e991ae3c3801a060899a1de8d220bb81c9165c79200045770b38c1a0c244b320aa3450bbd08e2e7946e7099c964759c9107bc0029a3801241c906a52887921be86e21bd878201691be28183be454914a2b681ee44d859650b860a48a8a5e216a84e6dc41ef013a3e2345400307b800240a83be0049e9e408897e0aed072013942107bc1ee00480027a790720ae86220bb872206180c246fa0b69a584d10bbc002188829618782ee251a68e00486a21c984b201642971ab829512cca4612c857613b46a347c893227584ee198a1968539fd209b94190aec01241c81ee3f8a68e0009e9e0bb8efe4b386621ab82ba1c8818646f8db636992a6094940e8ee42bb15f872629182ba3ef805a16b815613b84b3865872a85342bb4fa976289ba36e88ca0164b7a2b907bc0120009e9e0bb907207b894618881520ae81c286541ef00481ee00043df718a79a65742ef0008c1a00482ee0c2d07234542ef00480023069e9e0b0862207bc1ee4b341c34e29c9272d8c6a731413710a8e4d023c4a60d040039a3801241c8aae000805a0238d1629981d21c88a05023d07240882d640a87221c391e21b28169016c4b201691cea2a405b5d491d25e940032ab801241c804e41a800201691be281914a05a87120b5a3de3bf8f0e0ef8946171405b41c804e41a8fe21c8870e46c82ee0ba816a052811e04d81523c58b363b78d32222a4da3848309000c01241c800205a870e0b590229aa8165000caae0049072013906a9a38fe23c58a0635ba3aa1c8870e28f8d32000818233ba4f6202a82600a808a18a8b360f74003095857e198902a3438b3a05481c218a86a224f83a6000a2728af9fa679ca01a3558059000d0921dc92ee967921e000808d070c1520b88b3a198857e18084ce070925a8ed8b6e473a7c12dbd87e2369b71070e2f279481c27e44aaf0049072013906a3f8834125fd4a630392fa25f4a8f44f8cbd299c16a1c481d1281cf160b543130c487e1275c18251c9279023ddb60239e1526fe37e79b8b528db4947251909a423a305268c04e343943e32f49478c090928df479b5388f1904fc13e462910e52c8799215de2619d9e011e3df367e99d9e2439f9d1decbd63078c1a8db9e6e1e394291dbe2be19da235097c5823c58075074c1d2097894501dc58201d85430228541171d59667185821718b6e1de91623b992167ff472f19b9fa11a8c0768969f6e8c183fa78e45c7160872e56544a72b08ac63dd41d31db9ead004e68e9e7801207486a24708a3206841d300491c21c288561298012268857e3ff8fea46d87c6452914e8ea83be8f88efe3c385c60749595268c856) (ReplayFast.packedGroup 6 0xa1083721bf486b1da85ce21a88761a891d26fa48774749b3121ad1d2663485765d999e23499151efdb3618c9a2d03dd15e03d47af6c299065bf98220bc9b210cec33a5bd47833ad8ec91dec9fa56f47732b38dc62c58e01171cace39685c505bc16e4a045133c485111caca3299a472712b96751c7d68e55697291c5d1aa46447076c09c520cc98810ced81a63f9aee1889af5017c05e0ce46cb49292523e3935a1b24633083a56249186311b2c8a67a6883229d463306fa87516dcde216d449f127928d188c0fa2c5820e1258b726ed45ef5cb969255696fd173db2e662955a6f9443710d9c4d171cb1651845b739683322b390d221d457737e9e969d69c526c0a846657456b36199b1129c86a493828f03e828d0f4c9f229d401f990801d0e7ce660de912e91d8221007d3ba27a83d2007839e598876227997265bd857612994ca0cc856a5d5a8261d897425d68f6a15d96f616d968a790a5f65c445b7132a5ee24fa18915ac7625d08de233c99e228d8d9a5a29a5a27c92050e7c3d2007839e59e91d240596750e7c01e18689e612994ca0e784a653289e6474901612bd73a5c2955a5a8439f5cf96a6556970d007c762007839e61b84ae15b8dfe3198cc69d698765ed820e2c5913e279984e108901112bc01e0e798869b497b61a4987608389e6613981a943a5f660e439f0e783d337f913e0d68e8e90c844a15b98e635b439f0e7876200783d2279876626a861a474989661a98b65f3842227e820e2d88fa245492590eee5f624f439f007876227983d20e789ee0ef874e0f489e600789aa186901662c97ca6199832083842227e8e563e843b762298523a58aa50e7d4fa9d8913e62498b261997ca1088b61007c39e0ed861a27989ee00787560f484a616d80fa32c856a37f901e3a389f240c83ba228836a12b456b32c80fa15a828a7139bb26bd9e4297d9b6915acde2658995215a98fe6558f6a43d833217b45b71d8994a6ea9aee7069c1e0da891e0838c8e37383324a292921888f8e5148dfe44f8e8e8889032386949698644e328f953912bdaf66ec9c429c485c50eed13e03e804e65498fe655833238e83b90f4ccc62ee95ae3a08d921128e4d0edc39e26a87660f484ae15b8c66331804e0ed89e640789f2138836a5b888b238ea6c1138d01e27c8e8e40c913e37f876626a84e22388a764d6945246aa619138d8fa175a5f663d43b737f8e7e117856e3318c661d9876226a913e2798e8e407a57240c89f213883b66f29b0e5569c790edc36a40789f23a3903244f87660838902228a2224d393be5138e363868a769868f8a0ec83b643a8d4a6c444e365a990265b88e2373833229d934e4d493564d6a4de3e3944251483c29868d8643a85ce30b44af0f4839e26a84ae474869227984a6138828a7309bfa5569b39138c76665185d697d993112bc3d20e78762474997a2799bda6c784a65569c8d129c85e08e8dea112845e3e58bfa35843d39d68d9e10984ca12b84aa16d839e1d983d203e86f277543d39d68d9e10984ca12b89f212a820237f8a3631985b61d9876226a8e9629d935a494828606b83d224f84a50e7c762186901618c9c26657869271284b60bc84e222c9c623d88dfe0e7469341c93c118cd016186876218c856e37fa43244f8cc611787060da87161b29b3623899b249b944292093564a086926fd471715b8c6644f9b1a72089024d3869295c861d1c1c7621c199751b2c4b647984e118cd016186876226a89e627b83be1d386ca1c1836a18c841e0bf89f25b888e223e9b4d1c1c9ee0ef874e27989aa65085d61bfe5f610746cb6c699766f586a31088fb11a4c9aa2778a2e0ef841e1d389fe50046330da89fe5fa461f1879975188d94a70a9c1a7079aee0da90f64c888f20cc8e22951a3ea9cc461f6c69c8a5569bd5186ca369d6842640d43bb378918a4648f6222ca5a64f383b917bc8ba4828d8a45c45d7232837227d96e1174c96a67440cb032a42d173ce1a35245c73739ced16dc4ca39e842616d80426dd45b71099b7614f802a030838d165e52614a43870e1998d160daf223c9c3d15dc576598457b3298cb27054567159988115dd6f623c975915ad96223c98fd159dc6223c9b0114de90285d884283c44db3aea62d129c4a61bc9dde7bb825a7f344a77778bf67bb446b5d694ca43d96f5101d12e4c743876668ef69974357323a5610d0cde62e342ef44b83728f442d76cc9b1e3329b39097c26e09e9d89093c2767aa41f75d69c2a3269c3d07bc1ee7ae827680941ef09a825a7ed41d30749f5609a9ea5074c25a09d9ff5049cc9e5d140c70b78d19004d48626f400300080121c5871e47040130008126004408f3f78691004c1d207d801296e824e9a380c602385a9031c1ee28e4013004824e9a3825e47881f6023c1ee00080c63c5a6620238619097c1ee01641f700081f6174856a004825e05a80820b58ffe9e791b61f1914a8f89e490b5c46a023425f1c186fe47041f707d81ef41581ed))) (q (q (ReplayFast.packedGroup 6 0x101d8b232a988903dc9b203d43fb31a8771003c5ea00343df198a8050bfc1f20bf43d331a85c50edc8da10141c31e681c10a7c25639740d30a780d104dcd3604d43af20794350e7d3b294742930a492d10e1cc1e425437f00791ad0cecf920df431b26b88490bfc7d219542ef26e88c50b5c5a20fe428763685e507dd13e3818fbe462416f46a900e3fe8b0103dc9fa1c092b503bc4e2559804d03ac3de107401f27a816e03b89ee0ef89e600780f603a8dfe22840eb5a6a64203a987260697b6621988261e90f607d96621378fd690f855a61b910261d41f799081be3298aaa61ba4060a1987503ad69a07d82d60bf836a0c6833a03a975a7159c2a718a43e0cc843503ac36a0c6833a39988f20e180ea137a43e3a0a71e1568c6627c90320e79c427079bb62ba93ae97d945e0bb9b6d0e7c8f2379836a399833243d83424f2a4360e78ace3daa6222cf439f3969baa2739b6103ac8f25d094ca11a8c963da8e5a0cc80ea360a4550e1c8f299097567148706709a43e43d8b3e712915e044433b5bd9aee6be9b02137a43e325855a6bd9032171431b3f596f6532a8425d642ff5a298fe65799626558fd690f90f665299523da81110b5d69a6bc97466539c3e1da85823f58e660da833243d9c162cf912e97d9b6507dd69a09582d606f82fe0c6833a6c19c5670a81f671883322b38756129433b0da81be0ce87560e188f2a1299b2939828d0e1cca66bb9afa47f8aaa4598b650cedc52a109b010c6cdfa9018e76319831a7138286718431b37e8e76319a4060da85760a19af6a109c410a1c75606f820e2ec828622b92463888d650bfc1be63f995e65899563298de60cc90f60eb8aaa2ec92550b5daf26539c3e1da85826eb8de60cc84227908d4e97c9b6503dc0ee27b83be279801e5a6a64235787967a5a90e03d98726069662621986e61d987a06f8dca3268ace0e140f70b597425d1974a5a294ca11a975a0da80f604442d70b5833a06f82fe0c69c4e1889c290c6c36a23ca84aa1084b671042ff0b599526529962655922e31d8de20e142d76539c3e70582f270b40ef03b816f46a889d03bc9ee00780ee05b82d60f4a6420c682fe1378fd690f8e821568c6640c839e47498be62585c662d439f631989262e877262c42ff59d91d259e42d79908d5e1e59e96532966652a965e59a966ea43967a43d947640c8f6505bc0ee27b801e05b83d227b83be1d389e6007969a99089aa0b582fe108839e3fd86fe474a5f6612439f36a98350c6d8aa47498a50bfd05261a42d745d97cd05bc0ee27b83be279801e5a6a64226a87967a5a90e1d3816e06f82d60bf831a326839e62b8486617439f32681be1d38dc62b3839e27e842218c86ca3368ff61d1820260f87365f6439f61a985a0e1d0f62fa431b61489fa0ed42ff60984c660542d75f397c25f1925e48e97b243d93d505bd8aa60897be62698562398c3903bc9ee00780ee0b583d226a801e27989ee0ef831a0e7969a0e182fe12b84de90f855a40c85b605b875247486a2701416f1879c0205b9cbd16dc36aa10955a16d9bd912bc4ae53242ff0e7969a0bf92824a49e8a17384de90f855a40c85d64749b1e2ba9b39175c61e2ba9b35173d70a1d487ad0e1c31a007969a0e199a2474999d0e1c01e5a689ee0ef831a26a89e60e785ce0cc8dce99088de17584de90f8e829c7855a31989f240c83864d492724ea8a760f08752361a4e26654387396939a3e383420e145d717596a1173d91a47499150e7d69a1da85ce17b875203c88690c6c9e6007969a357879653285eea438dce349831a0e784af16d871d0e7d70e5c096fa5bc8b160e7a5f65bb431b34996a65a5968e5a090f60d08e622c594764ef831a40c95625a142d703b89ee0ef89e6007969a26a8fd637e9e965328e7612b87521eb913e0b547af53284ae17591d25c386a25cf45d747496a503bc9ee0ef89e600789aa1ef80ee0f4cdfe44f856e0b5ce8e0d6921903bc74e5a6a64203b886a06f82d60da83d20bf85d670091d270143d327e92824a4a482494934e0a38e9629d42ff4139ae90b5c8de21588960bf88a503bc74e1e580ee06f83d20da82d623886a21759bce12d9bed175c8d2a109bd90b5c5d627e92824a4a4827a2934e0b588fa29d45d76ba9ade0bc9ad50f4c79603b88de1eb82fe65b993e9de85d664a42ff234997aa1083420dc93d264893620f482fd1ebd91a643990a6408f323798e5a03e898103bc2561da88ba1eb86a20cc9bc603b9bdd1ebc7ae6cc48bb64e9966175a5f664947bf27b801e37e9e961ef88a344f8e8e0d6818121dcdce3d147bf37e8e763198146118845e9019e9627b83be1d389e6007969a99089aa21a81be21d87be47488ba23886a2228833270148bb6ce84866ba47bf0ef81be1d387be39586a2228833270047bf6b989fa1ef487727b83be26a801e990969a279874e7a5886a06f8146118845e237887622588a20cc88a747499a1228c3ba7b44897474991921dd9ae6679916) (ReplayFast.packedGroup 6 0xd81191eec0369df439300d839108bc03608b47af00da3611e7c03638e479b00d89c51dcc036417474700d8b0d1cdc0368ea471f00da4d91c0c03690446cb00da3e11b1c0363b7405300d80511a8d07a79c463319a9df5185c83e87c45efa0b9c227118c7e716448712185ee20a886117be18e210a0f5121c48681445c3a1891c65d4438b18b838a15a45931649f962059f85164c7fa20b9f8d0e2c832206838915ac6c60e0454b152a2ae1fea2a5152c82e205a29d147e05619b9ec1130e1e21a29f5d12bcb520b544a774f8e4d0e2caba8b841eb129838a07a8c763229cb507ac1ea129cb5a1298c86323977d129cb5a5dd8cb6727438b731838a3289ca10a1c2867cfa2050fec4c20ef43cb95c929a11483c90edc8e226b87790ebc3ae50e42f30ed9b4612b9b0214799160fe970a1299b4e9908b8617098323669b1a0bc8a526cd44af147991612984ad147c3b69b49b450fec4a60fe9b4d129c3b66d184a603c9709129c3b66d18dfe9908e8a9d698326c09916129836a1479b1a37880fa28c8a3e6b9841e4a088ca8fb451f0ed9b4637fa75a645a64260c836a15b8c6644fa4061d89b368ef9b2d12bc0360ed9b4699098320da84a627c9b4e0fe970a12b80fa6c68dfa901876239d9b366cb8c6608386322ec83be88891b21f144af0ed9b4699098321458a326b943fb0ed9b461378fd6914a8ce90f855a6c69b2e6cf9b3640c83f9129c0360ed9b465fc837d122c01e132a4f10e5c4ce0e543cb34a929a446984695e89ee51243b700da68e6c08e6a122983237691d66d3901e3a391f25288e3aa4589f228f872264583b646b9ae6999841e5b484ee118845e4a3a482232a57251093f66cf83ca68e80e230c449f8ff83bd122c0369a39b023a999161229ae64759b4e383913e38e979246491ae107893227b99ea03d83bd122c48a6939b01122c48a1299831122c49e6cf848a5c29426a0e90ea23284ae9eb8b4512be7aa4759b4e50991160608e8d129c48a5c291d613383966d3448b69384a61229b3d129db02127d1d625c9b4d122db0212780366c0a83a27f9426880910e44584ad0edc51e3768e6a0da83a60ed88b21299ae627e92824d0928e0c794420f280e2122849f4759b4d122c4a66b989fa108848295c9b3e0f68e8e407849e1c8848a5c244a767389e65098a2e3ea8e2e3c38a1a3a3910e51143b712983b5147c3a66d1801e90c9b4e23e851e38b908a29ba149147ca3e9c743b76b989fa0ed851e232841e29c8a3e854451f90c9b463769ae64a0928e51089fa108836a12083a64d0a14a0f2831e95c9b3e0f6827e12787250edd2824a3945e27e9b4e23e851685fa14a0388a3e10783b6152859267a862a475a8260519b45129ca2e10788ca85289e61b2449f00d991603c9b46a459ae64078e8e0e58e3a221870e1c898329b29b3637692820ef880a9208c6e4fd81f223b9b2d11ac42e6ac439738397920e5844a673a70a17b444b3a3913e4af83fe0d68d6d0e5c0363a3901e44f8e0e9a191428fc833a5288e3a1c8906a462835a300918e76f92cd07fc68a877404f4749b39012e6ba013823900dc04a00d8be608e404f1108f95012c6a21c780360138abe2b18eda34b8ac23b090169a38bbe4128d7a3ff870a11a86f21e7901a0e583bd010c42613286d100dc04240683be3b08eda41291c20138d2e2b18e4e68790163b584a600d851e1bc844a01a4037010804e687901600d804a40681fe010901a010804e41689269a680363b083be15187010e5c4ee01a40431a880420e5961a9a6902a57583be127861627a800226d95a1127e69a5758abe01392f653486a25948cc61d8a6429a38a36582950657c979e54c43973b38eda3b08ed60e5804e2b0a68e12790723cb449f1a8961e47495e1010c6a20138ed63b68ece3b0856a0e5a4063f0a43e99080429a38735010cece3b68ec23b58396013a4069908036010a43e057a69a00786a22af91d258394d6576950a58f8c962b380fa2269e6a54d8a6a12792811cdc036010815e1a88abe57d95ea57794ee52e8f6a2b38ab115ac736013964a58ea4065828ace3b08ece1a88fc25948dca0138abe00d804290fa642534815e5418c9a03e9e8e458916e9ef93ca4f4a436484856a35c47371a88e6a1c7e68e18547072d29e851c0c04a4309f091b4c01e11d46cb29b80011a8c886013465727b83bd188e1ea881881a81646173b58eda3b38ec2185461f84c919685345ef3a3913e11981f246b835a442818117ac4ce08aa6e1179ca3294c44ff13d84fe21944eb28984ea1f645d73238c8270945cf0099edd121c48680f45c7205a0f516dc82a88145a37bd930e1b445830cc84224d088269af429f0a7917a5da92625e843af6b683ae20887f6817429f3ed829e7248c9a72d4577399923299944e32c98b2e34444c73738d4912bcbf26cd44a73b08fad121c82e80a446b01387ba8828ffd0cece0e442913ea2da55a0ce9189049ccb604944373229c49101c4063218d05)) (q (ReplayFast.packedGroup 6 0x5cf833a5ce40d70d589fe08c8726046934e920a8124d792fe4d5944226a8ff638888b621384821a791da13b80d6376938e09a911d13bca4a00784eea268a4a24f900a852469f0d589fe08c87260469356510837a26a88b624491d61d089721a792da0c794ca95c8f6e5cf4973a2696791d0c35608c872626a837a22d891247689e65ce47270d591d6120874e1d487421ee97aaa4583ca1c994c91d0c7521d387420d591d625c97aa5af8e0e24c89a125cc74e0d591d60de8232a26a5425e29a225cf43572798356270823222d837a00789aa405807a1d489810d5c9c208c88b60de89fe213801e26a89e61ee807a1d4879e3a388860f2906a40886ca3e08d321f892be0c5937211b811a244934e4d59bf26ff94420d592da25c9735270c01e270875227349c327989c200789c670389d747489cf1ee8079271c23222d837a26a8911270c84e2798232007a89a1e78e8e5288886418a9061ae89263c587e62a38d0e070a2ea87f88168c6498324491d27034973133986108cc01e08c898222c89c225c982e38389a31e7a559260c98227582f1260c23200789c2268991227a9afe26a89c62799ae2244837a5e49ac525cc23200789a264489ea6bf89aa0e989ce25c89d60bc89c61de8981275e89a27049cf5e489c1271c01e08c89ea6bf875219549c308c801e27a9afe6d287ba47482f1268c23200789ea6bfa6060bc91f226849bf46a9189268d1d26d249832799ae108cc9e627a898208c9b0647383db1ee82f108cc98227a89c260689be26884220ce82f20f29afa08c901e27c83da0de97926b0423327a898232182326bd49c344f89ea26f89a210889820da97926b08a025e288860bc9af632183da0f29af908cc9ea2608c6632a8c9e32d9aee6bc96f63818bba42b8bca04d82322bb8051268d1f226849bf67c89831ee8981268c01e64489ea63f91da47582f26468e8e12e9016a2d9032640990604b9909266c5bea23825a7de498347682f125fe1da7c9866e87f49730078ce26bf41f703597ca9b4807a03597ca4d1988247c91d663140d7035a68e62040d797d841e0bc8a4a22d81f601e801e0df8f0e25c893e1fd986694889ae035497307d807a101c79e0df41f797d841e47598c60f298ba4078e8e27f837a28c90721e7986646b842219583da03d840607d97e125ac9ba26d9bbd198c6629bd45eb19885e9226c66222648a319888a1230c66223049531989ebd225c6627c243bf22583bd251c6624e0492f198a6890a8c6620a8492719892cd247c662486486321883bd1d7c6621d747c71f183bd103c6621034917198892d233e7d60ef41a319881a11d2c6621d248c7198a515158c6621584847198a815142c662142418319881811f3c662623478b3a783bd1b3c6625cc46c3198a4bd1aec66290546b3198a57d1abc66269a46971989279197c66286c463b198a4b5177c6629264547198a4a914bd0060ef44931b383bd0f8c6ba0ef43df19885450d0c6b20ef43371b083bd092c6ae0ef423f1a583bd08bc78a0ef4227198865d085d0260ef42130898b3104cc3422708d7101ee68e01e9c5a2399c0a26b82f101ec002195a5f601e412b46a810101edc5a01e891e000407b01e99a63a99c5a10789e670289f619882f222d807a66991f22919cd624f852e4afa8d292585dd01ec41e01e98c204a89e60bc9c5a7029e4255688c501ec12a01e9cc6107837a71682f20849cb608597a21338396735912e279a8029ee9c0a72491b68f58db6385931204c831e3e39e9a733421771682f222d89aa0de874e085421371682f222d89aa0de8212085c9122799c09084dc5a1cf874e0f797a205284ce08fa81d01ec41e0de9c5a27f807a5e8874e0838492920934e04682f104adc5a00089b2245411b26e940101ec41e04a9c5a72d82f222d89ba0469cce349837a39996420e5800273589e644b8dca43d9c0a8f587b609290e64c4931a18e8e1e46893063e39202350831a2118b1a2c5807a3be93e104acc26107837a3999c5a59096462f5839673588ce44b88e670289b200082f21f3a3d609290e6080821208593124c69e5618e8e1e38a91a23e3947a04a9cce37290f63528d4248094820ca83362b5a42904ac4ce08b813204aa7ca11583e234382e5247c9ba0bc49172399c09244c9fa3a689d1239d426235cf0e1fd48c773383ca73548bb8c6a0a2210a1fd22bc01622b866a1999d3922bdd7219c9d3117ae81617a48a78168d3e87e489b7a58899227c89e1a1866a764489f2279d95228cfd21d8a6e9227c67a787489b1d8902d17ae5ba11f454b152a1ca8798802873459319d859100dc03617a44eb00d84e9225c0369dd424700d8245090c036090416f00d816d21ac0363d9438f00d838d218c0363e6485700d8f051f1c0361f144bb00d84b9212c03654e483f00d9295209c03637c482300d8911202c0366d6422700d8225048c036048434f00d834d1fdc03623547db00da8ed04cc03604c47d300da5511efc0362ea411b) (ReplayFast.packedGroup 6 0x70b820e653483f7058c76706468b766867a788466b22d922918bcf0e0df446f7aa9eae19a9ea50ebc3ae6b6436318b81da1a1868a74c40d7035967a9a396621ee91d207d40d7204a68e598913e03591ea595433b0308051031cd323688da60f8a52e1b385ca20f836293f9e9e3c5846e369801e34a81569468e4234c833a9e787720318c2111bce4611b483f42a8f5e20f436393f8e467a78479055c3620558d2a30581410d8cea2055c362022946a05543633648da22e88da614891b5055de9e39181561958479055cd323688d9202781562e8a15e3c283de218415734d8d2a02783627a78e4605583e6211865611d48b722d867a25d48bb19c9cf51ebc9c6875868a22e462f1eb81d915ae7b211e8e46068438b0e2862e15a89aa19ba2ee1ffa2f926ac38a26a9f95275c45e31b49cf25b868a7f749c72b6867a22e49c3270867619ea065270e08a1a2a05526fca2219b86868ad49ab0e283821ff9f8d266ca2219a9f5123bdf5a23b9fa522ecada7d386727c747af73f867e73d44ff7c19ede2059ee90f5c3d613f472f8ae872e8c044c347b84c219e86727cb439b2e793ee0e68b2a1eb4887783867278c463309b867e18c488389488ba199a2dd18cc63277e43134618dba2208311187c446221861d261c1ea26048b722d9f910c5c3161fc498384ea19619ca105254c09e97a40df3658d9e037413f04f896d07fd39207f867a25449778739f461a2a2a925ccf0e060496f7a99ea219c9ead254c6727ca49133f991ae3c3a905241d0c205a48ef19a9f7d22ddf4619c9f1507fc1fe7d6404701180324b548b37a78951221c8861a1867e19aa0ea7a79ee1221e12619e86727b99e9e83b486b4298869219d3c66e6802e215e7b2231484f7a788ad204c79e46b406f19d806d200e68e385405f1ff805d1f6c07e9f740d302580d11d7d0de1b146b744292f10c6c8b60c641a739d8d9215b885e4058a1a069801e10c9795188c0fa23e8cb916fc48a0108092132901639f8d9e90989461dd426f2a49df9032cbba032424f2d28b5678a86727814007093800616f826e76c425f093800a09b825e76c40bb02e86b5093c62209347433f7817e19445bf09785be001425f16f825d1cadbc26ee87de64d47273108fed1aac6aa18e8e4d174c8b20f5c3d61e1845e1c985d21c983d61e1845e84447270f58786117882e1fea175174c80283c40cb03285d205740cb03080c91afc7da8a6469f1cd91b518de12a205a14109bc26e0989d95188c26a266424fa23827e09345c718885c6825881682945c72048a9d14dc5362a1a051170cd9226f44ff86385c685a44ef261a1c510dc436894a212206a06910dc4368ce881283844d3841a172205a1b510dc816210a0b1049c37a04985c10dec37a5d48ca601e437b3288c9e5d541270de8396330812670e43970cb84365d5437b01e9c36330832d0bbc01e0cb80d60bb8cb632196950cbc32e7118c8e5d4432f32d8c865d242ef0cb8c8e0bb4323007837a0e5832231c832d0e5e72a3219c2d0dec07a9ca9c390d5c01e17b80d60d5807a65d8c7a665435700783560cb8c7e65c435732a8c8665a433b1af87ce46d432f00799920359c450c8c01e66180d670d42ef007969e0359751046c14e046415343889d9053c42604aca4647a88564709022134411b035801e04691da47499a9046c0d6007807a47599ad035e5f604680d647687ba107411b97d812a053811a035823200798420ed955a6e5801e1958a9a1d4807904ac14e046842227e80d600789aa383812a054971aa26807a1d989a222188b22a29b89054c396053412b04a814f053801e275414f00780d697d9ba1046c01e279811a035a5f66d5411b47680d61bf91d627980d6a26a77a6d740d7035865503dc4ce05382fe0b940d7279811a035835608c88b60de89fe26a913e3a3978a40c90720f2839605487b6108891208880f61d4928a4a3929207d932a510945e7a28dda4e1955a447832225b897613fa3d6219832e72f963602d863638c8d8244c91fa30f92c69844153035811a0e5913e5e283ca3a3907240c835608c88b627f8a5a3708e5247681f66fd92da431833249b92725108e369378f8e4d593fe313a5de0bb9a3a6f58aca67d8c662bc411b1ee811a26a8356475823227f8e223878ff64a187524a2932a2798906704411b0ce89aa0d591d608c837a27f8a4a13b811a2798152080a8124a2928e4a4a4824ca945e7a2934e5008752a299c121ed842225da3d638c912a360904246d41530d591da03589aa0d591d608c88b60de9cca7048912088873e1d7928e920815251793f676fa3d672e8d7623b44ef4758a4a37491daa2989e631e9316704433b0d591d608c837a41c91da46d872a44a99b6704411b0d591d64769c95035c9aa0d591d608c88b60de89fe1c989120468ff64d3935e388a4824bfa81208080d6476a89e50589e60ce913e3a3978a41f433b7049bda3349bf9035c0d60d582321c9837a26a88b624491d647689e6)))) (q (q (q (ReplayFast.packedGroup 6 0xa149bc228b9b79016c05a14b406f1cd88721ff403700791ae3c3a5b200d9962109a6b62c784be11d8e4e0d4818a0d2824298e403700791ae3c3800296c9b0600d91b61f18736016c9b6a289bc100dc01e71791ae3c390323f8873646f89f200d806e0d7403700791ae3c38fe21cd91be27c90327178036016806f1579072a2940370078f0e96c9c6243a846a00d9c56449813a0c787462a58c6632a9c2a03d8e0a033403f0078989009c002007e5f619591aa007946a00c802601b8f723a89b9a35a808a3c58d6e46d8e8e9228db61cd803e47d406f9b1852225e91bd009c01e1959b9a46a946a00c9e9e00984d208c838a9b191be97d85dd00fd19a100402700f879200785f20d084d208ca5f67a79b9a51a8f1646a803221287f61f886f60e08f7246d914e1cd86ca466802500fc01e9648341007c656046886a97d81ce054803e05c811a279810204991b646f857e46a84d208c893e04a801e2f58c1a4088bfe04d814a1488e4e005806e1e9414b13b8f81007d1b6007830904ac14a13386f61c687220b8816607c8181049c01e452915245386ca24f812634784ce20041274548db6527919a1448735046d1aa073817200f815208c812a36b914a454914e1e686ca24f811a27987e610d801e3a9832241ca6b2049412b46d815246f816e41c812905bd01605b887a25e846104ac9e604a821e00f811a07391b646f91aa05c84d208c86f61c8828610d88821f987aa13b86ba4dc84e625f428700785ee03d832d087c1ce054891a04041cf0548a7a087417300f815213482320078466114845e27989ea04a834a0fb852246a816e04085361e4805a05c81ce1739d1e3ac41cf08c81ce19d84fd073c4d20d68231040c15297d810104ac15227a83ba00fc4d2528865600f8466275403f054901e29e86563a394a244f84d208c89e646a83120f583fe21e87aa43584ee04093729288eb200f8286073812a1398a8e0d5897d0ffc3d619591aa528913e13482320ff85c61b284564dc87ca17043d7054901e19589e60c491aa52884d208c86ba1f583d50c4ce8e3f8901ea2d901605ba29a43541cf3ef81ce0c444631f987e23af8ed21af415319584d2054851e08c846611891aa12145371348c6d147c23233a853646a851d14dc4d205489d5147c28614d84e620c851d054c9e615291aa08ca5f605485d1152d1aa134823297d85fe1e1854a164845e83d45ff2798151164c2321e18466164415399581521f9433b02081860ce410324d810224e454317f8541134c4d219545239b190d646f44d346a94261aa8da69e7870e46f440ba209b3102ac0aa1c043cb11f92e611d43af81ba08e19ca0d10e5d0c2217435b18da0e90aee2463e7410346a810105cc39613441031c5a5b627994a219583ae05c871627a810238382329b583ca44f8e8e462835a060a5ca1488f3e0ae86ca0ff84ee0c48eb244193722dd82861e7880e139825e1d288a653243cb05c83ae04083ea0f243af38386b505cd9ba38386061c58102a2f869a44e840a8e981720eb46071a68e0e040a8be66e913a117840b08c840a181878627987e51c5c932383913e1c547071c19e828e48b528e647071c19e7e2d5a3951c1cb4e1c1467f9d19d1e749867e74a47ff44491221b1446f11b9fee19e9ffd1e8c8ee2828a291a1c7a21ff868619ea1251ffda0a85347a36329ee51a0ce4626581a116dc842827453714d883220ba05914dc5b6829451b02294690f5c3d617144e71a084e5008d0da008406f146806e14d439713f82767769dce2059df10cbc3960cb80790d7c4ce0d74537740881674243d711885350ebc3d608c43831e883810bcc3ae0bc47a31e89f8e1ff9f951e8c8322069f85139c84213946831a086662109ec5171c28617187a2205881a147482710b8bce3e5480f1e78eb20ba47df1cd82bb0ae91b51ebcf0e2128736276479f3a3872240745d7402927d141c4c241e81fd135e2c619d9fad12ee556a41444b1eb8ad9106c41a7809e122039dfd106c41a793883a791441b201881679e42ef9e98e4d04bc5d67128cb270640e304b975a03887ba01640e35c4a64203580e21ee975504bc4065d483c2532901e27c8e8e5c4812e5d5a9165c9881247c90725a282ee14143cb3838e8e44f879e11289a241a918a24c85220d6933a36c83123e0412f3a390321019752405a8b612e97465d2812e5d043c344f88260f2435f1359759088c02a0d789c5038c01e0df90ea3c383c20c7848a5a287de088947a49b939685b8cfa3d8908e3da80e25d0a40637e87625d188b6106972679096f522dc1ae11188b62fb8da240e422392082211f7c01e11f81463a0823a06b8c1a5d08c665328aaa5d143c30df8f0e43a88da0dc8de60f0926e484a482524a16e3da974237ea75a5a2822308887f65c944d712f84d65a287de5d449df4568059271c47e11ca62a1c049bf089822d266c9be26649ab28ca73d1cac9b626e872925dca2691e487f21e887e1ce48b795e93725034863) (ReplayFast.packedGroup 6 0x4c01e00449e7007a7850ebc01e0eb45070078505241c01e241446f007846d1a1c01e1a143cb00783c9088c01e088413f007813d130c01e13047a300787a1056c01e056441b0078419270c01e270426f007826d18cc01e18c4363007836119ac01e19a472f007872d072c01e072499b00789990bbc01e0bb42f300782f1135c01e135456b007856926ac01e26a478f007878d07fc01e07f45af00785ad006c01e00649db0078e2517ac01e17a49130078911254c01e25448b300788b122bc01e22b42a700782a51a8c01e1a8446b0078469179c01e17944eb00784e9225c01e22549d7007a5210efc01e0ef465b0078659112c01e112443b00784391dbc01e1db41db00781d916ac01e16a49cf00791e10a8c01e0a849c7007939d222c01e22241df00781dd26dc01e7bd48230078821269c01ea3f49a3007a335265c01e44d498b007958d08ac01e08a46af00786ad05ac01e05a4987007a4691c7c01e1c749830079f3525fc01e870497b0079d0525cc01e7e9496f007a27124ec01e88d49370079fad24cc01e89e491b00791ad23bc01e89948d7007a379233c01e7e748c3007a01122ec01e8d048b70079e69229c01e8ad4883007a2fd21ec01e8cb4873007a19121ac01e8dc484f007a269210c01e8db4833007a015206c01e8dd4817007a381204c01e79d480f007a38d201c01e8e148030079fa91ffc01e80747f7007a34d1f9c01e86747e3007a2751f5c01e88347ab007a0651e9c01e88e479f007a1d11e1c01e7c6474b007a22d1d1c01e83e471b0079e011c5c01e886470f0079ed51c0c01e82246cb007a0d51b0c01e83146bf007a0411adc01e7e246ab007a09d1a7c01e75c469b0079d8119fc01e8d9467b0079fb9195c01e77146470079e4518dc01e832461f0079ce511dc01e11d447b007847911fc01e11f461b0079d11185c01e79946070079e7117fc01e8c145ef007a389177c01e8d245d3007a30d173c01e79e45c7007a23d170c01e87c45b7007a301168c01e89b45930079fa1160c01e767455f0079ef1152c01e88c45370079e6d148c01e833451f0079fe5144c01e89744ff007a11d13bc01e89844e70079e15134c01e81e44cf0079de112fc01e8d144b70079f6d12cc01e78e44a7007a005121c01e80644730079fe1119c01e80344630079ead117c01e26944570079ff1114c01e84c4437007a255100c01e8af43ff007a2c50fbc01e8aa43d70079e250eec01e76d439b007a0090e2c01e7f443830079f910d7c01e794435b02594690d5c9b600943530f68a0e6ba434b007a37e8b686728934343007896e04f867a00789cd0cec01e865432f306832330380f50c4c76207d85667129c2612d861a657430b00786162d78a6216d4017007801610e867a22e43030078a1a9cf8da28ec42ff0078c160bf816a22b861e4dc42ff00790021eb91ad0b2c01e204429f40087ad000c01e00091ce6ee89b66bf428700785a104ac12a1564243007883612c42330078426233421f3bb858e963421310ca57a1a741eb99081f5079c3b204141d70268945041e56a4b192223f780b604381063208cb23f341cf30a8ead05cc94e933416f2d38bde7c4a8c9059c0be3ee415307d88e20f6414b007885e000413b0078d0a00041370078d5e000412b914837e73c8971049c8d60df411b96b89963ac408b00786b2022836205a88d6068408b3c3808a046812301aa905046c01e1ac8c0e116867d034e1fe201a2e9022c0d21ac8089034cfea95088c101ac52e400803e0348fea01a811a391852e400803e9ed809a02080ce9a38ffa49f812210181623efa8e1048c01e0468e4614b900200fa7b6026844e0338ffa04981621918121049c01e9ae812395591ad00fcfea14b80d203382ce7a7803d046e57a00780ce04682ce14b8fea213411b00780d211c80923f9920e033900214b8fe23fe894639f8c49034c01e03390029a38fe614b8fe23fa8ffa3ae82ca1118046483a57a3e593ee0348122049811a312412700782ca22b927e368833a2e88fbe96c91ad048c01e0b28eba347811b46b840696c40d33688fe203481563d340cf3f980ce03dce821119489037c29a0af80dd033c01e4008fe614b8fe23fa8ffa3ae80f635186c204689860078ffa14b90023f98fe203d8d463ae86c20468fea26287920078ffa14b90023f98fe203d8d463ae86c2046812610a844e048839a07981d60338ec695c8ad20c041270078ffa14b90023f98fe203d8d463ae86c204682fe3eaa579046c01e3fa844604681ea0b188ae95e411b3f98fea129a57a007a86903dde9e0079002000801e3f98eba3fe8fea14b81363f88ed204680f600592fa26040f73ae8ed23fe8fe214b8fe63fa813603d811b040811a0eaa491040c102079829d046c406449837d040c1c2084829d03dc01e19c84a61118981033c13694a408b116803d01bc832354405b007a19900dc01e717803662191ae43a8f0e000a5b26c1814e658805a1cd806e46f9c5627c8582)) (q (ReplayFast.packedGroup 6 0x271861a230848639c8b5200787622788ba22938a0e2c4a64213281f6208849619785e51ddc2661d38256004901624b80261e58cfe99085be00794068b380fa28e88c22b38905016c4ce0168b5221c44b712c877617f427f1008b52229427b09e827e16d827612d427f09f8272164427b12c853609e8581254de9600948477a480251c0c0267a5853240583969d5453342f90c200444771218b5223043fb1c281690f2c3ca11d87020fe42e30b888450f2c3ca1b4847e021842a14c43cb0f2816a26c89520b849b305a80d637789531c48559211cdde03543cb11f8f1e9d489529908f2281d83c91c0c43210b847e2118895114c4521168701163cf36163a5d125ac3ba147858a11c403f507803ea4147772d48881033cf12307941e033a9050d5c8122068b5220141df139884e2d4896d004cb9e004801d041c96a0f640e390887d9035c1de038a91603540e345680e204181df07782ca03841df0b280d607789de41d87760d583d9077c1de0b280d5077c1de29040e303886611decb22007475337e801d077c7ba45f40e39b487ba0358a3e28c80e207796a2107973a79083d9077d1d203541277a4801d035c0d628f866229d40d75c88126127973e5c88a7699080d6291837e5c3893ea3481dd049ca7699080d629188ca1ee8a661d481265cf89b21dea6d25a941270498a7729e8a761dd97a929ec02629d97aa29189b2950973d29dd7a64768a4529cd00a5fb4a6f1c486fa05a4a3b28e80fa2404a6710197a90c4e68e0c4496b9a38969218e68e21849df9a389dd038e68e03845679a38565298e68e48b45639a38561252e68e25245d79a385d524fe68e24f4a5f9a39c2d296e68e6bc4a539a3994d293e68e70e4a4b9a39c35291e68e5d64a439a3972528ee68e5d14a2b9a39c4d288e68e7104a1f9a39af5283e68e7124a0b9a39bb127be68e65449eb9a39b69275e68e6ed49079a39879240e68e61c48ff9a39bc123ae68e6d448b39a39bad21be68e613483f9a39961208e68e65747df9a3991d1ede68e655479b9a399351cae68e63f46939a397b5199e68e71846339a39c51179e68e6ef426f09b86321c686660f5415734a8156946457b2418995013c04e0f6446f2e7801d04bce7a00740f31d8801f1ee80f200799769b4846d007c0f204b87ba6f5801e11b84069909c9607d92824a3945e97d841e77283d904bc01e04985e503cc69203ca6d2007857a007812e1018d8d077c9ae077457b47680f104be5f6007812e1a480f210191d26e0412f00791da00789fe04b80f2990840647498965dca8ce0df9c8e43a8e926c7412f007812e1a480f29908406474989504bc01e179801e1d98406049857a04b4693476801d15ed1d2007446f179801d04bdbda0ed9b1d007c01e03ac7ba000401f101a68e9b4994a990986e0079c1604b80ea11b974220f836a2ec820e8888d9a1e68c5111be68e990986e0079c169b4994a70a836aa338e6d04be68e1e59c260079c169b4994a90f974215e837e3c3875a41c884a6ea91b61f189f21088dae06f8756244886e318401f1a4a68e9b4994a990986e4ee97424059c260da80ea04b820e1019c2a3798c161d59022400873646f91b6240a22227c90325138e36007909e45b8d4e0c7856a1bd872211b401f06b801e07e46630df8f0e21245e703c91d60008026041877626ca89a6f640f303c81066f443fb1dd800103ce68e708802626b9b1503ac0f203a9c8503ce68e0fe9c7e990988a70680f265a836a4749c8240588227199b0ea109c7903ce68e0fe9c7e70680f216f85e503ce68e0fe9c7e70680f23579c86179d1d272043fb6c3a68e70683fa6f28e6a26b802503ac0ea1019c7d03ace6a03a43fb39a81050dec37223f435316d84b22d388810c5c4320c542138a6a281067c4de23a412b1378129041e54200040eba26800100dc8a6041884d000c0ea40890021cd91b6000888a35b40030b280ea00d82fe246919e17980ea00d82fe06784267a7a68e0b280ea305891a00d82fe1ac802611f872a00089b20d4400303a803600082fd067c19e03a8c1624680360bf86b24418eb24dc89e5067c0ea0b280360bf891a34a8d328e8403703a902240087dd000e68e0b280ea3059b9a00988b211e842600d872a00083d903ac2ca03a819e01e91d200982126d289ae1279c0d084c0ea067807a474802619889b2703419f0b280ea47591da009819e0f689ae1279c11067c66226c9c1103ae68e08482ca2468f0e009a5b227a91ce70e83da06789ee12787c66ef80ea97b84260fe841e9f089d6393837a1eda7228c940eb9a382120b289ea47380260f689ee127a5f603a49eb9a389e9084c14e0b282122468f0e060a68e6569c5e127a5f66ee9b727909afd084e68e0b29c5e01ea79e9a3891a3c3821200087c5281ce4a11e419f9a3891a3c389ee14b873646f87c696c8a02290842624f819e2c74a03127a5f627de68e03a49ef9a3866225a49eb0b28035022c43211e808a509401f1d5a485) (ReplayFast.packedGroup 6 0x23835507fc1fe17585f2175857e03581be06c826e213851e25b84ee3ba86fa1b786f230287e210d88ee4da937a3ca8fde94094321948f86253896645a8512151893109bc5d615f80b609b848617786fa201a56a4b192224dd9b9a148426f02d85d615f80d606f940a24392c622e92224dd9b9a1b041ff09582b6230848612b851d071c01a01c8056000825a03581fe09b80120b781c613f825a0b589d9071c0020358056071801109bc01a09680d609b813b0008f1617e82b209c813909bc00208ac5fa086c02615b88a107fc0021e490f9073c0d609686de23041c70b78059036c0d609686de121407301c800102fcb4e97e81cd01cc5ca964401b01c80da006805600086ce0bb407316080da0f5817a006805622d800203585d606f857e17e85ca17c8606139835e3cd80720ee86fa1bc88121858fde21685524aea5364db865225381c60a9407300080da00685d617e860617284e63cd805622d8eea17c835e15f858203581be0f5817a13e8ab601ca48e02f92ba4b0a4ee4db94124c98ae607f88121bd8616216821a19182a6250830617386b2195421b34e805622d9b9a195926a0c9832a173890a456919d07fd36e94d84fa01588b62ad8fde1d093de25387c219181c76e68546195926a17340db01588b6160807218780021b78fea0ee80da14286e21b5881213981c603585d6098857e17e860e14d871a0d78efa979882e20a87fa17386560468645071c0021b783ba0368fea1b584e602f86e2204850a2f5858205d805622d807209581fe14d8c2a08681c648f41ff08a8001036c002015801209b857e18180023fa86d61b884e62048f3607f92ca4fc86a203687ae17342ef08a801109bc5d608ac2de13341ff1b7a2a20ee414b14d81da20c41370ce826a0e240570008f1204d8196015826e0c4814aa418ea200688260bb802a2bd822a0d3801e0b784da07f42ef0bb949907fc9962d581fd052cc1205280550c4c3120008342000819652880d609b81363c48ea20bf801a04f87ce10381da1418b7e91f43431be94590c4c002065826e01581363c483122be83de0bf431326a94a234a8f121cf87ce1aea906558a57a107831610584263a883da27d898a3fda83509bcf1200086da212426709b82e5015c1363c480569468b0a2bf802e02888560bf425310d867626041e71ea879e079897d015c19604d8f120008b3a2118c122dfa9065fb8ad205081fe3f9843a006802a00b805639382661e1831203585d6096857e0d087461ba849a25f825250280b633392c6a2e92220e9810d0c4c0020b78745099e9063f980025fb843a3938b3a09982ee00097ee07f801a3bba9063f9891e130830a1ba898214180e50c2cc4a09ec43e2464267006867600982ee27880d6096a69611541db09a825a16441971c0800104dd3ee3078f1200081220e58025000c00204d8c1e3c48122254838504dc026000819604d862e075413704d8195075c1f200f419707680123bf80d60008266009a64215b8e8239d84463648dfa95e801e911a90606581d63cf93c21d38311099c0d616b80020098186405879616f892e09441db035800209e835209984b6220801e07680020d485fe17084b216a8c1a01aa9063c385d20c292d60248f5a1aa430b0008c1a01aa9063c385d20d485fe035818e06189c611691621aa830a3df43533068efe42e812109ede9e00041db33f8025075c0d606585ae00085b60d484b232b81d603e901607da64201e41971d58cb216d4003000816a0f381969a08196007800209e87a212d81da2d483a9065c3ce0ac819509ec3ce065827a0accd02009427b0f38002065827a0ac868509ec3ce0b8827a39c802509ec19600083ce42e816a3c584a21368279128c00205aa592000816a18088090f3c00205a8ea206580020f382ee00743cf1cb83520768b4e0eac58219b83d5076c8ce19b88a504ec40e3f240030658fea000813a0ea80120ba8f12066a9062318c06286815607643ab04e8fea065802633d82f718ba90504ec002065813a0ba871243242ef3f5802509ee90609cccf6009400306580020bd826f1378025000c1963bf8fea42ea90633d8001065c0d609e89ce09b82720bb8bfe0658fea06683a9065c0d6273826e09c82ee09e8bfe0098cc605a86863938196126825200a94690bbc0d609b8272273827a0bb816a3fa819a0f383ab28682250bbc0d609b82ee09cc69e09c89790bbcf1603582ee0ea80263a8837e245843f10184b90eac26e09e90ba1e8802633f801e94784b62d4827223342ef0358f162738fea06687b2089870a00987960bb843e49d83dd09bc9ce09e84b2187858219b83d63fa819a08984a22ff8a19099c0120ea8266306861e01a865ea418a823c5826d0eac74e0958012099802622d90161e58cfe16f892e007a2ce27183ba0ea88622988ace0838a21099c7561dd802609985e61d8801e03e81e9179c25624b8946990809207d848a03ea2ce125e40600742671dd802609987561d38012))) (q (q (ReplayFast.packedGroup 6 0xdc1960038efe0bf8121009c196006800e0158002009801201b813a3bf8062175857e18385e20488bd604f803620a88421688efa02da36a46ea8f100dc06204f882a0ec80360188efa2d3859501bc056009800e01b813a01d808e2d38846007408f1a6883218d818602492d6303a74501dc0d6080826a04d845a18d405f3bf8196075800d009c196006800e01580020b38c1a0d480461ae81223c3802621a805e01bc6c21168871017c8d6175857ea3e929e4aaa5a2499940a21385da15888ba1fa805e21e4027015800e00680020b38c1a0d485d615f81960488f0e01b8fde3b886ba0118062009807601985ee3ca808ea3d92b24fc877d023c9a21fb89761ab407700380020658c1a0488f0e0b38b3a0df8161009c00e0d48056009801e2d485221168059009c00e000819630681223c382ce01c86ca00380020d481960b380721488f2a2ad8c1a0488ee2175857e01884f2009867a1ba84d250292ba4a8936e4f7852a43c8075009c056003819600082ce01c8c1a0488f0e0d486be14880269018dfa132907a4588ba222aa46d01ccc1a011892e116809201489460648146312406f229827e0ff8452019c0baa3e401b1e980561d2871a0038002065801a004893a0b38c1a3ca85d6048857e3c385c61d1845a7ef87a9006c01a0d48549006cefe019801a11c829a1ba85d615f860e1d1871611681e5006c26a07580d5003c056006806e065807202c800e11c825a05d80be03680122658efe023897e06084c2059857e086408f01b8056003874a00680be03689962d3801e0048002023a4ad036c00e01b80be01c801a02c847209680d6036800102fc07200680b201b800e11c825a03980d5003c196015800200380be046810a086801104fc4be22e87f648d84ed046c0021e480bf04680be0038fea02c8072006805601b873200080d617581ce09d825a1b586da1b88efa052851e186839a11987fe189864e14292ba2ff92a214a87fa3938682129411b00380b201c801a015800204680d617581ce09681be18385da147890e121411b00380e700080e6042c2de3fa82a1039c0b209940bf0038fea02c8072006805601b8732000857e162850e17586d61b8815a25a884e1f8850a05d8bd609c80be168400f01c867602c819601b801a000813e005825a03580e615f85ba16c858a1db83ee09486ee1698f4a92ba3fa224800e3819146009841239d40e701c801a02c806e04f825a035867601588a63be8732000816e26580db0b789b502cc072006805601b873200086de1ba8a6e1bc84c211280b20ad80d617581be15f80da19d8252229890e95a8efa1db92ba18392a219a88f614a84d620a87fa270810a26240db15f81b286f87321d2879e25f8ab63f780b63cea56a4aea53650486520be894e25987d603693de43387ed036cef293385c502cc06e00086de01c81960068056004899609d80da0354073000807211886ea00080721188056233806e1e18efa006898202c89722d486fa200907a03940b3006806e1e1898216280b6000807211886de01588ce3be873229b88023ce85564ae92c64a8922214a86f202c85d6183838223d882a1fe89361c386b6042e47a96b40b309582b60428b4e164407301588ce01b87863be81960068732000820201c825607685d615f80b20078b5225c8efe169860e2608382046a5e620086e2060c2fe060411b3bf897a20b882a1fe89361c386b696b90de02b8a26046873a3f88f3e1b1411b04697ed02cc002065807209585d615f801a02c8056233806e1e18efa1cc8b3a0718efe178860e3ef89820e0810e2b78ae22f58d3a1ae8926200a5e620b912624d410f4da937a4dfa5a24ab9226153852a22f810d071c00201c8256175857e00680b201588ce01b87863be873225c81de14a81c64da937a4dfa5a250c9226502810e26086ee17688020e08f2a23c8f85071c002006805601b873206588ce1e1807209585d625c81c624d8f0e076820230280762f58d3aa41891e07241df000801a015806e1cc8196233878601c8256175897207189363c381da080929e4aba5a24de940a30280762608bd634e86eea4181cb3f98309071c57e3be81c614a929e968940a26085da14e8381071c57e20b838217689828a892ba4b2936e4fc807643d821d01cc0020358072035813b01581960008012036c79208640730b7855d01bc0560008532015800201b80da08a801101bc0021cf850201b868e4b89366006807226080b613d805623380662ad8f16175857e17e85f225c83821e3940a2d48f363ba8bd64ae92c64b2a9064db92224fc8fda01d810e4dd8f864f78e5a43b84c5036c06e0068056233813a25c8b520ac801d01bc002006807207186ce01b408f3818e76009406f015800200481fe077806e0ad847501bc05600080d617580fe03e81b206f85f2023886a036848617784021be86f20d58fde95a92ba94d865225381ca6e68546148806e17b408f01580022d4940a07388c24b288a61be934a) (ReplayFast.packedGroup 6 0x2240b303485b502bc40a29640ab1eb80a7003852d025cb3a2bf401f2da801d023cb7a007408b378813100ec03a0b2800e28040832cb906d00ec03a03a88e697d841e27f837e43a800e101a64207d807641a83da0ef8e927009e42734403b03a800e305998a020999e3968039020c076003906a0ef403b208803a650a64207d86fe0df90ea0f683320c6403b0b299ae0f680ea00e999e28b841e003a64230581f6662807b0dca84100eca2e003843234a82163e580ea9908c16198819e37a807621783be222a8a246c87721c984e200e821101dc00e1f140730078d02035406f0038c1501acce600740630189da20989db9018c26a09d9eb1017e0227ec825a7a0401705083c2005402f00383bd005c1429478dee005800e00f893e05583be455a67e22391bd005c0160e780e9005c91a050800e0ef80a600b801618fa57618a8572124871d00dc152159400700182ea035402f00383e1005c9922e081aa004c85e03a400f03a8062003805e0048fea089802e00ea64205780462264013005801200d8169019c41e07d88ca2368665017c0160048089005c00e01880162a0829630390223fa843216687bd005c00e005851a0bf403f99080e900dc51a0034017018800e02092d6004801622b8189005c00e02080624b5801603aa6427a5853d003c0ea00387ba2468f0e00d400f03a8012003816a3fa87ba0bd8012003816a0d881a2004800e00f8bfe0d88a1900fc012003816a01880d6097819a0228895005cf16048400f0d6886603a8016101800d005c0ea51a80a62458f161ee8279003c0120d680ea000889e1ee90021d8801e00380162668b52a0987a1003c0ea1d8885e946800d00dc32e04840173c48c12a41401303a806600f805e004803601a82fe15e8912005840699086ba97d8e4e0c5844224f82f1019c03e017801200d899601a82fe15e8912019840617580161988e4e1bc86f61b9844246d850636d8612a098b7e98280a901ac03e004805e0a1406700f80120178065018c12a03a405f246829e03a891a4028f161018ea224584b9015cc122b4401301586da18e900a2448bfe03a84062178011015c0ea101803e2468fea15a8f0e0a884429cb403f00f8c1a00f8c0e03d80e900fc03e29c859e2a0403f00d805e015900a0af81f201a850a00f80ce3c5806d015c0ea015805e0c8405703aa64201780620159e921a5405701a850a017803601b83867a5805501bc0020d28b9e0079e2e19c82b9018c0c6025a7b5017c0ea4308c1a18b812100dc05e018806e405803600780d632c8c6699080722ee80ca00080760c0810501dc6e21b78c5901cc036007805e0358cb2018806e405a64207d80fa319856e3209cca28388fa01c86da1984073018805e175803600782fe17e85f217d8002798868a2d28c1e796406f0188036007805e0358cb232b901601e406303a8c6615b8036007805e0358c82326a6423a084ca0188796069989a297997e729979e6f740639908c6615b8036007805e0358c9a32c8a4e72e81f666280fa145875a6f9405f00d8c66402805e01886de3fa806e01c846a0b986e226f86d61b6a686971830e1f48102037967101cc06e000805e402803600784de01c807a0f68c9226e8a4d01ccc9632a8a4a26e9b2901bc0623fa82be0b482a1018c06200d801e01b8efe3c480720af82d20a14073000807201d8b4e89286728b54077221800101cc24e000406f018805e4028036319a9061f381d63f9806e31682ae0a1406f04a81c1019c4de0a140631e4805e4028f16a418fe61f38036319a6ce07084de17a405f4ee80e9015e9061428921011cf0e246403703a8c667a44027333801d008c432117401b1c1846d004c43219694262678f0e1e0875d003db9a27940030038002015801a1a980123c581963068121006c00200686e200890b23bf8181008c002003801a1b8805600482ce42d8c1a0608f0e41c837e345401b000800e0158022004801a0658c1a9d38919008c00e006818e015800201785d615f860e178802222d871a204835e139807e3be86de0eea5e620a882e1fe865617386460248f0202ba5ae113839213a4023000805e17585e2183857e006800e01590be1b7835203581361168fea3bfa9062f5802609a847200887fd009c9a6210854a168881620c86363be824297940232309236147401b0038056000801a0658022204881a00980360b187e500dcefe3be8062175812215f860e1788bd630687f61f8881602d8b4e0438add009c056008881a2048196006800e000801220183560b38c1a16e801e04880723c383ae019880d008c196006800e015800200988b60f58efa3f7803600486060b38c1a3ca85d601186ba0488f0e173806e17685621b986ea0d7861691e83ba1fc817e19182a6214802101bc0260038002015801a00d80120658c1a0488f0e17382ce175857e1ae88b601f8efa139862601b83ba979841a21f86ad01bc00e011800201588b61bc894691e80921958a161fb8645)) (q (ReplayFast.packedGroup 6 0x28e3e15d8202082928a04289d22b383760cf400b00e8e66108848e258a78d001c002001809e00383e20aa800a0c38245002c03a007810e04ea29216d80228ba400700e801e043800e0f8813a16d8f1612480061508a6a8bd4003000800e004400300e801e04380f204e8e6600085b68c5a1fe0038ab63be84f201f800a8a4816a06b845a82888361f6929e4aa92ae94092664cd937a27289fa10889623368206477864a0dd8bb6274928a4a481164948ae20a38345002c01e00e810e04e85b60028a568c4400b00e801e043800e04ea1fe16d806a00e801e04e810e003824a7de8bda2f88fea87f807e13c8efa2ad9d7616d8e6610889ae0fe87da800929e4aa91de96f8376274928a38f895e46891a68ba93e60308f2643fa31a3c3875d000c01e043800e006823e0cd807a00281d200086f61b9806607b803203f8041000c01e043805e000407b00e80f20038d5a08f833601e86f61bb808227e8001020c01e04380f2120a022890a2ca8e4a27e082807e4b7858e161a39a8d58ff20fd80dd01ec06631680e60f98a05006c03a007810e1bc820204e8e6600689fa108848e8e49d8619f8cda4a28be22f68e3e258823e8b2401b007803a04386f20068842152867e27f807a14d86ea168858a02da66e149407b00e801e04380f21bc807a261401b007803a04386f200689ca4cc932e92ea50202087da295a391020c01e043878a007810e06d864208fa1d9006c01e00e810e03c8a56006407b4f683f6182829200a401b1bca242207883a20da3568e7a0da4f683ea252801901ac06a02c80e100ec0ea101803a41c8075012c01e2ec836a869403b03aa6d200380ea00ea71e39f8e8215686f61d4872201b80da020403b03a80c600e801e0298046023a5f699080761cd809640c802e1ca888a20f87de1a4807a1ed403b023a5f627a8a2a27b9e42287402f0078bb2043842230d8d869c9401f03a801e00380da03186621568e8201480d61c882e1007c14e03a807641c803a198807646c837e43a89f200f8106007812604880ee0da814a04ba56288893be386887604a401f00e803e041812203b836a00380ea37a8e7600b8086453801e012814a2eb812d00ec0ea00e80a202e403b04d803a04680c202b811d00ec03a02640af90c80f6031408301482e100ec0f600e80ea003808100ec0ea27e80f60e980c600e800e90c80fa0c79a5a23880ad014c0c603280ce1b4847e0f2842e10a805103ec0c603e408303680c602040f703a80a310180a29b480c204740a304e800e0308092101a64204483b603d409b04d803e04c84060308111022c0a2022406f022806e02640af01b80ad052c06e21841470a28089050c06e8a6413f01b863d04ec7660224137476808904cc06e628412f01b8a5d04ac06e296412701b8769048c06e294411f01b998d046c06e661411301b98a9043cca6022410701b890103dc06e6cc40ef03a808a32c8c6604940df15b80dd028d076043409b41d80f5000e47a00040931278001023c8e60004083673800101cc94e284406b2638001015c0de03c404335f817e05e9eb500cdfea0969f3900ae7b2000401301b801e004801e03a8f120418e75009cdea37d80dd007cf1200f808203a806a007808e0248026010809a015802a00c884a03b83a201c8db9026cf12222809735b8075009c08203a806a02480264fb8bd208e40933c48d2a4fb8d2a2d08091020c08203a408700b906601d40830058f1230480860258b0637a822203180a211e8e4a01d8a6e42980f6020802d021c09a021401701b8015043c406043405f0fc814a0178956074410f1f295a9018ca2e000405f018805d041c0961d44023008895a00040f33a080e902fc0c603a40370318035000c0ea101800203080ea02fa6d265140bf000a5f6a4680ea02f9aea03c837e01c91b643a906a3a4802e70140f319880e9000e5f623a87ba02f837223f80ea000875239f80f29d68e7603188b21e68c66009866201d8a0a46ca3bd000c0023da837e01b807643a88b241c906a282802e04489d5040c0c63a040fb036847d00dc75200d40c31ee80c102fc03e02f40c3474800102fc08a03a886e10191d261a40933918479022c7ba000408707e8b0501cd1b201d405302180be01440671de8c5d00ecdbe378803701c8e85000c0ea07a8002043803a10984ca12280429d68a369d8823a0c781ae367875231984aa03e82020a086224929cd23e39e9a3069cb9000c0ea0008a4e00e848a0c7a64207d84ca0f6810e01980fa9d8823a199803618c808a36183c5019c75239f400300e8042122809299084ca019810e08c81e2041838e00080c2040812d019c10e00e80660d980e9043c0ba00e406700e91f200e806e29380ea132a6429d6848a08e81f601987520c7892a18c410b1de8c55040c2566e740f7095933d039c2560db40df095a8b9035c22e03540db50780d5034ccde03540cf0b680d5032c2c203540c713780d502fc11e03540bb08d80d5022cc9a) (ReplayFast.packedGroup 4 0x101807640c999a00799a208e885e01b80c5003c0ea00d801603a803e023800a00184060dfa5f602a8032009893e01ca2e1002c00e02480ea006800a00d8016010801a03a80a60118406002803603b84960138736012400b00380ea0068de20df8046022808e004802203e80c6040831e04f8052696800a016402300680ea008928e5108406001814600e807697d90726e4402703a837e01d90de05c80460298772050401b053803e006800603a84065f3401b03a800e9908006101804602980761cd9032006808e00b80c603e810208e831e03498be00998b500bd03200b907262d401b9908006101807640c80a60118736120803612580ee62d801a083a22200ba3f6018984900ec37a00e404f0138039010c3b600e401f0f4801d00cc8de00e402b00e88d200740275c7801d008d28200e401b2ec801d005c13a00e401327e8039002ca6a00e4003000800a00f80121258055000c03e00280020048056007803a15b801603c8e7603080263759919005c03a15b80c25f3401328d80e9000c002002c0be03c40070308039000c03a0078002043813a399800e0f884920aa801616d9d768c59f7a8a48ab606d81ba2f88bda13e80068288a0600a89fa1088962))))) (ReplayFast.packedGroup 1 0x14e03a801a0028006101800e004800202180d2668802a646401303a800e0028006))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z250:=zu 5 0 [4,7,21] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z462:=zu 9 0 [8,11,25] (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z473:=zu 9 0 [11,1,25] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z585:=zu 11 0 [3,27,43] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z700:=zu 13 1 [12,15,29] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z709:=zu 13 1 [15,9,29] (by decide)
  have Z711:=zu 13 1 [15,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z896:=zu 17 0 [19,21,49] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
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
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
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
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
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
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1273:=zu 24 0 [28,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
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
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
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
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1555:=zu 29 1 [28,13,61] (by decide)
  have Z1561:=zu 29 1 [31,13,61] (by decide)
  have Z1565:=zu 29 1 [21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1663:=zu 31 1 [29,27,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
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
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  intro h16 h64 h78 h81 h87 h90 h118 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have u125 := (R u127 (R u126 (R u109 (zu 60 1 [61,62,44] (by decide)) 109) 126) 127)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s38701 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R u126 (R u118 (zu 53 1 [52,61,37] (by decide)) 118) 126),(zp false [6,23,39] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z613,(zb 47 3 (by decide)),Z613,Z613⟩,⟨Z1311,(zp true [11,21,41] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨Z1973,(zp true [28,41,55] [] 0 0 (by decide)),Z1973,Z1973⟩⟩,⟨⟨Z161,(zl 57 0 [56,59,49,41,25] (by decide)),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),Z161⟩,⟨Z883,(zp true [11,47] [32] 0 1 (by decide)),Z883,Z883⟩,⟨Z1434,(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),Z1434,Z1434⟩,⟨Z2093,(zp false [5,24] [40] 1 0 (by decide)),Z2093,Z2093⟩⟩,⟨⟨Z300,(zb 0 5 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),Z300⟩,⟨Z1030,(zp true [35,41] [32] 0 1 (by decide)),Z1030,Z1030⟩,⟨Z1584,(zp true [19,31,59] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,17,29] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨bk1.2.2.2.2.2.2,(zb 25 0 (by decide)),(zp false [23,29,39] [] 0 0 (by decide)),bk1.2.2.2.2.2.2⟩,⟨(R u87 Z1186 87),(R (zp true [7,25,38] [] 0 0 (by decide)) u90 90),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1779,(R (zp true [25,31,55] [] 0 0 (by decide)) u90 90),Z1779,Z1779⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(R (zl 54 0 [55,52,50,38,22] (by decide)) u23 23),(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.1⟩,⟨(R u78 Z698 78),(zb 54 3 (by decide)),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1327,(zp true [11,26,47] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨Z2025,(zp true [31,38,41] [] 0 0 (by decide)),Z2025,Z2025⟩⟩,⟨⟨Z182,bk107.2.2.2.1.2.2,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z182⟩,⟨(R (R Z933 u81 81) u90 90),(zp true [19,31] [32] 0 1 (by decide)),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R Z1463 u90 90),(zp true [14,28,55] [] 0 0 (by decide)),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨Z2176,(zp false [17,57] [40] 1 0 (by decide)),Z2176,Z2176⟩⟩,⟨⟨Z341,(zb 6 4 (by decide)),(zp false [17,30,39] [] 0 0 (by decide)),Z341⟩,⟨(R Z1063 u23 23),(zp true [47,55] [16] 0 0 (by decide)),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u127 Z1617 127),(zp true [21,26,47] [] 0 0 (by decide)),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,23,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨(R Z484 u14 14),(zb 30 2 (by decide)),(zp false [27,29,33] [] 0 0 (by decide)),(R Z484 u14 14)⟩,⟨Z1212,(zp true [7,31,35] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨Z1841,(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),Z1841,Z1841⟩,⟨bk113.2.1.2.2.1,(zp false [5,20,24] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R u64 (zu 55 0 [54,63,39] (by decide)) 64),(zp false [9,20,24] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z724,(zb 59 2 (by decide)),Z724,Z724⟩,⟨Z1389,(zp true [11,31,55] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨Z2056,(zp true [35,38,55] [] 0 0 (by decide)),Z2056,Z2056⟩⟩,⟨⟨Z218,(zu 59 1 [57,51,27] (by decide)),(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),Z218⟩,⟨Z990,(zp true [21,59] [32] 0 0 (by decide)),Z990,Z990⟩,⟨Z1497,(zp true [14,37,41] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk43.1.2.1.2.2.2,(zp false [29,39] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩⟩,⟨⟨(R Z375 u16 16),(zb 11 5 (by decide)),(zp false [20,23,24] [] 0 0 (by decide)),(R Z375 u16 16)⟩,⟨Z1107,(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),Z1107,Z1107⟩,⟨Z1654,(zp true [21,31,59] [] 0 0 (by decide)),Z1654,Z1654⟩,⟨(R (R (R Z2485 u110 110) u111 111) u128 128),(zp false [3,30,39] [] 0 0 (by decide)),(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R (R Z2485 u110 110) u111 111) u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 35 0 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),bk107.1.1.1.1.1⟩,⟨(R u87 Z1228 87),(zp true [7,37,55] [] 0 0 (by decide)),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z1876,(zp true [26,35,59] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2651,(zp false [5,23,57] [] 0 0 (by decide)),Z2651,Z2651⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R u118 (zu 55 1 [53,39,23] (by decide)) 118),(zp false [9,27,57] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨(R u78 Z805 78),(zp true [7,37] [32] 0 1 (by decide)),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1417,(zp true [11,47,55] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨Z2076,(zp true [38,41,59] [] 0 0 (by decide)),Z2076,Z2076⟩⟩,⟨⟨(R Z268 u14 14),(R (R u127 (R (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) u125 125) 127) u128 128),(zp false [17,18,29] [] 0 0 (by decide)),(R Z268 u14 14)⟩,⟨Z1007,(zp true [26,59] [32] 0 1 (by decide)),Z1007,Z1007⟩,⟨(R Z1541 u62 62),(zp true [19,21,35] [] 0 0 (by decide)),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨Z392,(zb 18 3 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),Z392⟩,⟨(R u118 Z1137 118),(zp true [7,19,59] [] 0 0 (by decide)),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,9,17] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R Z588 u16 16),(zb 41 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1273,(zp true [11,14,38] [] 0 0 (by decide)),Z1273,Z1273⟩,⟨bk109.1.1.2.1.2,(zp true [28,31,59] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2675,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z2675,Z2675⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R u118 (zu 53 1 [55,49,37] (by decide)) 118),(zp false [6,29,33] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z617,(zb 48 0 (by decide)),Z617,Z617⟩,⟨Z1315,(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),Z1315,Z1315⟩,⟨(R u118 Z1981 118),(zp true [28,55,59] [] 0 0 (by decide)),(R u118 Z1981 118),(R u118 Z1981 118)⟩⟩,⟨⟨Z166,(R u126 (zu 57 1 [56,61,41] (by decide)) 126),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z166⟩,⟨Z898,(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),Z898,Z898⟩,⟨Z1444,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1444,Z1444⟩,⟨Z2098,(zp false [6,29] [40] 1 0 (by decide)),Z2098,Z2098⟩⟩,⟨⟨Z315,(m.conC 11 (by decide)),(zp false [17,24,39] [] 0 0 (by decide)),Z315⟩,⟨Z1034,(zp true [37,38] [32] 0 1 (by decide)),Z1034,Z1034⟩,⟨(R u127 Z1602 127),(zp true [19,47,59] [] 0 0 (by decide)),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨Z2294,(zp false [3,17,57] [] 0 0 (by decide)),Z2294,Z2294⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 26 1 (by decide)),(zp false [23,30,39] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨(R u87 Z1190 87),(zp true [7,26,31] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1784,(R (zp true [25,35,41] [] 0 0 (by decide)) u90 90),Z1784,Z1784⟩,⟨(R u118 bk113.1.2.2.2.1 118),(zp false [5,17,24] [] 0 0 (by decide)),(R u118 bk113.1.2.2.2.1 118),(R u118 bk113.1.2.2.2.1 118)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u127 (zu 54 1 [55,62,38] (by decide)) 127),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R (R u65 Z34 65) u81 81)⟩,⟨(R u78 Z703 78),(zb 55 3 (by decide)),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1361,(zp true [11,28,35] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨(R Z2043 u111 111),(zp true [31,41,55] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩⟩,⟨⟨Z186,(R u127 bk107.2.2.2.2.2.1 127),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z186⟩,⟨(R Z958 u23 23),(R (zp true [21,25] [32] 0 0 (by decide)) u90 90),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1467,(zp true [14,31,38] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨Z2196,(zp false [20,27] [40] 1 0 (by decide)),Z2196,Z2196⟩⟩,⟨⟨Z348,(zb 7 3 (by decide)),(zp false [17,39,57] [] 0 0 (by decide)),Z348⟩,⟨(R Z1068 u23 23),(zp true [55,59] [32] 0 1 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1627,(zp true [21,28,35] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,27,29] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨(R u78 Z496 78),(zb 31 1 (by decide)),(zp false [27,29,57] [] 0 0 (by decide)),(R u78 Z496 78)⟩,⟨Z1216,(zp true [7,31,47] [] 0 0 (by decide)),Z1216,Z1216⟩,⟨Z1853,(zp true [26,28,31] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,20,33] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R u64 (zu 55 0 [51,63,23] (by decide)) 64),(zp false [9,20,57] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨(R Z749 u16 16),(zb 59 5 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1394,(zp true [11,35,55] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨Z2060,(zp true [35,47,55] [] 0 0 (by decide)),Z2060,Z2060⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zl 59 1 [58,57,63,43,27] (by decide)) u128 128),(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.1.1⟩,⟨Z995,(R (zp true [25,31] [32] 0 1 (by decide)) u90 90),Z995,Z995⟩,⟨Z1506,(zp true [14,38,47] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,5,20] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩⟩,⟨⟨Z380,(zb 14 3 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),Z380⟩,⟨Z1124,(zp true [7,14,37] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨Z1662,(zp true [21,35,59] [] 0 0 (by decide)),Z1662,Z1662⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 35 5 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),bk107.1.1.2.1.2.1⟩,⟨(R u87 Z1233 87),(zp true [7,38,59] [] 0 0 (by decide)),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z1882,(zp true [26,38,59] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2659,(zp false [5,27,29] [] 0 0 (by decide)),Z2659,Z2659⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,bk49.2.2.2.1.2.1,(zp false [9,29,54] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨(R u78 Z815 78),(zp true [7,55] [32] 0 1 (by decide)),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1421,(zp true [14,21,26] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨Z2081,(zp true [41,55,59] [] 0 0 (by decide)),Z2081,Z2081⟩⟩,⟨⟨(R Z273 u14 14),(R u64 (zu 63 0 [59,55,31] (by decide)) 64),(zp false [17,20,29] [] 0 0 (by decide)),(R Z273 u14 14)⟩,⟨Z1018,(zp true [28,47] [32] 0 1 (by decide)),Z1018,Z1018⟩,⟨Z1547,(zp true [19,21,47] [] 0 0 (by decide)),Z1547,Z1547⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩⟩,⟨⟨Z396,(zb 20 1 (by decide)),(zp false [20,33,39] [] 0 0 (by decide)),Z396⟩,⟨Z1142,(zp true [7,21,31] [] 0 0 (by decide)),Z1142,Z1142⟩,⟨Z1745,(R (zp true [25,28,31] [] 0 0 (by decide)) u90 90),Z1745,Z1745⟩,⟨bk113.1.2.1.1.1,(zp false [5,9,27] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z592,(zb 41 5 (by decide)),Z592,Z592⟩,⟨Z1279,(zp true [11,19,21] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z1939,(zp true [28,35,47] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2679,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z2679,Z2679⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(R u126 (R u118 (zu 53 1 [49,61,37] (by decide)) 118) 126),(zp false [6,30,39] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨bk45.1.1.1.2.2.1,(zb 48 4 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1319,(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),Z1319,Z1319⟩,⟨(R Z1991 u110 110),(zp true [31,35,47] [] 0 0 (by decide)),(R Z1991 u110 110),(R Z1991 u110 110)⟩⟩,⟨⟨Z174,(R u126 (zu 57 1 [61,49,41] (by decide)) 126),(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),Z174⟩,⟨Z905,(zp true [14,37] [32] 0 1 (by decide)),Z905,Z905⟩,⟨Z1449,(zp true [14,26,35] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨Z2102,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z2102,Z2102⟩⟩,⟨⟨(R u87 Z329 87),(zb 3 4 (by decide)),(zp false [17,27,39] [] 0 0 (by decide)),(R u87 Z329 87)⟩,⟨Z1038,(zp true [38,41] [32] 0 1 (by decide)),Z1038,Z1038⟩,⟨(R u127 Z1608 127),(R (zp true [21,25,31] [] 0 0 (by decide)) u90 90),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,20,27] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨Z462,(zb 27 1 (by decide)),(zp false [24,27,30] [] 0 0 (by decide)),Z462⟩,⟨(R u87 Z1194 87),(zp true [7,26,59] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [25,37,38] [] 0 0 (by decide)) u90 90),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.1,(zp false [5,17,33] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R u127 (R u87 (zu 54 1 [52,62,22] (by decide)) 87) 127),(zp false [9,17,27] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u78 Z711 78),(zb 57 2 (by decide)),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1371,(zp true [11,28,47] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R Z2048 u111 111),(zp true [31,55,59] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩⟩,⟨⟨Z190,(R u64 (zu 59 0 [57,63,51] (by decide)) 64),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),Z190⟩,⟨(R u87 Z967 87),(zp true [21,31] [16] 0 0 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1475,(zp true [14,31,59] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨(R Z2203 u110 110),(zp false [20,39] [40] 1 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩⟩,⟨⟨Z357,(zb 9 2 (by decide)),(zp false [18,27,29] [] 0 0 (by decide)),Z357⟩,⟨Z1095,(zp true [7,11,31] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨(R u64 Z1634 64),(zp true [21,28,55] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,27,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨(R Z509 u90 90),(zb 31 5 (by decide)),(zp false [27,39,57] [] 0 0 (by decide)),(R Z509 u90 90)⟩,⟨Z1220,(zp true [7,35,38] [] 0 0 (by decide)),Z1220,Z1220⟩,⟨Z1862,(zp true [26,31,35] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2628,(zp false [5,20,57] [] 0 0 (by decide)),Z2628,Z2628⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R u118 (zu 55 1 [54,53,51] (by decide)) 118),(zp false [9,23,39] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z758,(m.conC 6 (by decide)),Z758,Z758⟩,⟨Z1401,(zp true [11,37,47] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨Z2064,(zp true [37,38,55] [] 0 0 (by decide)),Z2064,Z2064⟩⟩,⟨⟨bk65.2.1.2.2.2.2,bk45.2.2.1.2.2.2,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk65.2.1.2.2.2.2⟩,⟨Z999,(R (zp true [25,55] [32] 0 1 (by decide)) u90 90),Z999,Z999⟩,⟨(R Z1516 u125 125),(zp true [14,41,59] [] 0 0 (by decide)),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,5,30] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩⟩,⟨⟨Z384,(zb 17 1 (by decide)),(zp false [20,24,29] [] 0 0 (by decide)),Z384⟩,⟨(R u118 Z1128 118),(zp true [7,14,55] [] 0 0 (by decide)),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z1673 u128 128),(zp true [21,38,55] [] 0 0 (by decide)),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨bk49.1.1.2.1.2.2,(zp false [5,6,17] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z559,(zb 37 5 (by decide)),(zp false [39,51,57] [] 0 0 (by decide)),Z559⟩,⟨Z1244,(zp true [7,47,55] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨Z1887,(zp true [26,47,59] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2666,(zp false [5,29,39] [] 0 0 (by decide)),Z2666,Z2666⟩⟩⟩,⟨⟨⟨Z141,bk113.2.2.2.2.1.2,(zp false [9,39,57] [] 0 0 (by decide)),Z141⟩,⟨(R u78 Z819 78),(R (zp true [11,25] [32] 0 1 (by decide)) u90 90),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1425,(zp true [14,21,38] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨Z2085,(zp false [3,23] [40] 1 0 (by decide)),Z2085,Z2085⟩⟩,⟨⟨(R u78 Z282 78),(m.conC 0 (by decide)),(zp false [17,20,54] [] 0 0 (by decide)),(R u78 Z282 78)⟩,⟨Z1022,(zp true [31,37] [32] 0 1 (by decide)),Z1022,Z1022⟩,⟨(R u126 Z1554 126),(R (zp true [19,25,31] [] 0 0 (by decide)) u90 90),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨Z400,(zb 21 4 (by decide)),(zp false [23,24,27] [] 0 0 (by decide)),Z400⟩,⟨(R u87 Z1178 87),(zp true [7,21,47] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1755,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z1755,Z1755⟩,⟨Z2522,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z2522,Z2522⟩⟩,⟨⟨Z599,(zb 42 4 (by decide)),Z599,Z599⟩,⟨(R (R Z1301 u81 81) u90 90),(zp true [11,19,55] [] 0 0 (by decide)),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z1961,(zp true [28,37,41] [] 0 0 (by decide)),Z1961,Z1961⟩,⟨(R u118 bk113.2.2.1.2.1 118),(zp false [6,17,29] [] 0 0 (by decide)),(R u118 bk113.2.2.1.2.1 118),(R u118 bk113.2.2.1.2.1 118)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.sepC 54 (by decide)),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.2.1⟩,⟨(R u109 (R u78 Z654 78) 109),(zb 51 4 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1323,(R (zp true [11,25,55] [] 0 0 (by decide)) u90 90),Z1323,Z1323⟩,⟨Z2018,(zp true [31,37,41] [] 0 0 (by decide)),Z2018,Z2018⟩⟩,⟨⟨Z178,bk43.2.2.1.2.2.1,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z178⟩,⟨Z921,(zp true [14,55] [32] 0 1 (by decide)),Z921,Z921⟩,⟨Z1459,(zp true [14,26,59] [] 0 0 (by decide)),Z1459,Z1459⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,23] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩⟩,⟨⟨Z333,(zb 5 1 (by decide)),(zp false [17,29,39] [] 0 0 (by decide)),Z333⟩,⟨Z1042,(zp true [41,47] [32] 0 1 (by decide)),Z1042,Z1042⟩,⟨(R u127 (R u87 Z1613 87) 127),(R (zp true [21,25,59] [] 0 0 (by decide)) u90 90),(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z475,(zb 29 2 (by decide)),(zp false [24,29,51] [] 0 0 (by decide)),Z475⟩,⟨(R u87 Z1198 87),(zp true [7,28,41] [] 0 0 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [25,37,59] [] 0 0 (by decide)) u90 90),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.2.1.1,(zp false [5,17,57] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R u127 (R u87 (zu 54 1 [62,38,22] (by decide)) 87) 127),(zp false [9,17,57] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨(R (R u78 Z720 78) u110 110),(m.conC 2 (by decide)),(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨Z1384,(zp true [11,31,37] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨Z2052,(zp true [35,37,55] [] 0 0 (by decide)),Z2052,Z2052⟩⟩,⟨⟨Z194,(zl 59 0 [58,57,51,43,27] (by decide)),(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),Z194⟩,⟨Z972,(zp true [21,41] [32] 0 1 (by decide)),Z972,Z972⟩,⟨Z1488,(zp true [14,35,47] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk43.1.2.2.2.1.2,(zp false [23,29] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩⟩,⟨⟨Z365,(zb 11 1 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),Z365⟩,⟨Z1100,(zp true [7,11,41] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨(R u64 Z1643 64),(zp true [21,31,38] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2479,(zp false [3,29,51] [] 0 0 (by decide)),Z2479,Z2479⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 33 2 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨(R Z1224 u23 23),(zp true [7,35,59] [] 0 0 (by decide)),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z1869,(zp true [26,31,47] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨Z2647,(zp false [5,23,30] [] 0 0 (by decide)),Z2647,Z2647⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zu 55 1 [54,51,23] (by decide)),(zp false [9,24,39] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨(R Z774 u111 111),(R (zp true [7,25] [32] 0 1 (by decide)) u90 90),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1413,(zp true [11,38,55] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨Z2068,(zp true [37,41,59] [] 0 0 (by decide)),Z2068,Z2068⟩⟩,⟨⟨Z250,(R u127 (zu 62 1 [58,54,30] (by decide)) 127),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),Z250⟩,⟨Z1003,(zp true [26,31] [32] 0 1 (by decide)),Z1003,Z1003⟩,⟨Z1521,(R (zp true [19,21,25] [] 0 0 (by decide)) u90 90),Z1521,Z1521⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,6,23] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨Z388,(zb 17 5 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),Z388⟩,⟨Z1132,(zp true [7,19,38] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨Z1678,(zp true [21,41,59] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨(R u49 Z2505 49),(zp false [5,6,30] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z579,(zb 38 3 (by decide)),Z579,Z579⟩,⟨Z1254,(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),Z1254,Z1254⟩,⟨bk45.1.1.2.2.1,(zp true [28,31,38] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2671,(zp false [5,30,39] [] 0 0 (by decide)),Z2671,Z2671⟩⟩⟩,⟨⟨⟨Z156,(zu 57 0 [56,41,25] (by decide)),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z156⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,35] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1429,(zp true [14,21,59] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨Z2089,(zp false [3,39] [46] 0 0 (by decide)),Z2089,Z2089⟩⟩,⟨⟨(R u78 Z288 78),(m.conC 2 (by decide)),(zp false [17,23,29] [] 0 0 (by decide)),(R u78 Z288 78)⟩,⟨Z1026,(zp true [31,55] [32] 0 1 (by decide)),Z1026,Z1026⟩,⟨Z1572,(zp true [19,26,55] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩⟩,⟨⟨Z404,(zb 24 0 (by decide)),(zp false [23,27,29] [] 0 0 (by decide)),Z404⟩,⟨(R u87 Z1182 87),(R (zp true [7,25,28] [] 0 0 (by decide)) u90 90),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1771,(R (zp true [25,31,37] [] 0 0 (by decide)) u90 90),Z1771,Z1771⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z607,(m.conC 4 (by decide)),Z607,Z607⟩,⟨(R Z1306 u81 81),(zp true [11,21,31] [] 0 0 (by decide)),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R Z1967 u54 54),(zp true [28,38,47] [] 0 0 (by decide)),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨bk113.2.2.1.2.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R u126 (R u118 (zu 53 1 [52,61,21] (by decide)) 118) 126),(zp false [6,24,29] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z614,(zb 47 4 (by decide)),Z614,Z614⟩,⟨Z1312,(zp true [11,21,47] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨(R u118 Z1975 118),(zp true [28,41,59] [] 0 0 (by decide)),(R u118 Z1975 118),(R u118 Z1975 118)⟩⟩,⟨⟨Z162,(R (zl 57 0 [56,61,49,41,25] (by decide)) u62 62),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z162⟩,⟨Z894,(zp true [11,55] [32] 0 1 (by decide)),Z894,Z894⟩,⟨Z1435,(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),Z1435,Z1435⟩,⟨Z2094,(zp false [5,29] [40] 1 0 (by decide)),Z2094,Z2094⟩⟩,⟨⟨Z302,(m.conC 5 (by decide)),(zp false [17,23,57] [] 0 0 (by decide)),Z302⟩,⟨Z1031,(zp true [35,47] [32] 0 1 (by decide)),Z1031,Z1031⟩,⟨(R (R Z1594 u23 23) u63 63),(zp true [19,35,41] [] 0 0 (by decide)),(R (R Z1594 u23 23) u63 63),(R (R Z1594 u23 23) u63 63)⟩,⟨bk107.2.1.1.2.2.2,(zp false [3,17,33] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 25 1 (by decide)),(zp false [23,29,51] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨(R u87 Z1187 87),(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1780,(R (zp true [25,31,59] [] 0 0 (by decide)) u90 90),Z1780,Z1780⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(R (R (zl 54 0 [52,50,62,38,22] (by decide)) u23 23) u63 63),(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.2.1⟩,⟨(R u78 Z699 78),(m.conC 3 (by decide)),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1329,(zp true [11,26,55] [] 0 0 (by decide)),Z1329,Z1329⟩,⟨Z2026,(zp true [31,38,47] [] 0 0 (by decide)),Z2026,Z2026⟩⟩,⟨⟨Z183,bk107.2.2.2.1.2.1,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z183⟩,⟨(R (R Z934 u81 81) u90 90),(zp true [19,47] [32] 0 1 (by decide)),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1464,(zp true [14,28,59] [] 0 0 (by decide)),Z1464,Z1464⟩,⟨Z2177,(zp false [18,20] [40] 1 0 (by decide)),Z2177,Z2177⟩⟩,⟨⟨(R u87 Z342 87),(zb 7 0 (by decide)),(zp false [17,33,39] [] 0 0 (by decide)),(R u87 Z342 87)⟩,⟨(R Z1064 u23 23),(zp true [47,55] [32] 0 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u127 (R u87 Z1618 87) 127),(zp true [21,26,55] [] 0 0 (by decide)),(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,24,29] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨(R Z485 u14 14),(zb 30 3 (by decide)),(zp false [27,29,39] [] 0 0 (by decide)),(R Z485 u14 14)⟩,⟨Z1213,(zp true [7,31,37] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z1847,(R (zp true [25,47,55] [] 0 0 (by decide)) u90 90),Z1847,Z1847⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,20,27] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R u64 (zu 55 0 [54,63,23] (by decide)) 64),(zp false [9,20,27] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨(R Z746 u16 16),(m.conC 8 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1390,(zp true [11,31,59] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨Z2057,(zp true [35,38,59] [] 0 0 (by decide)),Z2057,Z2057⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zu 59 1 [51,43,27] (by decide)),(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.1.2⟩,⟨Z991,(zp true [21,59] [32] 0 1 (by decide)),Z991,Z991⟩,⟨Z1498,(zp true [14,37,47] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨bk43.1.2.1.2.2.1,(zp false [30,39] [40] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩⟩,⟨⟨(R Z377 u16 16),(zb 14 0 (by decide)),(zp false [20,23,27] [] 0 0 (by decide)),(R Z377 u16 16)⟩,⟨Z1109,(zp true [7,14,26] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1656,(zp true [21,35,38] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨(R (R Z2486 u111 111) u128 128),(zp false [3,30,51] [] 0 0 (by decide)),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 35 1 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),bk107.1.1.1.1.2.1⟩,⟨(R u87 Z1229 87),(zp true [7,38,41] [] 0 0 (by decide)),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z1877,(zp true [26,37,41] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨Z2652,(zp false [5,24,27] [] 0 0 (by decide)),Z2652,Z2652⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zu 55 1 [51,39,23] (by decide)),(zp false [9,29,33] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R u78 Z806 78),(zp true [7,38] [32] 0 1 (by decide)),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1418,(zp true [11,55,59] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨Z2077,(zp true [38,47,55] [] 0 0 (by decide)),Z2077,Z2077⟩⟩,⟨⟨(R Z269 u14 14),(R (R u127 (R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111) 127) u128 128),(zp false [17,20,23] [] 0 0 (by decide)),(R Z269 u14 14)⟩,⟨Z1008,(zp true [28,31] [32] 0 1 (by decide)),Z1008,Z1008⟩,⟨(R (R Z1543 u14 14) u62 62),(zp true [19,21,37] [] 0 0 (by decide)),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,9,29] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨Z393,(zb 18 4 (by decide)),(zp false [20,29,57] [] 0 0 (by decide)),Z393⟩,⟨Z1138,(R (zp true [7,21,25] [] 0 0 (by decide)) u90 90),Z1138,Z1138⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,9,20] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z589,(zb 41 2 (by decide)),Z589,Z589⟩,⟨Z1275,(zp true [11,14,41] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨bk109.1.1.2.2.2.2,(zp true [28,35,37] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2676,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z2676,Z2676⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R u126 (R u118 (zu 53 1 [55,61,37] (by decide)) 118) 126),(zp false [6,29,39] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z618,(zb 48 1 (by decide)),Z618,Z618⟩,⟨Z1316,(R (zp true [11,25,28] [] 0 0 (by decide)) u90 90),Z1316,Z1316⟩,⟨Z1982,(zp true [31,35,37] [] 0 0 (by decide)),Z1982,Z1982⟩⟩,⟨⟨Z167,(R u126 (zu 57 1 [59,61,49] (by decide)) 126),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z167⟩,⟨Z899,(zp true [14,28] [32] 0 1 (by decide)),Z899,Z899⟩,⟨Z1446,(R (zp true [14,25,55] [] 0 0 (by decide)) u90 90),Z1446,Z1446⟩,⟨Z2099,(zp false [9,17] [40] 1 0 (by decide)),Z2099,Z2099⟩⟩,⟨⟨Z318,(zb 3 0 (by decide)),(zp false [17,24,57] [] 0 0 (by decide)),Z318⟩,⟨Z1035,(zp true [37,41] [32] 0 1 (by decide)),Z1035,Z1035⟩,⟨(R u87 Z1603 87),(zp true [19,55,59] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk45.1.2.2.2.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 26 2 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨(R u87 Z1191 87),(zp true [7,26,41] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u118 bk113.1.2.2.1.2.2 118),(zp false [5,17,27] [] 0 0 (by decide)),(R u118 bk113.1.2.2.1.2.2 118),(R u118 bk113.1.2.2.1.2.2 118)⟩⟩⟩,⟨⟨⟨Z35,(R u127 (R u87 (zu 54 1 [55,62,22] (by decide)) 87) 127),(zp false [9,17,20] [] 0 0 (by decide)),Z35⟩,⟨(R u78 Z705 78),(m.conC 9 (by decide)),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1362,(zp true [11,28,37] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R Z2044 u111 111),(zp true [31,41,59] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩⟩,⟨⟨Z187,bk107.2.2.1.2.2.1,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z187⟩,⟨(R Z959 u23 23),(R (zp true [21,25] [32] 0 1 (by decide)) u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1468,(zp true [14,31,41] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨Z2197,(zp false [20,29] [40] 1 0 (by decide)),Z2197,Z2197⟩⟩,⟨⟨Z353,(zb 7 5 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),Z353⟩,⟨(R u87 Z1070 87),(zp true [7,11,14] [] 0 0 (by decide)),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u64 Z1629 64),(zp true [21,28,38] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk45.2.2.1.1.1,(zp false [3,27,30] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨(R u78 Z498 78),(zb 31 2 (by decide)),(zp false [27,30,39] [] 0 0 (by decide)),(R u78 Z498 78)⟩,⟨Z1217,(zp true [7,31,55] [] 0 0 (by decide)),Z1217,Z1217⟩,⟨Z1856,(zp true [26,28,47] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,20,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zu 55 0 [51,39,23] (by decide)),(zp false [9,23,24] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨Z750,(m.conC 0 (by decide)),Z750,Z750⟩,⟨Z1397,(zp true [11,35,59] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨Z2061,(zp true [35,55,59] [] 0 0 (by decide)),Z2061,Z2061⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zl 59 1 [58,57,51,43,27] (by decide)),(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.2.1⟩,⟨Z996,(R (zp true [25,37] [32] 0 1 (by decide)) u90 90),Z996,Z996⟩,⟨Z1509,(zp true [14,38,55] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,5,23] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩⟩,⟨⟨Z381,(zb 14 4 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),Z381⟩,⟨(R u118 Z1125 118),(zp true [7,14,38] [] 0 0 (by decide)),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1663,(zp true [21,37,55] [] 0 0 (by decide)),Z1663,Z1663⟩,⟨bk49.1.1.1.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 37 0 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),bk107.1.1.1.2.1.2⟩,⟨(R u87 Z1234 87),(zp true [7,41,47] [] 0 0 (by decide)),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z1884,(zp true [26,41,47] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2663,(zp false [5,27,57] [] 0 0 (by decide)),Z2663,Z2663⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,bk49.2.2.2.1.2.2,(zp false [9,29,57] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨(R u78 Z816 78),(zp true [7,59] [32] 0 1 (by decide)),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1422,(zp true [14,21,28] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨Z2082,(zp true [47,55,59] [] 0 0 (by decide)),Z2082,Z2082⟩⟩,⟨⟨(R u78 Z275 78),(R u64 (zu 63 0 [59,47,31] (by decide)) 64),(zp false [17,20,30] [] 0 0 (by decide)),(R u78 Z275 78)⟩,⟨Z1019,(zp true [28,55] [32] 0 1 (by decide)),Z1019,Z1019⟩,⟨(R u78 Z1548 78),(zp true [19,21,55] [] 0 0 (by decide)),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩⟩,⟨⟨Z397,(zb 20 2 (by decide)),(zp false [20,33,51] [] 0 0 (by decide)),Z397⟩,⟨(R u87 Z1175 87),(zp true [7,21,37] [] 0 0 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1748,(R (zp true [25,28,35] [] 0 0 (by decide)) u90 90),Z1748,Z1748⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,9,29] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z593,(zb 42 0 (by decide)),Z593,Z593⟩,⟨Z1280,(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),Z1280,Z1280⟩,⟨Z1943,(zp true [28,35,55] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2680,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),Z2680,Z2680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 (R u118 (zu 53 1 [49,61,21] (by decide)) 118) 126),(zp false [6,39,54] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R u109 (R u78 Z648 78) 109),(zb 48 5 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1320,(R (zp true [11,25,38] [] 0 0 (by decide)) u90 90),Z1320,Z1320⟩,⟨Z1996,(zp true [31,35,55] [] 0 0 (by decide)),Z1996,Z1996⟩⟩,⟨⟨Z175,(R (zl 57 1 [56,59,49,41,25] (by decide)) u90 90),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z175⟩,⟨Z906,(zp true [14,38] [32] 0 1 (by decide)),Z906,Z906⟩,⟨Z1456,(zp true [14,26,37] [] 0 0 (by decide)),Z1456,Z1456⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩⟩,⟨⟨Z330,(zb 3 5 (by decide)),(zp false [17,27,57] [] 0 0 (by decide)),Z330⟩,⟨Z1039,(zp true [38,47] [32] 0 1 (by decide)),Z1039,Z1039⟩,⟨(R u87 Z1609 87),(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk45.1.2.2.1.1,(zp false [3,20,29] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨Z463,(zb 27 3 (by decide)),(zp false [24,27,39] [] 0 0 (by decide)),Z463⟩,⟨(R u87 Z1195 87),(zp true [7,28,31] [] 0 0 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2575,(zp false [5,17,39] [] 0 0 (by decide)),Z2575,Z2575⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R u127 (zu 54 1 [50,62,38] (by decide)) 127),(zp false [9,17,29] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R u78 Z714 78),(zb 57 3 (by decide)),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1381,(zp true [11,28,55] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨Z2049,(zp true [35,37,38] [] 0 0 (by decide)),Z2049,Z2049⟩⟩,⟨⟨Z191,(R u64 (zu 59 0 [57,63,27] (by decide)) 64),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z191⟩,⟨(R u87 Z968 87),(zp true [21,31] [32] 0 0 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1477,(zp true [14,35,37] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨(R Z2204 u110 110),(zp false [20,51] [40] 1 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩⟩,⟨⟨Z359,(zb 9 3 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),Z359⟩,⟨Z1096,(zp true [7,11,35] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1636,(zp true [21,28,59] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,29,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z512,(m.conC 11 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),Z512⟩,⟨Z1221,(zp true [7,35,41] [] 0 0 (by decide)),Z1221,Z1221⟩,⟨Z1863,(zp true [26,31,37] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2642,(zp false [5,23,24] [] 0 0 (by decide)),Z2642,Z2642⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R u118 (zu 55 1 [54,53,39] (by decide)) 118),(zp false [9,23,57] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z764,(zp true [59] [16,32] 0 1 (by decide)),Z764,Z764⟩,⟨Z1409,(zp true [11,37,55] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨Z2065,(zp true [37,38,59] [] 0 0 (by decide)),Z2065,Z2065⟩⟩,⟨⟨bk65.2.2.1.1.1,bk45.2.2.1.2.2.1,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk65.2.2.1.1.1⟩,⟨Z1000,(R (zp true [25,59] [16] 0 0 (by decide)) u90 90),Z1000,Z1000⟩,⟨(R Z1517 u125 125),(zp true [14,47,55] [] 0 0 (by decide)),(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,5,33] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩⟩,⟨⟨Z385,(zb 17 2 (by decide)),(zp false [20,24,57] [] 0 0 (by decide)),Z385⟩,⟨Z1129,(zp true [7,14,59] [] 0 0 (by decide)),Z1129,Z1129⟩,⟨(R Z1674 u128 128),(zp true [21,38,59] [] 0 0 (by decide)),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨bk49.1.1.2.1.1,(zp false [5,6,20] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩⟩,⟨⟨Z565,(zb 38 0 (by decide)),Z565,Z565⟩,⟨Z1245,(zp true [7,47,59] [] 0 0 (by decide)),Z1245,Z1245⟩,⟨Z1888,(zp true [26,55,59] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2667,(zp false [5,29,51] [] 0 0 (by decide)),Z2667,Z2667⟩⟩⟩,⟨⟨⟨Z146,(R (zl 56 1 [57,58,60,40,24] (by decide)) u125 125),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z146⟩,⟨Z820,(zp true [11,26] [32] 0 1 (by decide)),Z820,Z820⟩,⟨Z1426,(zp true [14,21,41] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨Z2086,(zp false [3,29] [40] 1 0 (by decide)),Z2086,Z2086⟩⟩,⟨⟨(R u78 Z284 78),(zb 0 1 (by decide)),(zp false [17,20,57] [] 0 0 (by decide)),(R u78 Z284 78)⟩,⟨Z1023,(zp true [31,38] [32] 0 1 (by decide)),Z1023,Z1023⟩,⟨(R u126 (R u78 Z1555 78) 126),(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨bk43.2.2.1.1.1,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨Z401,(zb 23 0 (by decide)),(zp false [23,24,29] [] 0 0 (by decide)),Z401⟩,⟨(R u87 Z1179 87),(zp true [7,21,55] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1756,(R (zp true [25,28,55] [] 0 0 (by decide)) u90 90),Z1756,Z1756⟩,⟨bk49.1.2.2.1.1,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z602,(zb 42 5 (by decide)),Z602,Z602⟩,⟨(R (R Z1302 u81 81) u90 90),(R (zp true [11,21,25] [] 0 0 (by decide)) u90 90),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R Z1964 u54 54),(zp true [28,37,55] [] 0 0 (by decide)),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u118 bk113.2.2.1.1.2.1 118),(zp false [6,18,29] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.2.1 118),(R u118 bk113.2.2.1.1.2.1 118)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zu 54 0 [55,52,38] (by decide)),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.2.2⟩,⟨bk109.1.1.1.2.1,(zb 51 5 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1324,(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),Z1324,Z1324⟩,⟨Z2020,(zp true [31,37,47] [] 0 0 (by decide)),Z2020,Z2020⟩⟩,⟨⟨Z179,(R (zl 58 0 [59,56,62,50,26] (by decide)) u63 63),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z179⟩,⟨(R (R Z930 u81 81) u90 90),(zp true [14,59] [32] 0 1 (by decide)),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R Z1460 u90 90),(zp true [14,28,31] [] 0 0 (by decide)),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,24] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩⟩,⟨⟨(R u87 Z334 87),(zb 5 2 (by decide)),(zp false [17,29,51] [] 0 0 (by decide)),(R u87 Z334 87)⟩,⟨Z1050,(zp true [41,55] [32] 0 0 (by decide)),Z1050,Z1050⟩,⟨(R u127 Z1614 127),(zp true [21,26,28] [] 0 0 (by decide)),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨bk45.1.2.1.2.1,(zp false [3,23,27] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨Z479,(zb 29 3 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),Z479⟩,⟨(R u87 Z1199 87),(zp true [7,28,47] [] 0 0 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1833,(R (zp true [25,38,55] [] 0 0 (by decide)) u90 90),Z1833,Z1833⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,18,29] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.sepC 55 (by decide)),(zp false [9,18,24] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R (R u78 Z721 78) u110 110),(zb 58 3 (by decide)),(R (R u78 Z721 78) u110 110),(R (R u78 Z721 78) u110 110)⟩,⟨Z1385,(zp true [11,31,38] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨Z2053,(zp true [35,37,59] [] 0 0 (by decide)),Z2053,Z2053⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zu 59 1 [58,57,51] (by decide)),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk1.2.2.1.2.1.2⟩,⟨(R u87 Z980 87),(zp true [21,47] [32] 0 1 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1489,(zp true [14,35,55] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk43.2.1.1.1.1,(zp false [23,39] [40] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩⟩,⟨⟨Z366,(zb 11 2 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),Z366⟩,⟨Z1101,(zp true [7,11,55] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨(R Z1646 u16 16),(zp true [21,31,41] [] 0 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),(zp false [3,29,54] [] 0 0 (by decide)),(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩⟩,⟨⟨bk43.1.1.2.1.1,(zb 33 3 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),bk43.1.1.2.1.1⟩,⟨(R Z1225 u23 23),(zp true [7,37,38] [] 0 0 (by decide)),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z1873,(zp true [26,31,55] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2648,(zp false [5,23,33] [] 0 0 (by decide)),Z2648,Z2648⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zu 55 1 [54,39,23] (by decide)),(zp false [9,24,57] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨(R Z775 u111 111),(zp true [7,28] [32] 0 1 (by decide)),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1414,(zp true [11,38,59] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨Z2069,(zp true [37,47,55] [] 0 0 (by decide)),Z2069,Z2069⟩⟩,⟨⟨Z251,(R (R u127 (R (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) u125 125) 127) u128 128),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),Z251⟩,⟨Z1004,(zp true [26,38] [32] 0 1 (by decide)),Z1004,Z1004⟩,⟨Z1524,(zp true [19,21,26] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,6,29] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨Z389,(zb 18 0 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),Z389⟩,⟨Z1133,(zp true [7,19,41] [] 0 0 (by decide)),Z1133,Z1133⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [21,47,55] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.2.1,(zp false [5,6,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z585,(zb 38 5 (by decide)),Z585,Z585⟩,⟨Z1255,(zp true [11,14,31] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨bk45.1.1.2.2.2.2,(zp true [28,31,41] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2672,(zp false [5,39,54] [] 0 0 (by decide)),Z2672,Z2672⟩⟩⟩,⟨⟨⟨Z158,(zu 57 0 [59,41,25] (by decide)),(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),Z158⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,37] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1430,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z1430,Z1430⟩,⟨Z2090,(zp false [5,17] [40] 1 0 (by decide)),Z2090,Z2090⟩⟩,⟨⟨(R u78 Z291 78),(zb 0 3 (by decide)),(zp false [17,23,30] [] 0 0 (by decide)),(R u78 Z291 78)⟩,⟨Z1027,(zp true [31,59] [32] 0 1 (by decide)),Z1027,Z1027⟩,⟨Z1573,(zp true [19,28,55] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk107.2.1.2.1.1,(zp false [3,17,20] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨Z405,(zb 24 1 (by decide)),(zp false [23,27,39] [] 0 0 (by decide)),Z405⟩,⟨(R u87 Z1183 87),(R (zp true [7,25,31] [] 0 0 (by decide)) u90 90),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1772,(R (zp true [25,31,38] [] 0 0 (by decide)) u90 90),Z1772,Z1772⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z608,(zb 47 0 (by decide)),Z608,Z608⟩,⟨Z1308,(zp true [11,21,35] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨(R Z1969 u54 54),(zp true [28,38,55] [] 0 0 (by decide)),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨bk113.2.1.2.2.2.1,(zp false [6,20,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R u118 (zu 53 1 [52,37,21] (by decide)) 118),(zp false [6,27,29] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z615,(m.conC 10 (by decide)),Z615,Z615⟩,⟨Z1313,(zp true [11,21,55] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨Z1976,(zp true [28,47,55] [] 0 0 (by decide)),Z1976,Z1976⟩⟩,⟨⟨Z164,(R (zl 57 0 [59,61,49,41,25] (by decide)) u62 62),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z164⟩,⟨Z895,(zp true [11,59] [32] 0 1 (by decide)),Z895,Z895⟩,⟨Z1437,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z1437,Z1437⟩,⟨Z2095,(zp false [5,57] [40] 1 0 (by decide)),Z2095,Z2095⟩⟩,⟨⟨Z305,(m.conC 9 (by decide)),(zp false [17,24,27] [] 0 0 (by decide)),Z305⟩,⟨Z1032,(zp true [35,55] [32] 0 1 (by decide)),Z1032,Z1032⟩,⟨Z1599,(zp true [19,38,55] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 25 4 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨(R u87 Z1188 87),(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1781,(R (zp true [25,35,37] [] 0 0 (by decide)) u90 90),Z1781,Z1781⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R u127 (zu 54 1 [55,52,62] (by decide)) 127),(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.1.2⟩,⟨(R u78 Z700 78),(zb 54 5 (by decide)),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1330,(zp true [11,26,59] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨Z2032,(zp true [31,38,55] [] 0 0 (by decide)),Z2032,Z2032⟩⟩,⟨⟨Z184,(R u127 bk107.2.2.2.1.1 127),(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),Z184⟩,⟨Z936,(zp true [19,55] [32] 0 1 (by decide)),Z936,Z936⟩,⟨(R Z1465 u90 90),(zp true [14,31,35] [] 0 0 (by decide)),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨Z2178,(zp false [20,23] [40] 1 0 (by decide)),Z2178,Z2178⟩⟩,⟨⟨Z344,(zb 7 1 (by decide)),(zp false [17,33,51] [] 0 0 (by decide)),Z344⟩,⟨(R Z1065 u23 23),(zp true [47,55] [32] 0 1 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1625,(zp true [21,26,59] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk109.1.2.1.1.2,(zp false [3,24,39] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨(R u78 Z486 78),(m.conC 5 (by decide)),(zp false [27,29,51] [] 0 0 (by decide)),(R u78 Z486 78)⟩,⟨Z1214,(zp true [7,31,38] [] 0 0 (by decide)),Z1214,Z1214⟩,⟨Z1849,(R (zp true [25,47,59] [] 0 0 (by decide)) u90 90),Z1849,Z1849⟩,⟨bk113.2.1.2.1.1,(zp false [5,20,29] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zu 55 0 [54,39,23] (by decide)),(zp false [9,20,29] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨(R Z747 u16 16),(zb 59 3 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1391,(zp true [11,35,38] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨Z2058,(zp true [35,41,55] [] 0 0 (by decide)),Z2058,Z2058⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128),(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),bk65.2.2.1.1.2.1⟩,⟨Z992,(R (zp true [25,26] [32] 0 1 (by decide)) u90 90),Z992,Z992⟩,⟨Z1500,(zp true [14,37,55] [] 0 0 (by decide)),Z1500,Z1500⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,5,6] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩⟩,⟨⟨(R Z378 u16 16),(zb 14 1 (by decide)),(zp false [20,23,29] [] 0 0 (by decide)),(R Z378 u16 16)⟩,⟨Z1112,(zp true [7,14,31] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1657,(zp true [21,35,41] [] 0 0 (by decide)),Z1657,Z1657⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 35 2 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),bk107.1.1.1.1.2.2⟩,⟨(R u87 Z1230 87),(zp true [7,38,47] [] 0 0 (by decide)),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z1879,(zp true [26,38,47] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2653,(zp false [5,24,29] [] 0 0 (by decide)),Z2653,Z2653⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zl 55 1 [54,51,63,39,23] (by decide)) u128 128),(zp false [9,29,39] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨(R u78 Z807 78),(zp true [7,41] [32] 0 1 (by decide)),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1419,(zp true [14,19,21] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨Z2079,(zp true [38,55,59] [] 0 0 (by decide)),Z2079,Z2079⟩⟩,⟨⟨Z270,(R u127 (R (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) u125 125) 127),(zp false [17,20,24] [] 0 0 (by decide)),Z270⟩,⟨Z1016,(zp true [28,35] [32] 0 1 (by decide)),Z1016,Z1016⟩,⟨(R (R Z1544 u14 14) u62 62),(zp true [19,21,38] [] 0 0 (by decide)),(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩⟩,⟨⟨Z394,(zb 18 5 (by decide)),(zp false [20,30,39] [] 0 0 (by decide)),Z394⟩,⟨(R u118 Z1139 118),(zp true [7,21,26] [] 0 0 (by decide)),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1731,(R (zp true [25,26,55] [] 0 0 (by decide)) u90 90),Z1731,Z1731⟩,⟨bk113.1.1.2.2.1,(zp false [5,9,23] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R Z590 u16 16),(zb 41 3 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1276,(zp true [11,14,55] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨bk109.1.1.2.2.2.1,(zp true [28,35,38] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2677,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),Z2677,Z2677⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R u126 (R u118 (zu 53 1 [55,61,21] (by decide)) 118) 126),(zp false [6,29,51] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨bk45.1.1.2.1.1,(zb 48 2 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1317,(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),Z1317,Z1317⟩,⟨(R u118 Z1985 118),(zp true [31,35,38] [] 0 0 (by decide)),(R u118 Z1985 118),(R u118 Z1985 118)⟩⟩,⟨⟨Z172,(R u126 (zu 57 1 [59,61,41] (by decide)) 126),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z172⟩,⟨Z901,(zp true [14,31] [32] 0 1 (by decide)),Z901,Z901⟩,⟨Z1447,(R (zp true [14,25,59] [] 0 0 (by decide)) u90 90),Z1447,Z1447⟩,⟨Z2100,(zp false [9,20] [40] 1 0 (by decide)),Z2100,Z2100⟩⟩,⟨⟨(R Z323 u23 23),(zb 3 1 (by decide)),(zp false [17,27,29] [] 0 0 (by decide)),(R Z323 u23 23)⟩,⟨Z1036,(zp true [37,55] [32] 0 1 (by decide)),Z1036,Z1036⟩,⟨(R u127 Z1605 127),(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨bk45.1.2.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨Z455,(zb 26 4 (by decide)),(zp false [23,39,57] [] 0 0 (by decide)),Z455⟩,⟨(R u87 Z1192 87),(zp true [7,26,47] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨bk43.1.1.2.2.2.2,(R (zp true [25,35,55] [] 0 0 (by decide)) u90 90),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.2.1.1.1.1,(zp false [5,17,29] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R u87 (zu 54 1 [55,38,22] (by decide)) 87),(zp false [9,17,23] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R u78 Z708 78),(zb 57 0 (by decide)),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1365,(zp true [11,28,38] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R Z2046 u111 111),(zp true [31,47,55] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩⟩,⟨⟨Z188,(m.sepC 59 (by decide)),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),Z188⟩,⟨Z960,(zp true [21,26] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1471,(zp true [14,31,47] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨Z2201,(zp false [20,30] [40] 1 0 (by decide)),Z2201,Z2201⟩⟩,⟨⟨Z354,(zb 9 0 (by decide)),(zp false [18,23,29] [] 0 0 (by decide)),Z354⟩,⟨(R u87 Z1083 87),(zp true [7,11,21] [] 0 0 (by decide)),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1630,(zp true [21,28,41] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk45.2.1.2.2.1,(zp false [3,27,33] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z500,(zb 31 3 (by decide)),(zp false [27,30,57] [] 0 0 (by decide)),Z500⟩,⟨Z1218,(zp true [7,31,59] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z1858,(zp true [26,28,55] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,20,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R u64 (zu 55 0 [63,39,23] (by decide)) 64),(zp false [9,23,27] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨Z752,(m.conC 1 (by decide)),Z752,Z752⟩,⟨Z1398,(zp true [11,37,38] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨Z2062,(zp true [37,38,41] [] 0 0 (by decide)),Z2062,Z2062⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zl 59 1 [58,63,51,43,27] (by decide)) u128 128),(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.2.2⟩,⟨Z997,(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),Z997,Z997⟩,⟨(R Z1514 u125 125),(zp true [14,38,59] [] 0 0 (by decide)),(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨bk107.2.1.1.1.1,(zp false [3,5,27] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩⟩,⟨⟨Z382,(zb 14 5 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),Z382⟩,⟨Z1126,(zp true [7,14,41] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z1665,(zp true [21,37,59] [] 0 0 (by decide)),Z1665,Z1665⟩,⟨bk49.1.1.1.1.1,(zp false [3,39,57] [] 0 0 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 37 1 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨(R u87 Z1236 87),(zp true [7,41,55] [] 0 0 (by decide)),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z1885,(zp true [26,41,55] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2664,(zp false [5,29,30] [] 0 0 (by decide)),Z2664,Z2664⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,bk49.2.2.2.1.1,(zp false [9,30,39] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨(R u78 Z817 78),(zp true [11,14] [32] 0 1 (by decide)),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1423,(zp true [14,21,31] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨Z2083,(zp false [20] [40,46] 1 0 (by decide)),Z2083,Z2083⟩⟩,⟨⟨Z276,(R u64 (zu 63 0 [55,47,31] (by decide)) 64),(zp false [17,20,39] [] 0 0 (by decide)),Z276⟩,⟨Z1020,(zp true [28,59] [32] 0 1 (by decide)),Z1020,Z1020⟩,⟨(R u126 Z1549 126),(zp true [19,21,59] [] 0 0 (by decide)),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨Z398,(zb 20 3 (by decide)),(zp false [20,39,51] [] 0 0 (by decide)),Z398⟩,⟨(R u87 Z1176 87),(zp true [7,21,38] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1749,(R (zp true [25,28,37] [] 0 0 (by decide)) u90 90),Z1749,Z1749⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,9,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z594,(zb 42 2 (by decide)),Z594,Z594⟩,⟨Z1293,(zp true [11,19,38] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z1950,(zp true [28,35,59] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨Z2681,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),Z2681,Z2681⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R u126 (R u118 (zu 53 1 [61,37,21] (by decide)) 118) 126),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.2.1⟩,⟨(R u109 (R u78 Z651 78) 109),(zb 51 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1321,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),Z1321,Z1321⟩,⟨Z2006,(zp true [31,35,59] [] 0 0 (by decide)),Z2006,Z2006⟩⟩,⟨⟨Z176,(m.sepC 58 (by decide)),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z176⟩,⟨Z907,(zp true [14,41] [32] 0 1 (by decide)),Z907,Z907⟩,⟨Z1457,(zp true [14,26,41] [] 0 0 (by decide)),Z1457,Z1457⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩⟩,⟨⟨Z331,(zb 4 1 (by decide)),(zp false [17,29,30] [] 0 0 (by decide)),Z331⟩,⟨Z1040,(zp true [38,55] [32] 0 1 (by decide)),Z1040,Z1040⟩,⟨Z1610,(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),Z1610,Z1610⟩,⟨bk45.1.2.2.1.2.1,(zp false [3,20,33] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩⟩,⟨⟨Z469,(zb 28 1 (by decide)),(zp false [24,27,57] [] 0 0 (by decide)),Z469⟩,⟨(R u87 Z1196 87),(zp true [7,28,35] [] 0 0 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R u127 (R u87 (zu 54 1 [50,62,22] (by decide)) 87) 127),(zp false [9,17,39] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨(R u78 Z718 78),(zb 57 4 (by decide)),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1382,(zp true [11,28,59] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨Z2050,(zp true [35,37,41] [] 0 0 (by decide)),Z2050,Z2050⟩⟩,⟨⟨Z192,(zu 59 0 [57,51,27] (by decide)),(R (zp false [15,24,27] [] 0 0 (by decide)) u16 16),Z192⟩,⟨(R u87 Z969 87),(zp true [21,31] [32] 0 1 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1484,(zp true [14,35,38] [] 0 0 (by decide)),Z1484,Z1484⟩,⟨(R Z2206 u110 110),(zp false [20,54] [40] 1 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩⟩,⟨⟨Z360,(zb 9 4 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),Z360⟩,⟨Z1097,(zp true [7,11,37] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨(R u64 Z1638 64),(zp true [21,31,35] [] 0 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2435,(zp false [3,29,33] [] 0 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 33 0 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨(R Z1222 u23 23),(zp true [7,35,47] [] 0 0 (by decide)),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z1864,(zp true [26,31,38] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨Z2645,(zp false [5,23,27] [] 0 0 (by decide)),Z2645,Z2645⟩⟩⟩,⟨⟨⟨Z87,(R u118 (zu 55 1 [54,53,23] (by decide)) 118),(zp false [9,24,27] [] 0 0 (by decide)),Z87⟩,⟨(R Z772 u111 111),(zp true [7,11] [32] 0 1 (by decide)),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1410,(zp true [11,37,59] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨Z2066,(zp true [37,41,47] [] 0 0 (by decide)),Z2066,Z2066⟩⟩,⟨⟨Z244,(R u126 (R u118 (zu 61 1 [57,53,29] (by decide)) 118) 126),(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),Z244⟩,⟨Z1001,(R (zp true [25,59] [32] 0 0 (by decide)) u90 90),Z1001,Z1001⟩,⟨Z1519,(zp true [14,47,59] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk107.1.2.2.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨Z386,(zb 17 3 (by decide)),(zp false [20,27,29] [] 0 0 (by decide)),Z386⟩,⟨(R u118 Z1130 118),(zp true [7,19,21] [] 0 0 (by decide)),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R Z1675 u128 128),(zp true [21,41,47] [] 0 0 (by decide)),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨bk49.1.1.2.2.2.2,(zp false [5,6,23] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z567,(zb 38 1 (by decide)),Z567,Z567⟩,⟨Z1246,(zp true [7,55,59] [] 0 0 (by decide)),Z1246,Z1246⟩,⟨Z1889,(zp true [28,31,35] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2669,(zp false [5,29,54] [] 0 0 (by decide)),Z2669,Z2669⟩⟩⟩,⟨⟨⟨Z150,(m.sepC 57 (by decide)),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z150⟩,⟨Z821,(zp true [11,28] [32] 0 1 (by decide)),Z821,Z821⟩,⟨Z1427,(zp true [14,21,47] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨Z2087,(zp false [3,39] [40] 0 0 (by decide)),Z2087,Z2087⟩⟩,⟨⟨Z285,(m.conC 1 (by decide)),(zp false [17,23,24] [] 0 0 (by decide)),Z285⟩,⟨Z1024,(zp true [31,41] [32] 0 1 (by decide)),Z1024,Z1024⟩,⟨(R u126 (R u78 Z1561 78) 126),(R (zp true [19,25,55] [] 0 0 (by decide)) u90 90),(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩⟩,⟨⟨Z402,(zb 23 1 (by decide)),(zp false [23,24,39] [] 0 0 (by decide)),Z402⟩,⟨(R u87 Z1180 87),(zp true [7,21,59] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1768,(R (zp true [25,28,59] [] 0 0 (by decide)) u90 90),Z1768,Z1768⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z603,(zb 44 1 (by decide)),Z603,Z603⟩,⟨(R (R Z1304 u81 81) u90 90),(zp true [11,21,26] [] 0 0 (by decide)),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z1965,(zp true [28,37,59] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R u118 bk113.2.2.1.1.1 118),(zp false [6,18,39] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.1 118),(R u118 bk113.2.2.1.1.1 118)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zu 54 0 [55,50,38] (by decide)),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.2.1⟩,⟨bk109.1.1.1.1.2,(zb 54 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1325,(zp true [11,26,31] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2021,(zp true [31,37,55] [] 0 0 (by decide)),Z2021,Z2021⟩⟩,⟨⟨Z180,bk107.2.2.2.2.1.1,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),Z180⟩,⟨(R (R Z931 u81 81) u90 90),(zp true [19,21] [32] 0 1 (by decide)),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R Z1461 u90 90),(zp true [14,28,37] [] 0 0 (by decide)),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨Z2155,(zp false [17,29] [40] 1 0 (by decide)),Z2155,Z2155⟩⟩,⟨⟨Z335,(zb 5 4 (by decide)),(zp false [17,29,54] [] 0 0 (by decide)),Z335⟩,⟨Z1051,(zp true [41,55] [32] 0 1 (by decide)),Z1051,Z1051⟩,⟨(R u87 Z1615 87),(zp true [21,26,31] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,23,29] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨(R Z480 u14 14),(zb 30 0 (by decide)),(zp false [24,39,57] [] 0 0 (by decide)),(R Z480 u14 14)⟩,⟨(R u87 Z1200 87),(zp true [7,28,55] [] 0 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1837,(R (zp true [25,38,59] [] 0 0 (by decide)) u90 90),Z1837,Z1837⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,18,39] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R u64 (zu 55 0 [54,51,63] (by decide)) 64),(zp false [9,18,29] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R (R u78 Z722 78) u110 110),(zb 59 0 (by decide)),(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨Z1387,(zp true [11,31,41] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨Z2054,(zp true [35,38,41] [] 0 0 (by decide)),Z2054,Z2054⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zu 59 1 [58,51,27] (by decide)),(R (zp false [15,27,29] [] 0 0 (by decide)) u16 16),bk1.2.2.1.1.2.2⟩,⟨(R Z986 u81 81),(zp true [21,55] [32] 0 1 (by decide)),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1493,(zp true [14,35,59] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk43.1.2.2.2.1.1,(zp false [24,27] [40] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩⟩,⟨⟨Z369,(zb 11 3 (by decide)),(zp false [18,29,57] [] 0 0 (by decide)),Z369⟩,⟨Z1103,(zp true [7,11,59] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1652,(zp true [21,31,47] [] 0 0 (by decide)),Z1652,Z1652⟩,⟨(R (R Z2483 u110 110) u111 111),(zp false [3,29,57] [] 0 0 (by decide)),(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 33 4 (by decide)),(zp false [29,33,57] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨(R Z1226 u23 23),(zp true [7,37,41] [] 0 0 (by decide)),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z1874,(zp true [26,31,59] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨Z2649,(zp false [5,23,39] [] 0 0 (by decide)),Z2649,Z2649⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(R u118 (zu 55 1 [53,51,39] (by decide)) 118),(zp false [9,27,29] [] 0 0 (by decide)),bk1.2.1.2.1.2.1⟩,⟨(R Z776 u111 111),(zp true [7,31] [32] 0 1 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1415,(zp true [11,41,55] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨Z2074,(zp true [37,55,59] [] 0 0 (by decide)),Z2074,Z2074⟩⟩,⟨⟨Z260,(R (R u127 (R (zl 62 1 [63,60,58,54,30] (by decide)) u125 125) 127) u128 128),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z260⟩,⟨Z1005,(zp true [26,47] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨Z1530,(zp true [19,21,28] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [3,6,30] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨Z390,(zb 18 1 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),Z390⟩,⟨(R u118 Z1134 118),(zp true [7,19,47] [] 0 0 (by decide)),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [21,47,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,6,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R Z586 u16 16),(zb 39 4 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1260,(zp true [11,14,35] [] 0 0 (by decide)),Z1260,Z1260⟩,⟨bk109.1.1.2.1.1,(zp true [28,31,47] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2673,(zp false [6,9,29] [] 0 0 (by decide)),Z2673,Z2673⟩⟩⟩,⟨⟨⟨Z159,(R (zl 57 0 [56,59,61,49,41] (by decide)) u62 62),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z159⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,38] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1432,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z1432,Z1432⟩,⟨Z2091,(zp false [5,20] [40] 1 0 (by decide)),Z2091,Z2091⟩⟩,⟨⟨(R u78 Z293 78),(zb 0 4 (by decide)),(zp false [17,23,33] [] 0 0 (by decide)),(R u78 Z293 78)⟩,⟨Z1028,(zp true [35,37] [32] 0 1 (by decide)),Z1028,Z1028⟩,⟨Z1575,(zp true [19,31,47] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,17,23] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩⟩,⟨⟨Z406,(zb 24 2 (by decide)),(zp false [23,27,57] [] 0 0 (by decide)),Z406⟩,⟨(R u87 Z1184 87),(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1775,(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),Z1775,Z1775⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z610,(zb 47 1 (by decide)),Z610,Z610⟩,⟨Z1309,(zp true [11,21,37] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨Z1970,(zp true [28,38,59] [] 0 0 (by decide)),Z1970,Z1970⟩,⟨(R u126 (R u118 Z2762 118) 126),(zp false [6,23,24] [] 0 0 (by decide)),(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(R u126 (R u118 (zu 53 1 [55,49,61] (by decide)) 118) 126),(zp false [6,29,30] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨Z616,(zb 47 5 (by decide)),Z616,Z616⟩,⟨Z1314,(zp true [11,21,59] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨(R u118 Z1979 118),(zp true [28,47,59] [] 0 0 (by decide)),(R u118 Z1979 118),(R u118 Z1979 118)⟩⟩,⟨⟨Z165,(R u126 (zu 57 1 [56,59,61] (by decide)) 126),(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Z165⟩,⟨Z896,(zp true [14,21] [32] 0 1 (by decide)),Z896,Z896⟩,⟨Z1439,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1439,Z1439⟩,⟨Z2096,(zp false [6,20] [40] 1 0 (by decide)),Z2096,Z2096⟩⟩,⟨⟨Z309,(m.conC 10 (by decide)),(zp false [17,24,29] [] 0 0 (by decide)),Z309⟩,⟨Z1033,(zp true [35,59] [32] 0 1 (by decide)),Z1033,Z1033⟩,⟨(R u87 Z1600 87),(zp true [19,47,55] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk107.2.2.1.1.1,(zp false [3,17,51] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 26 0 (by decide)),(zp false [23,29,57] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨(R u87 Z1189 87),(R (zp true [7,25,59] [] 0 0 (by decide)) u90 90),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1782,(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),Z1782,Z1782⟩,⟨(R u118 bk113.1.2.2.2.2.1 118),(zp false [5,17,23] [] 0 0 (by decide)),(R u118 bk113.1.2.2.2.2.1 118),(R u118 bk113.1.2.2.2.2.1 118)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R u127 (zu 54 1 [55,50,62] (by decide)) 127),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.1⟩,⟨(R u78 Z702 78),(zb 55 0 (by decide)),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1360,(zp true [11,28,31] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2038,(zp true [31,38,59] [] 0 0 (by decide)),Z2038,Z2038⟩⟩,⟨⟨Z185,(R u127 bk107.2.2.2.2.2.2 127),(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),Z185⟩,⟨(R Z957 u23 23),(zp true [19,59] [32] 0 1 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1466,(zp true [14,31,37] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨Z2179,(zp false [20,24] [40] 1 0 (by decide)),Z2179,Z2179⟩⟩,⟨⟨(R u87 Z345 87),(zb 7 2 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),(R u87 Z345 87)⟩,⟨Z1067,(zp true [47,59] [32] 0 1 (by decide)),Z1067,Z1067⟩,⟨Z1626,(zp true [21,28,31] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(zp false [3,24,57] [] 0 0 (by decide)),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R u78 Z492 78),(zb 31 0 (by decide)),(zp false [27,29,54] [] 0 0 (by decide)),(R u78 Z492 78)⟩,⟨Z1215,(zp true [7,31,41] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z1850,(R (zp true [25,55,59] [] 0 0 (by decide)) u90 90),Z1850,Z1850⟩,⟨bk113.2.1.1.2.1,(zp false [5,20,30] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R u64 (zu 55 0 [51,63,39] (by decide)) 64),(zp false [9,20,54] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R Z748 u16 16),(zb 59 4 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1392,(zp true [11,35,41] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨Z2059,(zp true [35,41,59] [] 0 0 (by decide)),Z2059,Z2059⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zl 59 1 [58,57,63,51,27] (by decide)) u128 128),(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),bk65.2.2.1.1.2.2⟩,⟨Z993,(R (zp true [25,28] [32] 0 1 (by decide)) u90 90),Z993,Z993⟩,⟨Z1503,(zp true [14,37,59] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨(R u43 Z2225 43),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R Z379 u16 16),(zb 14 2 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),(R Z379 u16 16)⟩,⟨(R Z1121 u54 54),(zp true [7,14,35] [] 0 0 (by decide)),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1659,(zp true [21,35,55] [] 0 0 (by decide)),Z1659,Z1659⟩,⟨bk49.1.1.1.2.1,(zp false [3,33,51] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 35 3 (by decide)),(zp false [29,54,57] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨(R u87 Z1232 87),(zp true [7,38,55] [] 0 0 (by decide)),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z1880,(zp true [26,38,55] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2654,(zp false [5,24,57] [] 0 0 (by decide)),Z2654,Z2654⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.sepC 56 (by decide)),(zp false [9,29,51] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨(R u78 Z814 78),(zp true [7,47] [32] 0 1 (by decide)),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1420,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z1420,Z1420⟩,⟨Z2080,(zp true [41,47,55] [] 0 0 (by decide)),Z2080,Z2080⟩⟩,⟨⟨(R Z272 u14 14),(R u64 (zu 63 0 [59,55,47] (by decide)) 64),(zp false [17,20,27] [] 0 0 (by decide)),(R Z272 u14 14)⟩,⟨Z1017,(zp true [28,38] [32] 0 1 (by decide)),Z1017,Z1017⟩,⟨(R (R Z1545 u14 14) u62 62),(zp true [19,21,41] [] 0 0 (by decide)),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨Z395,(zb 20 0 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),Z395⟩,⟨(R u118 Z1140 118),(zp true [7,21,28] [] 0 0 (by decide)),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1742,(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),Z1742,Z1742⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,9,24] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R Z591 u16 16),(zb 41 4 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1278,(zp true [11,14,59] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨bk109.1.2.1.1.1,(zp true [28,35,41] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2678,(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),Z2678,Z2678⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(R u118 (zu 53 1 [55,37,21] (by decide)) 118),(zp false [6,29,54] [] 0 0 (by decide)),bk1.1.1.2.2.1.2⟩,⟨bk45.1.1.1.2.2.2,(zb 48 3 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1318,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),Z1318,Z1318⟩,⟨(R u118 Z1988 118),(zp true [31,35,41] [] 0 0 (by decide)),(R u118 Z1988 118),(R u118 Z1988 118)⟩⟩,⟨⟨Z173,(zu 57 1 [59,49,41] (by decide)),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z173⟩,⟨Z904,(zp true [14,35] [32] 0 1 (by decide)),Z904,Z904⟩,⟨Z1448,(zp true [14,26,31] [] 0 0 (by decide)),Z1448,Z1448⟩,⟨Z2101,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z2101,Z2101⟩⟩,⟨⟨Z328,(zb 3 2 (by decide)),(zp false [17,27,30] [] 0 0 (by decide)),Z328⟩,⟨Z1037,(zp true [37,59] [32] 0 1 (by decide)),Z1037,Z1037⟩,⟨(R u127 (R u87 Z1607 87) 127),(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨bk45.2.1.1.1.1,(zp false [3,20,23] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨Z459,(zb 27 0 (by decide)),(zp false [24,27,29] [] 0 0 (by decide)),Z459⟩,⟨(R u87 Z1193 87),(zp true [7,26,55] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,17,30] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R u127 (zu 54 1 [52,62,38] (by decide)) 127),(zp false [9,17,24] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨(R u78 Z709 78),(zb 57 1 (by decide)),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1367,(zp true [11,28,41] [] 0 0 (by decide)),Z1367,Z1367⟩,⟨(R Z2047 u111 111),(zp true [31,47,59] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩⟩,⟨⟨Z189,(R u64 (zu 59 0 [58,63,51] (by decide)) 64),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Z189⟩,⟨(R Z962 u23 23),(zp true [21,28] [32] 0 1 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1473,(zp true [14,31,55] [] 0 0 (by decide)),Z1473,Z1473⟩,⟨(R Z2202 u110 110),(zp false [20,33] [40] 1 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩⟩,⟨⟨Z356,(zb 9 1 (by decide)),(zp false [18,24,29] [] 0 0 (by decide)),Z356⟩,⟨(R Z1093 u81 81),(R (zp true [7,11,25] [] 0 0 (by decide)) u90 90),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u64 Z1632 64),(zp true [21,28,47] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,27,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨(R u78 Z503 78),(zb 31 4 (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),(R u78 Z503 78)⟩,⟨Z1219,(zp true [7,35,37] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨Z1859,(zp true [26,28,59] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2626,(zp false [5,20,54] [] 0 0 (by decide)),Z2626,Z2626⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zl 55 0 [54,53,51,39,23] (by decide)) u54 54),(zp false [9,23,29] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z756,(m.conC 7 (by decide)),Z756,Z756⟩,⟨Z1400,(zp true [11,37,41] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨Z2063,(zp true [37,38,47] [] 0 0 (by decide)),Z2063,Z2063⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zl 59 1 [57,63,51,43,27] (by decide)) u128 128),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk65.2.2.2.1.1⟩,⟨Z998,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),Z998,Z998⟩,⟨(R Z1515 u125 125),(zp true [14,41,55] [] 0 0 (by decide)),(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,5,29] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨Z383,(zb 17 0 (by decide)),(zp false [20,24,27] [] 0 0 (by decide)),Z383⟩,⟨Z1127,(zp true [7,14,47] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨Z1668,(zp true [21,38,47] [] 0 0 (by decide)),Z1668,Z1668⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 37 3 (by decide)),(zp false [30,39,57] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨Z1238,(zp true [7,41,59] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨Z1886,(zp true [26,47,55] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2665,(zp false [5,29,33] [] 0 0 (by decide)),Z2665,Z2665⟩⟩⟩,⟨⟨⟨Z139,bk113.2.2.2.1.2.1,(zp false [9,33,39] [] 0 0 (by decide)),Z139⟩,⟨(R u78 Z818 78),(zp true [11,21] [32] 0 1 (by decide)),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1424,(zp true [14,21,35] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨Z2084,(zp false [3,20] [40] 1 0 (by decide)),Z2084,Z2084⟩⟩,⟨⟨(R u78 Z281 78),(zb 0 0 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),(R u78 Z281 78)⟩,⟨Z1021,(zp true [31,35] [32] 0 1 (by decide)),Z1021,Z1021⟩,⟨(R u78 Z1553 78),(R (zp true [19,25,26] [] 0 0 (by decide)) u90 90),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩⟩,⟨⟨Z399,(zb 20 5 (by decide)),(zp false [20,39,57] [] 0 0 (by decide)),Z399⟩,⟨(R u87 Z1177 87),(zp true [7,21,41] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1754,(R (zp true [25,28,38] [] 0 0 (by decide)) u90 90),Z1754,Z1754⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z597,(zb 42 3 (by decide)),Z597,Z597⟩,⟨Z1296,(zp true [11,19,41] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨Z1956,(zp true [28,37,38] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨bk49.2.2.1.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R u118 (zl 53 1 [52,55,49,37,21] (by decide)) 118),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.1⟩,⟨(R u109 (R u78 Z653 78) 109),(zb 51 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1322,(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),Z1322,Z1322⟩,⟨Z2017,(zp true [31,37,38] [] 0 0 (by decide)),Z2017,Z2017⟩⟩,⟨⟨Z177,bk43.2.2.2.1.2.1,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),Z177⟩,⟨Z908,(zp true [14,47] [32] 0 1 (by decide)),Z908,Z908⟩,⟨Z1458,(zp true [14,26,55] [] 0 0 (by decide)),Z1458,Z1458⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [17,20] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩⟩,⟨⟨(R u87 Z332 87),(zb 5 0 (by decide)),(zp false [17,29,33] [] 0 0 (by decide)),(R u87 Z332 87)⟩,⟨Z1041,(zp true [38,59] [32] 0 1 (by decide)),Z1041,Z1041⟩,⟨(R u127 Z1611 127),(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨bk45.1.2.1.2.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨Z473,(zb 29 0 (by decide)),(zp false [24,29,33] [] 0 0 (by decide)),Z473⟩,⟨(R u87 Z1197 87),(zp true [7,28,37] [] 0 0 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [25,37,55] [] 0 0 (by decide)) u90 90),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.2.1.2.2,(zp false [5,17,54] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R u87 (zu 54 1 [50,38,22] (by decide)) 87),(zp false [9,17,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨(R (R u78 Z719 78) u110 110),(zb 57 5 (by decide)),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1383,(zp true [11,31,35] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2051,(zp true [35,37,47] [] 0 0 (by decide)),Z2051,Z2051⟩⟩,⟨⟨Z193,(R u64 (zu 59 0 [63,51,27] (by decide)) 64),(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),Z193⟩,⟨Z970,(zp true [21,35] [32] 0 1 (by decide)),Z970,Z970⟩,⟨Z1487,(zp true [14,35,41] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk43.1.2.2.2.2.2,(zp false [20,57] [40] 1 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩⟩,⟨⟨Z363,(zb 11 0 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),Z363⟩,⟨Z1098,(zp true [7,11,38] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨(R u64 Z1640 64),(zp true [21,31,37] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R Z2457 u16 16),(zp false [3,29,39] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zb 33 1 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),bk43.1.1.1.1.2.1⟩,⟨(R Z1223 u23 23),(zp true [7,35,55] [] 0 0 (by decide)),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z1866,(zp true [26,31,41] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2646,(zp false [5,23,29] [] 0 0 (by decide)),Z2646,Z2646⟩⟩⟩,⟨⟨⟨Z88,(zu 55 1 [54,51,39] (by decide)),(zp false [9,24,29] [] 0 0 (by decide)),Z88⟩,⟨(R Z773 u111 111),(zp true [7,14] [32] 0 1 (by decide)),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1411,(zp true [11,38,41] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨Z2067,(zp true [37,41,55] [] 0 0 (by decide)),Z2067,Z2067⟩⟩,⟨⟨Z247,(R (R u126 (R (R (zl 61 1 [60,63,57,45,29] (by decide)) u110 110) u125 125) 126) u128 128),(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),Z247⟩,⟨Z1002,(R (zp true [25,59] [32] 0 1 (by decide)) u90 90),Z1002,Z1002⟩,⟨Z1520,(zp true [14,55,59] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨Z387,(zb 17 4 (by decide)),(zp false [20,27,57] [] 0 0 (by decide)),Z387⟩,⟨(R u118 Z1131 118),(zp true [7,19,31] [] 0 0 (by decide)),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z1677 u128 128),(zp true [21,41,55] [] 0 0 (by decide)),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨bk49.1.1.2.2.2.1,(zp false [5,6,29] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z573,(zb 38 2 (by decide)),Z573,Z573⟩,⟨Z1253,(zp true [11,14,21] [] 0 0 (by decide)),Z1253,Z1253⟩,⟨Z1890,(zp true [28,31,37] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2670,(zp false [5,29,57] [] 0 0 (by decide)),Z2670,Z2670⟩⟩⟩,⟨⟨⟨Z152,(zu 57 0 [56,59,41] (by decide)),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z152⟩,⟨Z828,(zp true [11,31] [32] 0 1 (by decide)),Z828,Z828⟩,⟨Z1428,(zp true [14,21,55] [] 0 0 (by decide)),Z1428,Z1428⟩,⟨Z2088,(zp false [3,39] [40] 1 0 (by decide)),Z2088,Z2088⟩⟩,⟨⟨(R u78 Z287 78),(zb 0 2 (by decide)),(zp false [17,23,27] [] 0 0 (by decide)),(R u78 Z287 78)⟩,⟨Z1025,(zp true [31,47] [32] 0 1 (by decide)),Z1025,Z1025⟩,⟨(R u126 (R u78 Z1565 78) 126),(R (zp true [19,25,59] [] 0 0 (by decide)) u90 90),(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨Z403,(zb 23 2 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),Z403⟩,⟨(R u87 Z1181 87),(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1770,(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),Z1770,Z1770⟩,⟨bk49.1.2.1.2.1,(R (zp false [5,15,27] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z605,(zb 44 5 (by decide)),Z605,Z605⟩,⟨(R (R Z1305 u81 81) u90 90),(zp true [11,21,28] [] 0 0 (by decide)),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R Z1966 u54 54),(zp true [28,38,41] [] 0 0 (by decide)),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨bk113.2.2.1.2.2.2,(zp false [6,20,23] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (R (zl 54 0 [55,52,50,62,22] (by decide)) u23 23) u63 63),(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.2.2⟩,⟨bk109.1.1.1.1.1,(zb 54 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1326,(zp true [11,26,38] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨Z2022,(zp true [31,37,59] [] 0 0 (by decide)),Z2022,Z2022⟩⟩,⟨⟨Z181,(R u127 bk107.2.2.2.2.1.2 127),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z181⟩,⟨(R Z932 u81 81),(zp true [19,28] [32] 0 1 (by decide)),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1462 u90 90),(zp true [14,28,41] [] 0 0 (by decide)),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨Z2175,(zp false [17,39] [40] 1 0 (by decide)),Z2175,Z2175⟩⟩,⟨⟨(R u87 Z336 87),(zb 6 1 (by decide)),(zp false [17,29,57] [] 0 0 (by decide)),(R u87 Z336 87)⟩,⟨Z1062,(zp true [41,59] [32] 0 1 (by decide)),Z1062,Z1062⟩,⟨(R u127 (R u87 Z1616 87) 127),(zp true [21,26,35] [] 0 0 (by decide)),(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨(R u45 Z2312 45),(zp false [3,23,39] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z481 u14 14),(zb 30 1 (by decide)),(zp false [27,29,30] [] 0 0 (by decide)),(R Z481 u14 14)⟩,⟨Z1201,(zp true [7,28,59] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z1840,(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),Z1840,Z1840⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,20,23] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zu 55 0 [54,51,23] (by decide)),(zp false [9,20,23] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R (R u78 Z723 78) u110 110),(zb 59 1 (by decide)),(R (R u78 Z723 78) u110 110),(R (R u78 Z723 78) u110 110)⟩,⟨Z1388,(zp true [11,31,47] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨Z2055,(zp true [35,38,47] [] 0 0 (by decide)),Z2055,Z2055⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zu 59 1 [57,51,43] (by decide)),(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),bk1.2.2.1.2.2.2⟩,⟨Z989,(zp true [21,59] [16] 0 0 (by decide)),Z989,Z989⟩,⟨Z1494,(zp true [14,37,38] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨bk43.1.2.2.1.2.1,(zp false [27,39] [40] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩⟩,⟨⟨Z372,(zb 11 4 (by decide)),(zp false [18,30,39] [] 0 0 (by decide)),Z372⟩,⟨Z1106,(zp true [7,14,21] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1653,(zp true [21,31,55] [] 0 0 (by decide)),Z1653,Z1653⟩,⟨(R (R (R Z2484 u110 110) u111 111) u128 128),(zp false [3,30,33] [] 0 0 (by decide)),(R (R (R Z2484 u110 110) u111 111) u128 128),(R (R (R Z2484 u110 110) u111 111) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 33 5 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),bk107.1.1.1.2.1.1⟩,⟨Z1227,(zp true [7,37,47] [] 0 0 (by decide)),Z1227,Z1227⟩,⟨Z1875,(zp true [26,35,55] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2650,(zp false [5,23,51] [] 0 0 (by decide)),Z2650,Z2650⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R u118 (zu 55 1 [53,51,23] (by decide)) 118),(zp false [9,27,30] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨(R u78 Z804 78),(zp true [7,35] [32] 0 1 (by decide)),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1416,(zp true [11,41,59] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨Z2075,(zp true [38,41,55] [] 0 0 (by decide)),Z2075,Z2075⟩⟩,⟨⟨Z263,(R (R u127 (R (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) u125 125) 127) u128 128),(zp false [17,18,20] [] 0 0 (by decide)),Z263⟩,⟨Z1006,(zp true [26,55] [32] 0 1 (by decide)),Z1006,Z1006⟩,⟨(R Z1540 u14 14),(zp true [19,21,31] [] 0 0 (by decide)),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨Z2242,(zp false [3,6,39] [] 0 0 (by decide)),Z2242,Z2242⟩⟩,⟨⟨Z391,(zb 18 2 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),Z391⟩,⟨(R u118 Z1136 118),(zp true [7,19,55] [] 0 0 (by decide)),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [21,55,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R Z587 u16 16),(zb 41 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1266,(zp true [11,14,37] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨bk109.1.1.2.2.1,(zp true [28,31,55] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2674,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z2674,Z2674⟩⟩⟩,⟨⟨⟨Z160,(R (zl 57 0 [56,59,61,49,25] (by decide)) u62 62),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),Z160⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,41] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1433,(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),Z1433,Z1433⟩,⟨Z2092,(zp false [5,23] [40] 1 0 (by decide)),Z2092,Z2092⟩⟩,⟨⟨Z296,(m.conC 4 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),Z296⟩,⟨Z1029,(zp true [35,38] [32] 0 1 (by decide)),Z1029,Z1029⟩,⟨Z1578,(zp true [19,31,55] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk107.2.1.2.2.2.2,(zp false [3,17,24] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zb 24 3 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),bk1.2.2.2.2.2.1⟩,⟨(R u87 Z1185 87),(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1778,(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),Z1778,Z1778⟩,⟨(R u118 bk113.1.2.2.1.1 118),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R u118 bk113.1.2.2.1.1 118),(R u118 bk113.1.2.2.1.1 118)⟩⟩,⟨⟨Z612,(zb 47 2 (by decide)),Z612,Z612⟩,⟨Z1310,(zp true [11,21,38] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨(R u118 Z1972 118),(zp true [28,41,47] [] 0 0 (by decide)),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u118 Z2764 118),(zp false [6,23,29] [] 0 0 (by decide)),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
