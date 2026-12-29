import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s28770 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 34134096912) (lf 8389847126954032) (lf 3589)) (node (lf 23801976485) (lf 17070110579736) (lf 23801976485) (lf 23801976485)) (node (lf 6020685853485732878) (lf 16521157978164) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 123505) (lf 8597237140579336) (lf 123505) (lf 123505))) (node (node (lf 26879528068) (lf 16518894641206) (lf 26879528068) (lf 26879528068)) (node (lf 8201194005) (lf 17483234322462) (lf 8201194005) (lf 8201194005)) (node (lf 45591) (lf 8953897938382906) (lf 45591) (lf 45591)) (node (lf 33353271) (lf 8597100238495756) (lf 33353271) (lf 33353271))) (node (node (lf 55913093) (lf 12804923349008) (lf 55913093) (lf 55913093)) (node (lf 8202775085) (lf 33318563880) (lf 8202775085) (lf 8202775085)) (node (lf 52837) (lf 14525078206472) (lf 52837) (lf 52837)) (node (lf 26404953579616) (lf 8315763772384276) (lf 26404953579616) (lf 26404953579616))) (node (node (lf 10347921624810502) (lf 17488066179088) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 10890807817) (lf 66649140) (lf 10890807817) (lf 10890807817)) (node (lf 32407670473) (lf 15972895346736) (lf 32407670473) (lf 32407670473)) (node (lf 209815) (lf 6696735304340518) (lf 209815) (lf 209815)))) (node (node (node (lf 99979) (lf 42749982) (lf 8386824543696952) (lf 99979)) (node (lf 31859235493) (lf 34124396568) (lf 31859235493) (lf 31859235493)) (node (lf 10892384785) (lf 12806282834998) (lf 10892384785) (lf 10892384785)) (node (lf 29676081) (lf 8598061774306312) (lf 29676081) (lf 29676081))) (node (node (lf 72205) (lf 17070121873486) (lf 72205) (lf 72205)) (node (lf 33200369331) (lf 47737896) (lf 33200369331) (lf 33200369331)) (node (lf 111193) (lf 8953350061613128) (lf 111193) (lf 111193)) (node (lf 33485089513) (lf 8316587332369420) (lf 33485089513) (lf 33485089513))) (node (node (lf 15482395) (lf 63504) (lf 15482395) (lf 15482395)) (node (lf 21869721580598) (lf 13766999697452) (lf 21869721580598) (lf 21869721580598)) (node (lf 124651) (lf 15349712975884) (lf 124651) (lf 124651)) (node (lf 198933) (lf 7329778860313636) (lf 198933) (lf 198933))) (node (node (lf 14105727527) (lf 32526360) (lf 14105727527) (lf 14105727527)) (node (lf 29180138121) (lf 52478024) (lf 29180138121) (lf 29180138121)) (node (lf 62773995) (lf 5990982246471688) (lf 62773995) (lf 62773995)) (node (lf 214359) (lf 8597928361883686) (lf 214359) (lf 214359)))) (node (node (node (lf 51712645) (lf 42778664) (lf 8389848737566780) (lf 51712645)) (node (lf 20905766180880) (lf 47737886) (lf 20905766180880) (lf 20905766180880)) (node (lf 15192072721) (lf 8742241411588150) (lf 15192072721) (lf 15192072721)) (node (lf 16593398636720) (lf 8595176093132812) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 27686409350) (lf 17488084270200) (lf 27686409350) (lf 27686409350)) (node (lf 16255315497) (lf 32532520) (lf 16255315497) (lf 16255315497)) (node (lf 38427) (lf 8951426721556558) (lf 38427) (lf 38427)) (node (lf 33355323) (lf 8596688190067726) (lf 33355323) (lf 33355323))) (node (node (lf 113341) (lf 24989692944) (lf 113341) (lf 113341)) (node (lf 25550745776) (lf 12804933317676) (lf 25550745776) (lf 25550745776)) (node (lf 30722597) (lf 15348108648484) (lf 30722597) (lf 30722597)) (node (lf 202021) (lf 6626778608066596) (lf 202021) (lf 202021))) (node (node (lf 10492234943190562) (lf 62971928) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 8247326714725514) (lf 32267886676) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 6561611630829422636) (lf 7328538151626760) (lf 6561611630829422636) (lf 6561611630829422636)) (node (lf 199021) (lf 8316179042037802) (lf 199021) (lf 199021)))) (node (node (node (lf 43851399) (lf 54101582) (lf 43851399) (lf 43851399)) (node (lf 8202250803) (lf 16517131430942) (lf 8202250803) (lf 8202250803)) (node (lf 108179) (lf 14181201910842) (lf 108179) (lf 108179)) (node (lf 16271059509) (lf 6204150601765900) (lf 16271059509) (lf 16271059509))) (node (node (lf 9575653213214728) (lf 24979717136) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 25685227187) (lf 16520084232232) (lf 25685227187) (lf 25685227187)) (node (lf 25475669) (lf 17070916956244) (lf 25475669) (lf 25475669)) (node (lf 34291441343) (lf 6274108103346196) (lf 34291441343) (lf 34291441343))) (node (node (lf 85667) (lf 17482160576528) (lf 85667) (lf 85667)) (node (lf 28642216581) (lf 8951422158153772) (lf 28642216581) (lf 28642216581)) (node (lf 29150759) (lf 14523476500522) (lf 29150759) (lf 29150759)) (node (lf 197939) (lf 6697971986495524) (lf 197939) (lf 197939))) (node (node (lf 8199099941) (lf 17479207775256) (lf 8199099941) (lf 8199099941)) (node (lf 29717011085) (lf 14043757704244) (lf 29717011085) (lf 29717011085)) (node (lf 6597710796861000782) (lf 8174200038640648) (lf 6597710796861000782) (lf 6597710796861000782)) (node (lf 201607) (lf 8315767530480688) (lf 201607) (lf 201607))))) (node (node (node (node (lf 9735) (lf 26217568280) (lf 7331017689952306) (lf 9735)) (node (lf 25412589221) (lf 16521157978136) (lf 25412589221) (lf 25412589221)) (node (lf 32132931215) (lf 33317503028) (lf 32132931215) (lf 32132931215)) (node (lf 15195757105) (lf 8175436989231112) (lf 15195757105) (lf 15195757105))) (node (node (lf 71179) (lf 14044994508858) (lf 71179) (lf 71179)) (node (lf 5552520258781471764) (lf 34124382238) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 111315) (lf 8458294947518536) (lf 111315) (lf 111315)) (node (lf 65400503) (lf 6627325142659084) (lf 65400503) (lf 65400503))) (node (node (lf 14430743) (lf 23117977616) (lf 14430743) (lf 14430743)) (node (lf 21723557161004) (lf 24472742956) (lf 21723557161004) (lf 21723557161004)) (node (lf 54887) (lf 14311929716744) (lf 54887) (lf 54887)) (node (lf 207763) (lf 8597651068055572) (lf 207763) (lf 207763))) (node (node (lf 10351222038742022) (lf 24979717144) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 5912387943877872648) (lf 32260022326) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 33481411273) (lf 15971286831160) (lf 33481411273) (lf 33481411273)) (node (lf 202053) (lf 7330466323521574) (lf 202053) (lf 202053)))) (node (node (node (lf 3412485) (lf 51167262) (lf 8601229312710712) (lf 3412485)) (node (lf 8316454742348964) (lf 32526366) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 15192072783) (lf 8950873744513078) (lf 15192072783) (lf 15192072783)) (node (lf 32409246417) (lf 8388192490790920) (lf 32409246417) (lf 32409246417))) (node (node (lf 9434640309031940) (lf 17483244043348) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 25683650215) (lf 54041640) (lf 25683650215) (lf 25683650215)) (node (lf 23374361) (lf 8458432923343948) (lf 23374361) (lf 23374361)) (node (lf 33484559033) (lf 5991532807596046) (lf 33484559033) (lf 33484559033))) (node (node (lf 49100427) (lf 25192464) (lf 49100427) (lf 49100427)) (node (lf 34275686071) (lf 16515789252652) (lf 34275686071) (lf 34275686071)) (node (lf 124579) (lf 14525079779342) (lf 124579) (lf 124579)) (node (lf 211225) (lf 6274522567693348) (lf 211225) (lf 211225))) (node (node (lf 7663276581) (lf 13766999693336) (lf 7663276581) (lf 7663276581)) (node (lf 7614145052117128) (lf 27702369356) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 65920747) (lf 7327988395808776) (lf 65920747) (lf 65920747)) (node (lf 211297) (lf 6626779413372970) (lf 211297) (lf 211297)))) (node (node (node (lf 43330181) (lf 51181608) (lf 43330181) (lf 43330181)) (node (lf 63005356) (lf 63518) (lf 63005356) (lf 63005356)) (node (lf 32401366729) (lf 8953897401511990) (lf 32401366729) (lf 32401366729)) (node (lf 30729779) (lf 6274107029604364) (lf 30729779) (lf 30729779))) (node (node (lf 27686409350) (lf 12304) (lf 27686409350) (lf 27686409350)) (node (lf 16255308313) (lf 24460160040) (lf 16255308313) (lf 16255308313)) (node (lf 113355) (lf 16520355831886) (lf 113355) (lf 113355)) (node (lf 65922747) (lf 6626913094231054) (lf 65922747) (lf 65922747))) (node (node (lf 58030733) (lf 17479744648208) (lf 58030733) (lf 58030733)) (node (lf 104131) (lf 7191378906877996) (lf 104131) (lf 104131)) (node (lf 61196997) (lf 15349182394404) (lf 61196997) (lf 61196997)) (node (lf 197927) (lf 8315628480913444) (lf 197927) (lf 197927))) (node (node (lf 25144153739) (lf 24441808920) (lf 25144153739) (lf 25144153739)) (node (lf 10891856397) (lf 65073248) (lf 10891856397) (lf 10891856397)) (node (lf 32408721069) (lf 6203737748031496) (lf 32408721069) (lf 32408721069)) (node (lf 209261) (lf 8175716430542890) (lf 209261) (lf 209261)))) (node (node (node (lf 70153) (lf 63014512) (lf 70153) (lf 70153)) (node (lf 8201201189) (lf 24989692958) (lf 8201201189) (lf 8201201189)) (node (lf 6128983214411523092) (lf 14593518774330) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 6705727369733253172) (lf 6696731814679564) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 13380115) (lf 26862440464) (lf 13380115) (lf 13380115)) (node (lf 25416263323) (lf 16520352668712) (lf 25416263323) (lf 25416263323)) (node (lf 32815701) (lf 32244818016) (lf 32815701) (lf 32815701)) (node (lf 17556546632894) (lf 8596276678510612) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 7125357093) (lf 17482429013008) (lf 7125357093) (lf 7125357093)) (node (lf 8036632260609156) (lf 17477865619500) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61197991) (lf 14525087119402) (lf 61197991) (lf 61197991)) (node (lf 213303) (lf 8316453114640420) (lf 213303) (lf 213303))) (node (node (lf 14645746219) (lf 16517668303896) (lf 14645746219) (lf 14645746219)) (node (lf 31867640461) (lf 26876088372) (lf 31867640461) (lf 31867640461)) (node (lf 12886153900117070) (lf 6696731277808648) (lf 12886153900117070) (lf 12886153900117070)) (node (lf 211867) (lf 8175442357940272) (lf 211867) (lf 211867))))) (node (node (node (node (lf 83589) (lf 26894700568) (lf 8597929972496434) (lf 83589)) (node (lf 31855040141) (lf 33317503000) (lf 31855040141) (lf 31855040141)) (node (lf 7825252091006094) (lf 32244817972) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 29679185) (lf 6909074462504968) (lf 29679185) (lf 29679185))) (node (node (lf 37558923) (lf 17480968371258) (lf 37558923) (lf 37558923)) (node (lf 8470687271) (lf 33318563870) (lf 8470687271) (lf 8470687271)) (node (lf 111255) (lf 8458432386473032) (lf 111255) (lf 111255)) (node (lf 66973367) (lf 8597649994313740) (lf 66973367) (lf 66973367))) (node (node (lf 24467285126) (lf 48788496) (lf 24467285126) (lf 24467285126)) (node (lf 96955) (lf 28499290156) (lf 96955) (lf 96955)) (node (lf 120549) (lf 14521858017292) (lf 120549) (lf 120549)) (node (lf 208137) (lf 8175713477752852) (lf 208137) (lf 208137))) (node (node (lf 15829951136902) (lf 32521240) (lf 15829951136902) (lf 15829951136902)) (node (lf 28104298121) (lf 27697650746) (lf 28104298121) (lf 28104298121)) (node (lf 16524007557320) (lf 15971287879740) (lf 16524007557320) (lf 16524007557320)) (node (lf 214345) (lf 8175441015762982) (lf 214345) (lf 214345)))) (node (node (node (lf 9705989) (lf 51181598) (lf 8176268602279996) (lf 9705989)) (node (lf 8316454742345868) (lf 13766999693342) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 15187876425) (lf 8951011183467574) (lf 15187876425) (lf 15187876425)) (node (lf 32409232049) (lf 6624438924614668) (lf 32409232049) (lf 32409232049))) (node (node (lf 45423237) (lf 42793056) (lf 45423237) (lf 45423237)) (node (lf 8668436978558102) (lf 65073192) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 23368217) (lf 8742244364378188) (lf 23368217) (lf 23368217)) (node (lf 17144231350456) (lf 6625951021549582) (lf 17144231350456) (lf 17144231350456))) (node (node (lf 40708749) (lf 34124359696) (lf 40708749) (lf 40708749)) (node (lf 97981) (lf 7471616935095340) (lf 97981) (lf 97981)) (node (lf 28627557) (lf 14522665423892) (lf 28627557) (lf 28627557)) (node (lf 210207) (lf 6907841270010916) (lf 210207) (lf 210207))) (node (node (lf 14107824677) (lf 16515789248536) (lf 14107824677) (lf 14107824677)) (node (lf 8177645701662856) (lf 53540940) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 61707947) (lf 6202225919532040) (lf 61707947) (lf 61707947)) (node (lf 220075) (lf 8597104265027626) (lf 220075) (lf 220075)))) (node (node (node (lf 3936775) (lf 26217594924) (lf 3936775) (lf 3936775)) (node (lf 5516420680164066322) (lf 27400366110) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 16520780028104) (lf 13768885047354) (lf 16520780028104) (lf 16520780028104)) (node (lf 64874163) (lf 7329638200133644) (lf 64874163) (lf 64874163))) (node (node (lf 6581132809) (lf 25178128) (lf 6581132809) (lf 6581132809)) (node (lf 65368759) (lf 16517668303912) (lf 65368759) (lf 65368759)) (node (lf 108235) (lf 17482429036622) (lf 108235) (lf 108235)) (node (lf 32827965) (lf 6909075267811342) (lf 32827965) (lf 32827965))) (node (node (lf 10069198377858062) (lf 16519547359248) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 5840189336398889988) (lf 8458016311513132) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62245541) (lf 16246159497252) (lf 62245541) (lf 62245541)) (node (lf 208167) (lf 8315765919867940) (lf 208167) (lf 208167))) (node (node (lf 16103487915146) (lf 33317480472) (lf 16103487915146) (lf 16103487915146)) (node (lf 31864494795) (lf 62978160) (lf 31864494795) (lf 31864494795)) (node (lf 31869737645) (lf 8174062599686152) (lf 31869737645) (lf 31869737645)) (node (lf 209263) (lf 8317003675764778) (lf 209263) (lf 209263)))) (node (node (node (lf 9808654857) (lf 66668158) (lf 9808654857) (lf 9808654857)) (node (lf 15717393957) (lf 14045636759582) (lf 15717393957) (lf 15717393957)) (node (lf 32939281045) (lf 16517668323386) (lf 32939281045) (lf 32939281045)) (node (lf 33350345956) (lf 8315212942824460) (lf 33350345956) (lf 33350345956))) (node (node (lf 7400970914441363) (lf 25186320) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 33738815147) (lf 17483234322472) (lf 33738815147) (lf 33738815147)) (node (lf 49759) (lf 34124396640) (lf 49759) (lf 49759)) (node (lf 33356385) (lf 8315214016566292) (lf 33356385) (lf 33356385))) (node (node (lf 5263726380768838660) (lf 32241664016) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 60658375) (lf 47737908) (lf 60658375) (lf 60658375)) (node (lf 60657319) (lf 14527771484202) (lf 60657319) (lf 60657319)) (node (lf 208185) (lf 8316590553594916) (lf 208185) (lf 208185))) (node (node (lf 14642600485) (lf 14183076237336) (lf 14642600485) (lf 14642600485)) (node (lf 8318658068976780) (lf 16520084232244) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 32409243343) (lf 6486037360566280) (lf 32409243343) (lf 32409243343)) (node (lf 51138576) (lf 6909079831214128) (lf 51138576) (lf 51138576))))) (node (node (node (node (lf 83591) (lf 42792984) (lf 6909080904955960) (lf 83591)) (node (lf 25413638797) (lf 32244817944) (lf 25413638797) (lf 25413638797)) (node (lf 107089) (lf 34124396596) (lf 107089) (lf 107089)) (node (lf 15195230769) (lf 8386818101245960) (lf 15195230769) (lf 15195230769))) (node (node (lf 44899979) (lf 17481633430600) (lf 44899979) (lf 44899979)) (node (lf 5588619561984091158) (lf 23099103272) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 126687) (lf 14595405162568) (lf 126687) (lf 126687)) (node (lf 31779433) (lf 8175712404011020) (lf 31779433) (lf 31779433))) (node (node (lf 9857679021583380) (lf 55617552) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8471211551) (lf 45152300) (lf 8471211551) (lf 8471211551)) (node (lf 120551) (lf 14523468636172) (lf 120551) (lf 120551)) (node (lf 208141) (lf 5992772710976548) (lf 208141) (lf 208141))) (node (node (lf 5513169417) (lf 27400359960) (lf 5513169417) (lf 5513169417)) (node (lf 28104297097) (lf 48822330) (lf 28104297097) (lf 28104297097)) (node (lf 120427) (lf 16383604743228) (lf 120427) (lf 120427)) (node (lf 203089) (lf 7331290957248550) (lf 203089) (lf 203089)))) (node (node (node (lf 18106885) (lf 99880) (lf 8317830725410876) (lf 18106885)) (node (lf 15179469329) (lf 16515789248542) (lf 15179469329) (lf 15179469329)) (node (lf 15187876369) (lf 16517131452470) (lf 15187876369) (lf 15187876369)) (node (lf 32407659185) (lf 6273007517968396) (lf 32407659185) (lf 32407659185))) (node (node (lf 73231) (lf 17487010528368) (lf 73231) (lf 73231)) (node (lf 7664855593) (lf 27400366120) (lf 7664855593) (lf 7664855593)) (node (lf 65385161) (lf 8953900354302028) (lf 65385161) (lf 65385161)) (node (lf 17143959761080) (lf 6626363338413070) (lf 17143959761080) (lf 17143959761080))) (node (node (lf 96917) (lf 24460160016) (lf 96917) (lf 96917)) (node (lf 49640113) (lf 8949360573836332) (lf 49640113) (lf 49640113)) (node (lf 30726757) (lf 15346766466084) (lf 30726757) (lf 30726757)) (node (lf 218399) (lf 8385584908751908) (lf 218399) (lf 218399))) (node (node (lf 14105727497) (lf 48788504) (lf 14105727497) (lf 14105727497)) (node (lf 61709003) (lf 33340059726) (lf 61709003) (lf 61709003)) (node (lf 16806894125) (lf 8172550771186696) (lf 16806894125) (lf 16806894125)) (node (lf 199017) (lf 6627329169190954) (lf 199017) (lf 199017)))) (node (node (node (lf 39654023) (lf 51211318) (lf 39654023) (lf 39654023)) (node (lf 16655125669538) (lf 32532510) (lf 16655125669538) (lf 16655125669538)) (node (lf 43603) (lf 8458293068470330) (lf 43603) (lf 43603)) (node (lf 16807945781) (lf 8596275604768780) (lf 16807945781) (lf 16807945781))) (node (node (lf 10876099081) (lf 10501136) (lf 10876099081) (lf 10876099081)) (node (lf 8471737899) (lf 16519547359272) (lf 8471737899) (lf 8471737899)) (node (lf 104091) (lf 17483234328660) (lf 104091) (lf 104091)) (node (lf 6849877879488034876) (lf 8386818906552334) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 20003) (lf 27405621264) (lf 20003) (lf 20003)) (node (lf 27567426181) (lf 14179322862636) (lf 27567426181) (lf 27567426181)) (node (lf 8601235784829092) (lf 15349182918694) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 198961) (lf 7331015810904100) (lf 198961) (lf 198961))) (node (node (lf 6588487205) (lf 13768341875736) (lf 6588487205) (lf 6588487205)) (node (lf 31863445133) (lf 66649212) (lf 31863445133) (lf 31863445133)) (node (lf 16524545464492) (lf 6485350165793800) (lf 16524545464492) (lf 16524545464492)) (node (lf 207221) (lf 8601227433662506) (lf 207221) (lf 207221)))) (node (node (node (lf 4758337233298133510) (lf 51181620) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 15719494197) (lf 17482160576542) (lf 15719494197) (lf 15719494197)) (node (lf 8599858840176788) (lf 8742241948459066) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 33350338772) (lf 6486037897437196) (lf 33350338772) (lf 33350338772))) (node (node (lf 4974933052512019460) (lf 34124353552) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 8809175004832922) (lf 34124382248) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 114383) (lf 17488066181240) (lf 114383) (lf 114383)) (node (lf 32830065) (lf 8315626333429780) (lf 32830065) (lf 32830065))) (node (node (lf 15691169481860) (lf 17074673999888) (lf 15691169481860) (lf 15691169481860)) (node (lf 60657287) (lf 49204) (lf 60657287) (lf 60657287)) (node (lf 6489413298765219880) (lf 16795916888106) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 203069) (lf 8390120394250276) (lf 203069) (lf 203069))) (node (node (lf 8199096845) (lf 27405621272) (lf 8199096845) (lf 8199096845)) (node (lf 10892383815) (lf 17070110579764) (lf 10892383815) (lf 10892383815)) (node (lf 16524813913294) (lf 8174887233413128) (lf 16524813913294) (lf 16524813913294)) (node (lf 26221245456) (lf 8386823469955120) (lf 26221245456) (lf 26221245456)))))) (node (node (node (node (node (lf 5637) (lf 34142485520) (lf 8390122004863024) (lf 5637)) (node (lf 25413638827) (lf 27681397784) (lf 25413638827) (lf 25413638827)) (node (lf 6020685853485730830) (lf 17070915889204) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 15195757161) (lf 6627324605788168) (lf 15195757161) (lf 15195757161))) (node (node (lf 26879528068) (lf 17068650459190) (lf 26879528068) (lf 26879528068)) (node (lf 15719492133) (lf 32241664030) (lf 15719492133) (lf 15719492133)) (node (lf 36375) (lf 17479744682042) (lf 36375) (lf 36375)) (node (lf 65400563) (lf 6486175336391692) (lf 65400563) (lf 65400563))) (node (node (lf 28493292676) (lf 13766999693328) (lf 28493292676) (lf 28493292676)) (node (lf 16793237045) (lf 17488066179112) (lf 16793237045) (lf 16793237045)) (node (lf 54885) (lf 15349711927304) (lf 54885) (lf 54885)) (node (lf 199555) (lf 8597238751192084) (lf 199555) (lf 199555))) (node (node (lf 10351222039006754) (lf 34124396560) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 14112033289) (lf 25012237366) (lf 14112033289) (lf 14112033289)) (node (lf 33481412297) (lf 16246162642992) (lf 33481412297) (lf 33481412297)) (node (lf 222127) (lf 8315216432485414) (lf 222127) (lf 222127)))) (node (node (node (lf 99987) (lf 23128201246) (lf 8597930777802808) (lf 99987)) (node (lf 31855037069) (lf 20510) (lf 31855037069) (lf 31855037069)) (node (lf 13040393801) (lf 13768355516470) (lf 13040393801) (lf 13040393801)) (node (lf 15194169905) (lf 7331836686534664) (lf 15194169905) (lf 15194169905))) (node (node (lf 10346570253) (lf 27691645006) (lf 10346570253) (lf 10346570253)) (node (lf 25684176551) (lf 48788520) (lf 25684176551) (lf 25684176551)) (node (lf 25473621) (lf 17069306343496) (lf 25473621) (lf 25473621)) (node (lf 33485089465) (lf 8319473550413836) (lf 33485089465) (lf 33485089465))) (node (node (lf 79507) (lf 66649104) (lf 79507) (lf 79507)) (node (lf 50165431) (lf 14041878652972) (lf 50165431) (lf 50165431)) (node (lf 120515) (lf 16246153205772) (lf 120515) (lf 120515)) (node (lf 202005) (lf 8174203796737060) (lf 202005) (lf 202005))) (node (node (lf 7661178377) (lf 34124353560) (lf 7661178377) (lf 7661178377)) (node (lf 31327621769) (lf 32264740936) (lf 31327621769) (lf 31327621769)) (node (lf 65919723) (lf 6483563459385352) (lf 65919723) (lf 65919723)) (node (lf 212315) (lf 8316590822030374) (lf 212315) (lf 212315)))) (node (node (node (lf 39131781) (lf 51167272) (lf 8600954971672636) (lf 39131781)) (node (lf 20905766178832) (lf 48788510) (lf 20905766178832) (lf 20905766178832)) (node (lf 6056784125626454032) (lf 16517134606390) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 16593130201264) (lf 5851894561392652) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 27686409350) (lf 34134097020) (lf 27686409350) (lf 27686409350)) (node (lf 16255315481) (lf 34124359720) (lf 16255315481) (lf 16255315481)) (node (lf 63003) (lf 16520352677966) (lf 63003) (lf 63003)) (node (lf 66975475) (lf 6626775655276558) (lf 66975475) (lf 66975475))) (node (node (lf 49621645) (lf 16517668303888) (lf 49621645) (lf 49621645)) (node (lf 35395) (lf 8457054238831660) (lf 35395) (lf 35395)) (node (lf 26511909) (lf 14523743364132) (lf 26511909) (lf 26511909)) (node (lf 204069) (lf 6697147352768548) (lf 204069) (lf 204069))) (node (node (lf 10492233063875594) (lf 65073176) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 105037) (lf 55638100) (lf 105037) (lf 105037)) (node (lf 6561189211801688108) (lf 8313700577454088) (lf 6561189211801688108) (lf 6561189211801688108)) (node (lf 200045) (lf 6697972791801898) (lf 200045) (lf 200045)))) (node (node (node (lf 52240007) (lf 83552) (lf 52240007) (lf 52240007)) (node (lf 7664330277) (lf 24460160030) (lf 7664330277) (lf 7664330277)) (node (lf 109141) (lf 8458430507424826) (lf 109141) (lf 109141)) (node (lf 16807930421) (lf 6274519346467852) (lf 16807930421) (lf 16807930421))) (node (node (lf 75283) (lf 32521232) (lf 75283) (lf 75283)) (node (lf 25685227163) (lf 17069842143272) (lf 25685227163) (lf 25685227163)) (node (lf 25475661) (lf 8953901428043860) (lf 25475661) (lf 25475661)) (node (lf 17557085609182) (lf 6485214337452052) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 87715) (lf 16520352668688) (lf 87715) (lf 87715)) (node (lf 8036632798268098) (lf 16515789275180) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62771943) (lf 15348110221354) (lf 62771943) (lf 62771943)) (node (lf 202035) (lf 6909078220601380) (lf 202035) (lf 202035))) (node (node (lf 6051088909) (lf 13768878748696) (lf 6051088909) (lf 6051088909)) (node (lf 31864494733) (lf 24989692980) (lf 31864494733) (lf 31864494733)) (node (lf 12886153900119142) (lf 8314937528044552) (lf 12886153900119142) (lf 12886153900119142)) (node (lf 212349) (lf 8597242509288496) (lf 212349) (lf 212349))))) (node (node (node (node (lf 69253) (lf 99864) (lf 8316180115779634) (lf 69253)) (node (lf 23264578189) (lf 17070915889176) (lf 23264578189) (lf 23264578189)) (node (lf 32132404879) (lf 32555060) (lf 32132404879) (lf 32132404879)) (node (lf 29679209) (lf 8316174478635016) (lf 29679209) (lf 29679209))) (node (node (lf 3938827) (lf 26221264954) (lf 3938827) (lf 3938827)) (node (lf 93751) (lf 17074673999902) (lf 93751) (lf 93751)) (node (lf 114393) (lf 8739769926326344) (lf 114393) (lf 114393)) (node (lf 66973427) (lf 6908800121466892) (lf 66973427) (lf 66973427))) (node (node (lf 14433815) (lf 17477865592848) (lf 14433815) (lf 14433815)) (node (lf 11126790997698604) (lf 25009615916) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 58983) (lf 15352396292104) (lf 58983) (lf 58983)) (node (lf 209815) (lf 6697969839011860) (lf 209815) (lf 209815))) (node (node (lf 24471487622) (lf 25181208) (lf 24471487622) (lf 24471487622)) (node (lf 5912387943877871624) (lf 47773750) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 33483510473) (lf 16247775352888) (lf 33483510473) (lf 33483510473)) (node (lf 204101) (lf 8174891259944998) (lf 204101) (lf 204101)))) (node (node (node (lf 5509637) (lf 32263430174) (lf 8316593774820412) (lf 5509637)) (node (lf 8315629705185420) (lf 45111326) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 13040393745) (lf 14180665039926) (lf 13040393745) (lf 13040393745)) (node (lf 32409246385) (lf 8599298724896776) (lf 32409246385) (lf 32409246385))) (node (node (lf 9434640309819908) (lf 17483252431956) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 24608853655) (lf 55617576) (lf 24608853655) (lf 24608853655)) (node (lf 25473609) (lf 14183625169996) (lf 25473609) (lf 25473609)) (node (lf 33484550841) (lf 6202639041701902) (lf 33484550841) (lf 33484550841))) (node (node (lf 79509) (lf 32241641488) (lf 79509) (lf 79509)) (node (lf 34141467830) (lf 17065547163692) (lf 34141467830) (lf 34141467830)) (node (lf 100003) (lf 15349713500174) (lf 100003) (lf 100003)) (node (lf 213273) (lf 6485628801799204) (lf 213273) (lf 213273))) (node (node (lf 6587435529) (lf 14179318126616) (lf 6587435529) (lf 6587435529)) (node (lf 8177095005538440) (lf 28507678796) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62772939) (lf 8313150821636104) (lf 62772939) (lf 62772939)) (node (lf 213345) (lf 7330466860392490) (lf 213345) (lf 213345)))) (node (node (node (lf 51718789) (lf 34134096936) (lf 51718789) (lf 51718789)) (node (lf 91699) (lf 66649118) (lf 91699) (lf 91699)) (node (lf 32401365705) (lf 17479207811126) (lf 32401365705) (lf 32401365705)) (node (lf 65923827) (lf 6485213263710220) (lf 65923827) (lf 65923827))) (node (node (lf 2285640201) (lf 24979714064) (lf 2285640201) (lf 2285640201)) (node (lf 10981448363298840) (lf 17479207775272) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 128733) (lf 8953350866919502) (lf 128733) (lf 128733)) (node (lf 65918651) (lf 6627325411094542) (lf 65918651) (lf 65918651))) (node (node (lf 15143558260876) (lf 14045636759568) (lf 15143558260876) (lf 15143558260876)) (node (lf 100933) (lf 7261747651579948) (lf 100933) (lf 100933)) (node (lf 61196965) (lf 14525085546532) (lf 61196965) (lf 61196965)) (node (lf 200999) (lf 8597103459721252) (lf 200999) (lf 200999))) (node (node (lf 31590275755) (lf 26862446616) (lf 31590275755) (lf 31590275755)) (node (lf 14651005453) (lf 63584) (lf 14651005453) (lf 14651005453)) (node (lf 32408718029) (lf 6274106492733448) (lf 32408718029) (lf 32408718029)) (node (lf 197999) (lf 8316453919946794) (lf 197999) (lf 197999)))) (node (node (node (lf 5509489161) (lf 65111672) (lf 5509489161) (lf 5509489161)) (node (lf 8201201173) (lf 17067426214942) (lf 8201201173) (lf 8201201173)) (node (lf 32940337861) (lf 8458842824288314) (lf 32940337861) (lf 32940337861)) (node (lf 33484564181) (lf 6907838048785420) (lf 33484564181) (lf 33484564181))) (node (node (lf 47000211) (lf 27400359952) (lf 47000211) (lf 47000211)) (node (lf 33738290867) (lf 27681397800) (lf 33738290867) (lf 33738290867)) (node (lf 58043085) (lf 17486992433248) (lf 58043085) (lf 58043085)) (node (lf 8989227831901374) (lf 6626089265810452) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 5262036981152760836) (lf 17070915889168) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 8036632797480068) (lf 16515792429100) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64872167) (lf 15349720840234) (lf 64872167) (lf 64872167)) (node (lf 214327) (lf 8386821859342372) (lf 214327) (lf 214327))) (node (node (lf 14641550861) (lf 17067426214936) (lf 14641550861) (lf 14641550861)) (node (lf 8318658068976836) (lf 17481623703604) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 34288819947) (lf 7330049980126216) (lf 34288819947) (lf 34288819947)) (node (lf 219519) (lf 8316179847344176) (lf 219519) (lf 219519))))) (node (node (node (node (lf 99973) (lf 51167256) (lf 7331430006815794) (lf 99973)) (node (lf 25413638821) (lf 32555032) (lf 25413638821) (lf 25413638821)) (node (lf 8389164252632206) (lf 17486992433204) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 29679153) (lf 7331286930716680) (lf 29679153) (lf 29679153))) (node (node (lf 40704651) (lf 26894712904) (lf 40704651) (lf 40704651)) (node (lf 8470160935) (lf 17488066179102) (lf 8470160935) (lf 8470160935)) (node (lf 108231) (lf 8739907365280840) (lf 108231) (lf 108231)) (node (lf 8953906156129462) (lf 6697968765270028) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 7656974857) (lf 52465680) (lf 7656974857) (lf 7656974857)) (node (lf 49641133) (lf 45137964) (lf 49641133) (lf 49641133)) (node (lf 124645) (lf 15346491738124) (lf 124645) (lf 124645)) (node (lf 198925) (lf 8316450967156756) (lf 198925) (lf 198925))) (node (node (lf 15829951136902) (lf 34124348440) (lf 15829951136902) (lf 15829951136902)) (node (lf 31325523593) (lf 48807994) (lf 31325523593) (lf 31325523593)) (node (lf 17073763371208) (lf 15972898492476) (lf 17073763371208) (lf 17073763371208)) (node (lf 210255) (lf 8316178505166886) (lf 210255) (lf 210255)))) (node (node (node (lf 18094597) (lf 34134096926) (lf 8317006091683900) (lf 18094597)) (node (lf 90673) (lf 14179318126622) (lf 90673) (lf 90673)) (node (lf 10891858449) (lf 14592981903414) (lf 10891858449) (lf 10891858449)) (node (lf 32408720081) (lf 5780426305054732) (lf 32408720081) (lf 32408720081))) (node (node (lf 53811845) (lf 51181664) (lf 53811845) (lf 53811845)) (node (lf 8668024526163094) (lf 63528) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 31765017) (lf 16520087396428) (lf 31765017) (lf 31765017)) (node (lf 17144231342264) (lf 8314800894396430) (lf 17144231342264) (lf 17144231342264))) (node (node (lf 49624725) (lf 12806265531408) (lf 49624725) (lf 49624725)) (node (lf 50164401) (lf 12530055408684) (lf 50164401) (lf 50164401)) (node (lf 30724709) (lf 15349178200084) (lf 30724709) (lf 30724709)) (node (lf 213279) (lf 7330053738222628) (lf 213279) (lf 213279))) (node (node (lf 14103628297) (lf 23117977624) (lf 14103628297) (lf 14103628297)) (node (lf 104011) (lf 34144844876) (lf 104011) (lf 104011)) (node (lf 8812479994762410) (lf 6483700898339848) (lf 8812479994762410) (lf 8812479994762410)) (node (lf 221537) (lf 6486179362923562) (lf 221537) (lf 221537)))) (node (node (node (lf 10228231) (lf 23128242220) (lf 10228231) (lf 10228231)) (node (lf 5516420955041973266) (lf 25192478) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 32267148492) (lf 13768892387386) (lf 32267148492) (lf 32267148492)) (node (lf 65922739) (lf 8174063136557068) (lf 65922739) (lf 65922739))) (node (node (lf 10876100105) (lf 32241627152) (lf 10876100105) (lf 10876100105)) (node (lf 65106614) (lf 24997033000) (lf 65106614) (lf 65106614)) (node (lf 128723) (lf 16521157984340) (lf 128723) (lf 128723)) (node (lf 32823869) (lf 7331287736023054) (lf 32823869) (lf 32823869))) (node (node (lf 10069198377856014) (lf 26876088336) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 5840189336935760900) (lf 13767013339180) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64342725) (lf 16247770109988) (lf 64342725) (lf 64342725)) (node (lf 197931) (lf 8597240898675748) (lf 197931) (lf 197931))) (node (node (lf 8245948021818506) (lf 32532504) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 28105348749) (lf 34154282096) (lf 28105348749) (lf 28105348749)) (node (lf 16524545476812) (lf 8314800089090056) (lf 16524545476812) (lf 16524545476812)) (node (lf 218023) (lf 8317828309491754) (lf 218023) (lf 218023)))) (node (node (node (lf 4757210232804084740) (lf 66684542) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 15717393941) (lf 26876088350) (lf 15717393941) (lf 15717393941)) (node (lf 8600134121530564) (lf 17067426234426) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33350345940) (lf 8385581687526412) (lf 33350345940) (lf 33350345940))) (node (node (lf 76309) (lf 32241635344) (lf 76309) (lf 76309)) (node (lf 33737762475) (lf 32241664040) (lf 33737762475) (lf 33737762475)) (node (lf 48719) (lf 17074675052656) (lf 48719) (lf 48719)) (node (lf 33354353) (lf 6274932737073172) (lf 33354353) (lf 33354353))) (node (node (lf 5263726381305709572) (lf 33317502992) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 52792967) (lf 48788532) (lf 52792967) (lf 52792967)) (node (lf 8671741968485542) (lf 15971283161130) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 212283) (lf 8317827504185380) (lf 212283) (lf 212283))) (node (node (lf 8200149517) (lf 14595394670616) (lf 8200149517) (lf 8200149517)) (node (lf 8318657665534092) (lf 27412961332) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 34288819919) (lf 6626774849970184) (lf 34288819919) (lf 34288819919)) (node (lf 83472) (lf 7331292299425840) (lf 83472) (lf 83472))))) (node (node (node (node (lf 99975) (lf 51181592) (lf 7331293373167672) (lf 99975)) (node (lf 31859237549) (lf 17486992433176) (lf 31859237549) (lf 31859237549)) (node (lf 10892384841) (lf 7049680686969910) (lf 10892384841) (lf 10892384841)) (node (lf 29678161) (lf 8597924335351816) (lf 29678161) (lf 29678161))) (node (node (lf 53288587) (lf 17069853438028) (lf 53288587) (lf 53288587)) (node (lf 25684176563) (lf 12804923349032) (lf 25684176563) (lf 25684176563)) (node (lf 126663) (lf 8951425916250184) (lf 126663) (lf 126663)) (node (lf 31779385) (lf 8316449893414924) (lf 31779385) (lf 31779385))) (node (node (lf 9857679021583368) (lf 49168) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 17062196791) (lf 34136456236) (lf 17062196791) (lf 17062196791)) (node (lf 124647) (lf 15348102357004) (lf 124647) (lf 124647)) (node (lf 197903) (lf 6203878945082404) (lf 197903) (lf 197903))) (node (node (lf 14103629349) (lf 28476198936) (lf 14103629349) (lf 14103629349)) (node (lf 31329718981) (lf 34140126266) (lf 31329718981) (lf 31329718981)) (node (lf 29153899) (lf 16385215355964) (lf 29153899) (lf 29153899)) (node (lf 211285) (lf 8175715893671974) (lf 211285) (lf 211285)))) (node (node (node (lf 37032581) (lf 25007256616) (lf 8388199470112828) (lf 37032581)) (node (lf 20897309151248) (lf 23117977630) (lf 20897309151248) (lf 20897309151248)) (node (lf 15192072777) (lf 17066889363510) (lf 15192072777) (lf 15192072777)) (node (lf 16593399697616) (lf 6484113752074252) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 10611335695) (lf 33328789624) (lf 10611335695) (lf 10611335695)) (node (lf 7664855577) (lf 28476205096) (lf 7664855577) (lf 7664855577)) (node (lf 47691) (lf 17482160601164) (lf 47691) (lf 47691)) (node (lf 128635) (lf 6907838317220878) (lf 128635) (lf 128635))) (node (node (lf 113301) (lf 17479207775248) (lf 113301) (lf 113301)) (node (lf 96953) (lf 7049679344792620) (lf 96953) (lf 96953)) (node (lf 28625477) (lf 14522669618212) (lf 28625477) (lf 28625477)) (node (lf 220447) (lf 8596691142857764) (lf 220447) (lf 220447))) (node (node (lf 14107824649) (lf 52465688) (lf 14107824649) (lf 14107824649)) (node (lf 53843595) (lf 54065230) (lf 53843595) (lf 53843595)) (node (lf 15195216429) (lf 6273006981097480) (lf 15195216429) (lf 15195216429)) (node (lf 201065) (lf 6697697913892906) (lf 201065) (lf 201065)))) (node (node (node (lf 43848327) (lf 48842298) (lf 43848327) (lf 43848327)) (node (lf 16654588003474) (lf 34124359710) (lf 16654588003474) (lf 16654588003474)) (node (lf 109267) (lf 8739768047278138) (lf 109267) (lf 109267)) (node (lf 15733664309) (lf 5992769489751052) (lf 15733664309) (lf 15733664309))) (node (node (lf 10884489741) (lf 23096998928) (lf 10884489741) (lf 10884489741)) (node (lf 8202774059) (lf 26876088360) (lf 8202774059) (lf 8202774059)) (node (lf 128667) (lf 8742245438120020) (lf 128667) (lf 128667)) (node (lf 130687) (lf 8597925140658190) (lf 130687) (lf 130687))) (node (node (lf 22051) (lf 16520084232208) (lf 22051) (lf 22051)) (node (lf 30791799493) (lf 14591639726124) (lf 30791799493) (lf 30791799493)) (node (lf 118375) (lf 14525086070822) (lf 118375) (lf 118375)) (node (lf 201009) (lf 8175440747327524) (lf 201009) (lf 201009))) (node (node (lf 8200149547) (lf 24452819992) (lf 8200149547) (lf 8200149547)) (node (lf 31864494789) (lf 24452820020) (lf 31864494789) (lf 31864494789)) (node (lf 16317982808236) (lf 6626087655197704) (lf 16317982808236) (lf 16317982808236)) (node (lf 203659) (lf 6486180168229936) (lf 203659) (lf 203659)))) (node (node (node (lf 4758337233298133508) (lf 34134096948) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 7664323093) (lf 16520352668702) (lf 7664323093) (lf 7664323093)) (node (lf 8600133718083732) (lf 16517671477306) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 126583) (lf 6626775386841100) (lf 126583) (lf 126583))) (node (node (lf 9716666117399556) (lf 45111312) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 8809175004828826) (lf 17074673999912) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 130783) (lf 15346490689544) (lf 130783) (lf 130783)) (node (lf 32830049) (lf 8597101312237588) (lf 32830049) (lf 32830049))) (node (node (lf 30644978820) (lf 32244817936) (lf 30644978820) (lf 30644978820)) (node (lf 8106588688450694) (lf 62971956) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 6489131342348980264) (lf 15349185540144) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 205117) (lf 8601226628356132) (lf 205117) (lf 205117))) (node (node (lf 14645746213) (lf 16520084232216) (lf 14645746213) (lf 14645746213)) (node (lf 14919441935) (lf 27681397812) (lf 14919441935) (lf 14919441935)) (node (lf 17487022118094) (lf 8315624722817032) (lf 17487022118094) (lf 17487022118094)) (node (lf 33337176080) (lf 8597929704060976) (lf 33337176080) (lf 33337176080)))))) (node (node (node (node (node (lf 34309) (lf 51138584) (lf 8601228238968880) (lf 34309)) (node (lf 23801976461) (lf 17482429013016) (lf 23801976461) (lf 23801976461)) (node (lf 32132931275) (lf 28486707252) (lf 32132931275) (lf 32132931275)) (node (lf 29679213) (lf 6697693350490120) (lf 29679213) (lf 29679213))) (node (node (lf 52499078) (lf 24470419510) (lf 52499078) (lf 52499078)) (node (lf 15719492117) (lf 33317503006) (lf 15719492117) (lf 15719492117)) (node (lf 60951) (lf 7262026287585352) (lf 60951) (lf 60951)) (node (lf 66974455) (lf 8315762698642444) (lf 66974455) (lf 66974455))) (node (node (lf 77335) (lf 14591636559888) (lf 77335) (lf 77335)) (node (lf 16793237037) (lf 34124396584) (lf 16793237037) (lf 16793237037)) (node (lf 58981) (lf 14311926571016) (lf 58981) (lf 58981)) (node (lf 201607) (lf 6627326216400916) (lf 201607) (lf 201607))) (node (node (lf 10351220159693830) (lf 23096998936) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 14114132489) (lf 27696602166) (lf 14114132489) (lf 14114132489)) (node (lf 33483510501) (lf 16247773255728) (lf 33483510501) (lf 33483510501)) (node (lf 198981) (lf 6486041387098150) (lf 198981) (lf 198981)))) (node (node (node (lf 6836920372497540) (lf 26217568286) (lf 8317005554812984) (lf 6836920372497540)) (node (lf 31859235469) (lf 13651998) (lf 31859235469) (lf 31859235469)) (node (lf 15187877449) (lf 8458292531599414) (lf 15187877449) (lf 15187877449)) (node (lf 29663793) (lf 8177086256685064) (lf 29663793) (lf 29663793))) (node (node (lf 9434636550935556) (lf 27700033614) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 24878337687) (lf 52465704) (lf 24878337687) (lf 24878337687)) (node (lf 23374409) (lf 8953899817431112) (lf 23374409) (lf 23374409)) (node (lf 33485083321) (lf 8600948529221644) (lf 33485083321) (lf 33485083321))) (node (node (lf 79499) (lf 24979728400) (lf 79499) (lf 79499)) (node (lf 66944699) (lf 14179318130732) (lf 66944699) (lf 66944699)) (node (lf 120483) (lf 16247763818508) (lf 120483) (lf 120483)) (node (lf 205077) (lf 8314941286140964) (lf 205077) (lf 205077))) (node (node (lf 14107824679) (lf 12530044393496) (lf 14107824679) (lf 14107824679)) (node (lf 31329718921) (lf 52492360) (lf 31329718921) (lf 31329718921)) (node (lf 62248651) (lf 6624300948789256) (lf 62248651) (lf 62248651)) (node (lf 221531) (lf 6274935689863210) (lf 221531) (lf 221531)))) (node (node (node (lf 43326085) (lf 33337176104) (lf 8390123615475772) (lf 43326085)) (node (lf 10703752284622864) (lf 49182) (lf 10703752284622864) (lf 10703752284622864)) (node (lf 28105874121) (lf 8953347645694006) (lf 28105874121) (lf 28105874121)) (node (lf 124531) (lf 5992632050796556) (lf 124531) (lf 124531))) (node (node (lf 54075018) (lf 34142485628) (lf 54075018) (lf 54075018)) (node (lf 7664325145) (lf 24452820008) (lf 7664325145) (lf 7664325145)) (node (lf 6237280849675981850) (lf 17482429022286) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 66975467) (lf 6908250634084366) (lf 66975467) (lf 66975467))) (node (node (lf 58010253) (lf 17067426214928) (lf 58010253) (lf 58010253)) (node (lf 101059) (lf 12804940657708) (lf 101059) (lf 101059)) (node (lf 62247653) (lf 15348377084964) (lf 62247653) (lf 62247653)) (node (lf 207141) (lf 7330466055086116) (lf 207141) (lf 207141))) (node (node (lf 5372024290913567754) (lf 63512) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 10354461197) (lf 34146942036) (lf 10354461197) (lf 10354461197)) (node (lf 6561611424266754092) (lf 5851894024521736) (lf 6561611424266754092) (lf 6561611424266754092)) (node (lf 203117) (lf 6909079025907754) (lf 203117) (lf 203117)))) (node (node (node (lf 43855495) (lf 99936) (lf 43855495) (lf 43855495)) (node (lf 7664330261) (lf 17479207775262) (lf 7664330261) (lf 7664330261)) (node (lf 15725791765) (lf 14181209250874) (lf 15725791765) (lf 15725791765)) (node (lf 6705727369736931380) (lf 6485625580573708) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 6040083) (lf 34124348432) (lf 6040083) (lf 6040083)) (node (lf 33738816187) (lf 27412961320) (lf 33738816187) (lf 33738816187)) (node (lf 32817757) (lf 17483234342996) (lf 32817757) (lf 32817757)) (node (lf 17557085600958) (lf 6625951826855956) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 91811) (lf 17070110579728) (lf 91811) (lf 91811)) (node (lf 7473132551373956) (lf 17065547186220) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64869095) (lf 14523744937002) (lf 64869095) (lf 64869095)) (node (lf 219445) (lf 7331290688813092) (lf 219445) (lf 219445))) (node (node (lf 14641550885) (lf 14593515615256) (lf 14641550885) (lf 14641550885)) (node (lf 31867640517) (lf 17479744648244) (lf 31867640517) (lf 31867640517)) (node (lf 12885191691914318) (lf 6485625043702792) (lf 12885191691914318) (lf 12885191691914318)) (node (lf 213919) (lf 6627329974497328) (lf 213919) (lf 213919))))) (node (node (node (node (lf 71301) (lf 25007256600) (lf 8597655094587442) (lf 71301)) (node (lf 31855040165) (lf 28486707224) (lf 31855040165) (lf 31855040165)) (node (lf 32132402831) (lf 34124382260) (lf 32132402831) (lf 32132402831)) (node (lf 15195755089) (lf 8386543223336968) (lf 15195755089) (lf 15195755089))) (node (node (lf 11278859) (lf 25007290426) (lf 11278859) (lf 11278859)) (node (lf 8470687283) (lf 32244817950) (lf 8470687283) (lf 8470687283)) (node (lf 111303) (lf 14045649344584) (lf 111303) (lf 111303)) (node (lf 64874167) (lf 8175437526102028) (lf 64874167) (lf 64874167))) (node (node (lf 48049811) (lf 26640) (lf 48049811) (lf 48049811)) (node (lf 21732013664300) (lf 27425544236) (lf 21732013664300) (lf 21732013664300)) (node (lf 6381115388755739682) (lf 15972884860936) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 222127) (lf 6909076073117716) (lf 222127) (lf 222127))) (node (node (lf 30917873314) (lf 32241630232) (lf 30917873314) (lf 30917873314)) (node (lf 31325523653) (lf 34139077686) (lf 31325523653) (lf 31325523653)) (node (lf 8742248285587656) (lf 14527776202812) (lf 8742248285587656) (lf 8742248285587656)) (node (lf 206149) (lf 6627328632320038) (lf 206149) (lf 206149)))) (node (node (node (lf 9703941) (lf 33337176094) (lf 8598068753628220) (lf 9703941)) (node (lf 8316454742348940) (lf 23099103262) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 15187877393) (lf 8458429970553910) (lf 15187877393) (lf 15187877393)) (node (lf 32409244369) (lf 5780013988191244) (lf 32409244369) (lf 32409244369))) (node (node (lf 45423243) (lf 32263430240) (lf 45423243) (lf 45423243)) (node (lf 6697699689188502) (lf 49192) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 31769177) (lf 16520084242508) (lf 31769177) (lf 31769177)) (node (lf 33481405113) (lf 6624851509913614) (lf 33481405113) (lf 33481405113))) (node (node (lf 79501) (lf 33317480464) (lf 79501) (lf 79501)) (node (lf 50166457) (lf 23117981740) (lf 50166457) (lf 50166457)) (node (lf 8530729332999330) (lf 14521860114452) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 214297) (lf 6626366291203108) (lf 214297) (lf 214297))) (node (node (lf 14105727525) (lf 14591636559896) (lf 14105727525) (lf 14105727525)) (node (lf 8177644761352328) (lf 53526604) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62772907) (lf 5780013451320328) (lf 62772907) (lf 62772907)) (node (lf 215393) (lf 8174891796815914) (lf 215393) (lf 215393)))) (node (node (node (lf 51726981) (lf 45172268) (lf 51726981) (lf 51726981)) (node (lf 7933291059) (lf 24441808926) (lf 7933291059) (lf 7933291059)) (node (lf 16520780028104) (lf 7261749530628154) (lf 16520780028104) (lf 16520780028104)) (node (lf 64349875) (lf 6625950753114124) (lf 64349875) (lf 64349875))) (node (node (lf 6581132813) (lf 27400351760) (lf 6581132813) (lf 6581132813)) (node (lf 10985778093516840) (lf 13768878748712) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 113307) (lf 17070111649870) (lf 113307) (lf 113307)) (node (lf 17488499299514) (lf 7331012858114062) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 10069194215795726) (lf 14183076237328) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 11428729413) (lf 7472853885685804) (lf 11428729413) (lf 11428729413)) (node (lf 64346853) (lf 15349719267364) (lf 64346853) (lf 64346853)) (node (lf 202023) (lf 6486178557617188) (lf 202023) (lf 202023))) (node (node (lf 12804953031818) (lf 25192472) (lf 12804953031818) (lf 12804953031818)) (node (lf 12502469133) (lf 66649184) (lf 12502469133) (lf 12502469133)) (node (lf 32408717997) (lf 6625950216243208) (lf 32408717997) (lf 32408717997)) (node (lf 201071) (lf 8386822664648746) (lf 201071) (lf 201071)))) (node (node (node (lf 9804456457) (lf 83580) (lf 9804456457) (lf 9804456457)) (node (lf 15719492147) (lf 24997032990) (lf 15719492147) (lf 15719492147)) (node (lf 32940337813) (lf 14593526114362) (lf 32940337813) (lf 32940337813)) (node (lf 33484557013) (lf 7330050516997132) (lf 33484557013) (lf 33484557013))) (node (node (lf 47001235) (lf 27669319696) (lf 47001235) (lf 47001235)) (node (lf 25684698795) (lf 17482429013032) (lf 25684698795) (lf 25684698795)) (node (lf 113365) (lf 33318563936) (lf 113365) (lf 113365)) (node (lf 33356409) (lf 6204151675507732) (lf 33356409) (lf 33356409))) (node (node (lf 5263726381306497570) (lf 28486707216) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 20746823) (lf 8953346303516716) (lf 20746823) (lf 20746823)) (node (lf 62770855) (lf 14525355555882) (lf 62770855) (lf 62770855)) (node (lf 219447) (lf 8597928093448228) (lf 219447) (lf 219447))) (node (node (lf 8200149541) (lf 24997032984) (lf 8200149541) (lf 8200149541)) (node (lf 7754883078391948) (lf 14595931543604) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 32409245391) (lf 8315212405953544) (lf 32409245391) (lf 32409245391)) (node (lf 221567) (lf 8597654826151984) (lf 221567) (lf 221567))))) (node (node (node (node (lf 71303) (lf 32263430168) (lf 8601228507404338) (lf 71303)) (node (lf 23801973389) (lf 34124382232) (lf 23801973389) (lf 23801973389)) (node (lf 8389164252630158) (lf 33318563892) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 15195742769) (lf 8175711867140104) (lf 15195742769) (lf 15195742769))) (node (node (lf 44898955) (lf 26886338632) (lf 44898955) (lf 44898955)) (node (lf 5586648824694721558) (lf 34124396574) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 126675) (lf 14183088299080) (lf 126675) (lf 126675)) (node (lf 127609) (lf 6909074999375884) (lf 127609) (lf 127609))) (node (node (lf 9855475836790792) (lf 53516304) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 96941) (lf 32257400876) (lf 96941) (lf 96941)) (node (lf 117443) (lf 14522663326732) (lf 117443) (lf 117443)) (node (lf 203021) (lf 8597925945964564) (lf 203021) (lf 203021))) (node (node (lf 6587436581) (lf 20504) (lf 6587436581) (lf 6587436581)) (node (lf 29180138181) (lf 32261070906) (lf 29180138181) (lf 29180138181)) (node (lf 17074703682760) (lf 16246165788732) (lf 17074703682760) (lf 17074703682760)) (node (lf 215375) (lf 6697972254930982) (lf 215375) (lf 215375)))) (node (node (node (lf 9710085) (lf 34142485534) (lf 8387374836385852) (lf 9710085)) (node (lf 6588486161) (lf 14591636559902) (lf 6588486161) (lf 6588486161)) (node (lf 15192072781) (lf 8458842287417398) (lf 15192072781) (lf 15192072781)) (node (lf 32408720049) (lf 5991532539160588) (lf 32408720049) (lf 32408720049))) (node (node (lf 53828237) (lf 34142485600) (lf 53828237) (lf 53828237)) (node (lf 8668436978551958) (lf 66649128) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 56994505) (lf 8953350598484044) (lf 56994505) (lf 56994505)) (node (lf 8777846451450040) (lf 6626088460504078) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 49624717) (lf 24452819984) (lf 49624717) (lf 49624717)) (node (lf 97977) (lf 8456779360922668) (lf 97977) (lf 97977)) (node (lf 27576901) (lf 15349715073044) (lf 27576901) (lf 27576901)) (node (lf 215327) (lf 8174478674646052) (lf 215327) (lf 215327))) (node (node (lf 7663276553) (lf 17477865592856) (lf 7663276553) (lf 7663276553)) (node (lf 20748875) (lf 28508203086) (lf 20748875) (lf 20748875)) (node (lf 121453) (lf 6624438387743752) (lf 121453) (lf 121453)) (node (lf 197987) (lf 6697285597029418) (lf 197987) (lf 197987)))) (node (node (node (lf 10231303) (lf 83508) (lf 10231303) (lf 10231303)) (node (lf 32664022707) (lf 32241641502) (lf 32664022707) (lf 32664022707)) (node (lf 32267148488) (lf 8950599403475002) (lf 32267148488) (lf 32267148488)) (node (lf 8813030826419378) (lf 8314800625960972) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 10884489743) (lf 32518160) (lf 10884489743) (lf 10884489743)) (node (lf 95803) (lf 14595394670632) (lf 95803) (lf 95803)) (node (lf 108187) (lf 17070915895380) (lf 108187) (lf 108187)) (node (lf 32815677) (lf 8175712672446478) (lf 32815677) (lf 32815677))) (node (node (lf 5155429569463331854) (lf 17481623703568) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 28642218693) (lf 14041883908140) (lf 28642218693) (lf 28642218693)) (node (lf 64342693) (lf 14522670142502) (lf 64342693) (lf 64342693)) (node (lf 199979) (lf 6627328363884580) (lf 199979) (lf 199979))) (node (node (lf 16105366963338) (lf 34124359704) (lf 16105366963338) (lf 16105366963338)) (node (lf 31863445189) (lf 65075320) (lf 31863445189) (lf 31863445189)) (node (lf 16524545476780) (lf 8596275067897864) (lf 16524545476780) (lf 16524545476780)) (node (lf 202101) (lf 8319477576945706) (lf 202101) (lf 202101)))) (node (node (node (lf 4758337232222555140) (lf 24470383668) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 8202250789) (lf 17481623703582) (lf 8202250789) (lf 8202250789)) (node (lf 7755433910044820) (lf 24997052474) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 17075377129684) (lf 8596687921632268) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 11422413333) (lf 33317474320) (lf 11422413333) (lf 11422413333)) (node (lf 6697975103968410) (lf 33317503016) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 65119) (lf 8953905186140272) (lf 65119) (lf 65119)) (node (lf 33354337) (lf 6486038971179028) (lf 33354337) (lf 33354337))) (node (node (lf 23128786052) (lf 32555024) (lf 23128786052) (lf 23128786052)) (node (lf 60661447) (lf 53516340) (lf 60661447) (lf 60661447)) (node (lf 119401) (lf 16246161070122) (lf 119401) (lf 119401)) (node (lf 198973) (lf 8319476771639332) (lf 198973) (lf 198973))) (node (node (lf 14645748269) (lf 26876088344) (lf 14645748269) (lf 14645748269)) (node (lf 8318658068973708) (lf 17482160576564) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 34288291535) (lf 6697143594672136) (lf 34288291535) (lf 34288291535)) (node (lf 99856) (lf 8175717235849264) (lf 99856) (lf 99856))))) (node (node (node (node (lf 75403) (lf 34134096920) (lf 8175718309591096) (lf 75403)) (node (lf 31856089741) (lf 33318563864) (lf 31856089741) (lf 31856089741)) (node (lf 13040393805) (lf 12806275494966) (lf 13040393805) (lf 13040393805)) (node (lf 29678129) (lf 7331424369671176) (lf 29678129) (lf 29678129))) (node (node (lf 44906123) (lf 17069861826636) (lf 44906123) (lf 44906123)) (node (lf 24878343847) (lf 16515789248552) (lf 24878343847) (lf 24878343847)) (node (lf 126615) (lf 26876100680) (lf 126615) (lf 126615)) (node (lf 16271069753) (lf 8386818638116876) (lf 16271069753) (lf 16271069753))) (node (node (lf 9857679021582344) (lf 62971920) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 17062196767) (lf 12530044397612) (lf 17062196767) (lf 17062196767)) (node (lf 118467) (lf 15349176102924) (lf 118467) (lf 118467)) (node (lf 211217) (lf 6485353923890212) (lf 211217) (lf 211217))) (node (node (lf 7663276583) (lf 25186328) (lf 7663276583) (lf 7663276583)) (node (lf 31325522569) (lf 27432884296) (lf 31325522569) (lf 31325522569)) (node (lf 28628523) (lf 16798746208360) (lf 28628523) (lf 28628523)) (node (lf 212309) (lf 8316453383075878) (lf 212309) (lf 212309)))) (node (node (node (lf 39129733) (lf 26894700584) (lf 8599305704218684) (lf 39129733)) (node (lf 20905766180904) (lf 17477865592862) (lf 20905766180904) (lf 20905766180904)) (node (lf 13040390673) (lf 24460181558) (lf 13040390673) (lf 13040390673)) (node (lf 16593399697584) (lf 6624851241478156) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 9505142734590982) (lf 33337178232) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 16255315509) (lf 25192488) (lf 16255315509) (lf 16255315509)) (node (lf 47643) (lf 8740320487450702) (lf 47643) (lf 47643)) (node (lf 33356411) (lf 7330050785432590) (lf 33356411) (lf 33356411))) (node (node (lf 96909) (lf 13768878748688) (lf 96909) (lf 96909)) (node (lf 96945) (lf 7260785578898476) (lf 96945) (lf 96945)) (node (lf 28625445) (lf 15347303339044) (lf 28625445) (lf 28625445)) (node (lf 198949) (lf 6274934884556836) (lf 198949) (lf 198949))) (node (node (lf 87595) (lf 54041624) (lf 87595) (lf 87595)) (node (lf 61710027) (lf 34145369166) (lf 61710027) (lf 61710027)) (node (lf 16805829165) (lf 6624850704607240) (lf 16805829165) (lf 16805829165)) (node (lf 207209) (lf 6908804147998762) (lf 207209) (lf 207209)))) (node (node (node (lf 52236935) (lf 51213370) (lf 52236935) (lf 52236935)) (node (lf 16655124874386) (lf 12806265531422) (lf 16655124874386) (lf 16655124874386)) (node (lf 108227) (lf 14043770296378) (lf 108227) (lf 108227)) (node (lf 16808995413) (lf 6485350702664716) (lf 16808995413) (lf 16808995413))) (node (node (lf 10884489737) (lf 15376) (lf 10884489737) (lf 10884489737)) (node (lf 8471209515) (lf 17481623703592) (lf 8471209515) (lf 8471209515)) (node (lf 8811378329097370) (lf 16521161138260) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 33349183) (lf 5992633124538388) (lf 33349183) (lf 33349183))) (node (node (lf 26147) (lf 17069842143248) (lf 26147) (lf 26147)) (node (lf 28641168005) (lf 8458840945240108) (lf 28641168005) (lf 28641168005)) (node (lf 29151847) (lf 15349719791654) (lf 29151847) (lf 29151847)) (node (lf 203057) (lf 8316178236731428) (lf 203057) (lf 203057))) (node (node (lf 6588487181) (lf 16517131430936) (lf 6588487181) (lf 6588487181)) (node (lf 28105345677) (lf 16517131430964) (lf 28105345677) (lf 28105345677)) (node (lf 16524543891628) (lf 6696456399899656) (lf 16524543891628) (lf 16524543891628)) (node (lf 215971) (lf 6626917657633840) (lf 215971) (lf 215971)))) (node (node (node (lf 35982468) (lf 26220216374) (lf 35982468) (lf 35982468)) (node (lf 15718443557) (lf 17482429013022) (lf 15718443557) (lf 15718443557)) (node (lf 45639) (lf 8953348182564922) (lf 45639) (lf 45639)) (node (lf 33354359) (lf 8174887770284044) (lf 33354359) (lf 33354359))) (node (node (lf 9716666118187524) (lf 23099103248) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 8809037429298330) (lf 32244817960) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 25475665) (lf 14522662278152) (lf 25475665) (lf 25475665)) (node (lf 32825953) (lf 6486176410133524) (lf 32825953) (lf 32825953))) (node (node (lf 15691169481860) (lf 17486992433168) (lf 15691169481860) (lf 15691169481860)) (node (lf 102985) (lf 65073204) (lf 102985) (lf 102985)) (node (lf 6489412817325690920) (lf 14525088692272) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 197951) (lf 6485629070234662) (lf 197951) (lf 197951))) (node (node (lf 14641547789) (lf 27412961304) (lf 14641547789) (lf 14641547789)) (node (lf 14918915655) (lf 17482429013044) (lf 14918915655) (lf 14918915655)) (node (lf 17487022116046) (lf 6626912288924680) (lf 17487022116046) (lf 17487022116046)) (node (lf 42792976) (lf 8316592164207664) (lf 42792976) (lf 42792976)))))) (node (node (node (node (node (lf 5639) (lf 23128201240) (lf 6627330242932786) (lf 5639)) (node (lf 31856089771) (lf 28479367192) (lf 31856089771) (lf 31856089771)) (node (lf 28105870991) (lf 32241664052) (lf 28105870991) (lf 28105870991)) (node (lf 15195757137) (lf 7331012052807688) (lf 15195757137) (lf 15195757137))) (node (node (lf 52499076) (lf 13768902611002) (lf 52499076) (lf 52499076)) (node (lf 15717386773) (lf 32555038) (lf 15717386773) (lf 15717386773)) (node (lf 6165082517612825622) (lf 14045642004552) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 65400551) (lf 8597237677450252) (lf 65400551) (lf 65400551))) (node (node (lf 8139287) (lf 23110637584) (lf 8139287) (lf 8139287)) (node (lf 16793233965) (lf 45115436) (lf 16793233965) (lf 16793233965)) (node (lf 51747) (lf 14527762571272) (lf 51747) (lf 51747)) (node (lf 203659) (lf 8316176089247764) (lf 203659) (lf 203659))) (node (node (lf 5299825683971458054) (lf 13646872) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 5911824443228325896) (lf 47759414) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 32407669449) (lf 14525090789432) (lf 32407669449) (lf 32407669449)) (node (lf 200005) (lf 6626778876502054) (lf 200005) (lf 200005)))) (node (node (node (lf 68101) (lf 26221245470) (lf 8319479455993912) (lf 68101)) (node (lf 6626779844921484) (lf 25186334) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 10892382737) (lf 14043233425462) (lf 10892382737) (lf 10892382737)) (node (lf 32409246441) (lf 8317823746088968) (lf 32409246441) (lf 32409246441))) (node (node (lf 4830535838627795972) (lf 28505339988) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 33200369319) (lf 53516328) (lf 33200369319) (lf 33200369319)) (node (lf 31765077) (lf 17481623730248) (lf 31765077) (lf 31765077)) (node (lf 33484559065) (lf 8601223407130636) (lf 33484559065) (lf 33484559065))) (node (node (lf 95899) (lf 27669325840) (lf 95899) (lf 95899)) (node (lf 66944695) (lf 23110641708) (lf 66944695) (lf 66944695)) (node (lf 124611) (lf 14522663851022) (lf 124611) (lf 124611)) (node (lf 206101) (lf 6204153822991396) (lf 206101) (lf 206101))) (node (node (lf 14103629321) (lf 12804923349016) (lf 14103629321) (lf 14103629321)) (node (lf 8177645701663940) (lf 34143796296) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62248619) (lf 6694669693491208) (lf 62248619) (lf 62248619)) (node (lf 207763) (lf 6486041923969066) (lf 207763) (lf 207763)))) (node (node (node (lf 51714693) (lf 42793000) (lf 8601229849581628) (lf 51714693)) (node (lf 63267501) (lf 65073182) (lf 63267501) (lf 63267501)) (node (lf 32401366733) (lf 17066890424374) (lf 32401366733) (lf 32401366733)) (node (lf 32303731) (lf 6203738284902412) (lf 32303731) (lf 32303731))) (node (node (lf 54075014) (lf 23096995856) (lf 54075014) (lf 54075014)) (node (lf 16255314457) (lf 16517131430952) (lf 16255314457) (lf 16255314457)) (node (lf 113363) (lf 8742244632813646) (lf 113363) (lf 113363)) (node (lf 66975419) (lf 8597100506931214) (lf 66975419) (lf 66975419))) (node (node (lf 58030741) (lf 24997032976) (lf 58030741) (lf 58030741)) (node (lf 102083) (lf 8949635451745324) (lf 102083) (lf 102083)) (node (lf 64344805) (lf 14524548673572) (lf 64344805) (lf 64344805)) (node (lf 208165) (lf 8174890991509540) (lf 208165) (lf 208165))) (node (node (lf 10492234942923786) (lf 66649112) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 14651005509) (lf 62972000) (lf 14651005509) (lf 14651005509)) (node (lf 32408721101) (lf 5992631513925640) (lf 32408721101) (lf 32408721101)) (node (lf 207213) (lf 7331291494119466) (lf 207213) (lf 207213)))) (node (node (node (lf 52252295) (lf 62998128) (lf 52252295) (lf 52252295)) (node (lf 15718443571) (lf 14043757704222) (lf 15718443571) (lf 15718443571)) (node (lf 6128983214411523140) (lf 8951011720338490) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 6705727163172169780) (lf 6626363069977612) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 7088659) (lf 20496) (lf 7088659) (lf 7088659)) (node (lf 25416263339) (lf 17482160576552) (lf 25416263339) (lf 25416263339)) (node (lf 24422989) (lf 17074673999968) (lf 24422989) (lf 24422989)) (node (lf 17557083503806) (lf 8314801699702804) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 84517) (lf 27681397776) (lf 84517) (lf 84517)) (node (lf 8036082504795268) (lf 23118004268) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61198023) (lf 14524550246442) (lf 61198023) (lf 61198023)) (node (lf 210231) (lf 8175715625236516) (lf 210231) (lf 210231))) (node (node (lf 8199099917) (lf 24989692952) (lf 8199099917) (lf 8199099917)) (node (lf 31863442061) (lf 26868748340) (lf 31863442061) (lf 31863442061)) (node (lf 12886153900119118) (lf 6626362533106696) (lf 12886153900119118) (lf 12886153900119118)) (node (lf 210303) (lf 7331017421516848) (lf 210303) (lf 210303))))) (node (node (node (node (lf 75397) (lf 26221245464) (lf 6697973865543730) (lf 75397)) (node (lf 31859235499) (lf 32241664024) (lf 31859235499) (lf 31859235499)) (node (lf 8389164252632262) (lf 17074673999924) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 15195755057) (lf 6697968228399112) (lf 15195755057) (lf 15195755057))) (node (node (lf 11279883) (lf 26221279290) (lf 11279883) (lf 11279883)) (node (lf 7664854567) (lf 17486992433182) (lf 7664854567) (lf 7664854567)) (node (lf 126681) (lf 8950876160432200) (lf 126681) (lf 126681)) (node (lf 66973415) (lf 8316175015505932) (lf 66973415) (lf 66973415))) (node (node (lf 48049799) (lf 47737872) (lf 48049799) (lf 48049799)) (node (lf 49641133) (lf 27693980716) (lf 49641133) (lf 49641133)) (node (lf 118501) (lf 15344344246284) (lf 118501) (lf 118501)) (node (lf 206089) (lf 7331288541329428) (lf 206089) (lf 206089))) (node (node (lf 30913938566) (lf 33317469208) (lf 30913938566) (lf 30913938566)) (node (lf 31327621831) (lf 26892341306) (lf 31327621831) (lf 31327621831)) (node (lf 17074703682788) (lf 15352409923644) (lf 17074703682788) (lf 17074703682788)) (node (lf 209221) (lf 7331016079339558) (lf 209221) (lf 209221)))) (node (node (node (lf 18092549) (lf 42792990) (lf 7331843665856572) (lf 18092549)) (node (lf 8316454338906252) (lf 12530044393502) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 13040392777) (lf 14180672379958) (lf 13040392777) (lf 13040392777)) (node (lf 32409244337) (lf 5991120222297100) (lf 32409244337) (lf 32409244337))) (node (node (lf 53811851) (lf 33337176160) (lf 53811851) (lf 53811851)) (node (lf 8668436978558118) (lf 62971944) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 25473561) (lf 27412971596) (lf 25473561) (lf 25473561)) (node (lf 17144231350488) (lf 5992632319232014) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 96923) (lf 32532496) (lf 96923) (lf 96923)) (node (lf 50166449) (lf 7049404466883628) (lf 50166449) (lf 50166449)) (node (lf 117349) (lf 15346493835284) (lf 117349) (lf 117349)) (node (lf 220441) (lf 6696735035905060) (lf 220441) (lf 220441))) (node (node (lf 7661177353) (lf 23110637592) (lf 7661177353) (lf 7661177353)) (node (lf 8177645701663880) (lf 32265789516) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 65918635) (lf 5850382196022280) (lf 65918635) (lf 65918635)) (node (lf 217441) (lf 8315629286219818) (lf 217441) (lf 217441)))) (node (node (node (lf 69127) (lf 23128227884) (lf 69127) (lf 69127)) (node (lf 5516420955310679586) (lf 26862446622) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 28105611464) (lf 7472855764734010) (lf 28105611464) (lf 28105611464)) (node (lf 65924851) (lf 6696319497816076) (lf 65924851) (lf 65924851))) (node (node (lf 10876100109) (lf 28476190736) (lf 10876100109) (lf 10876100109)) (node (lf 5624718383880622104) (lf 24989692968) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 114379) (lf 8953900622737486) (lf 114379) (lf 114379)) (node (lf 32828013) (lf 6697969033705486) (lf 32828013) (lf 32828013))) (node (node (lf 10069198377858070) (lf 14595394670608) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 5840188786643076100) (lf 13767005999148) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62245573) (lf 15972892200996) (lf 62245573) (lf 62245573)) (node (lf 207143) (lf 6626916047021092) (lf 207143) (lf 207143))) (node (node (lf 16105367230114) (lf 32241641496) (lf 16105367230114) (lf 16105367230114)) (node (lf 14649952781) (lf 33348972656) (lf 14649952781) (lf 14649952781)) (node (lf 32408705709) (lf 7329637663262728) (lf 32408705709) (lf 32408705709)) (node (lf 205711) (lf 8597928898754602) (lf 205711) (lf 205711)))) (node (node (node (lf 9808650761) (lf 99964) (lf 9808650761) (lf 9808650761)) (node (lf 7126927893) (lf 17479744648222) (lf 7126927893) (lf 7126927893)) (node (lf 32941386389) (lf 8951424037201978) (lf 32941386389) (lf 32941386389)) (node (lf 17075377129684) (lf 8174475453420556) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 47003283) (lf 28476198928) (lf 47003283) (lf 47003283)) (node (lf 25684694683) (lf 28486707240) (lf 25684694683) (lf 25684694683)) (node (lf 113357) (lf 17488066179168) (lf 113357) (lf 113357)) (node (lf 33356401) (lf 6696732888421396) (lf 33356401) (lf 33356401))) (node (node (lf 5263725831013024772) (lf 17483234322448) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 54366919) (lf 17065548247084) (lf 54366919) (lf 54366919)) (node (lf 64868007) (lf 14526160865322) (lf 64868007) (lf 64868007)) (node (lf 205113) (lf 8175853064191012) (lf 205113) (lf 205113))) (node (node (lf 6588484109) (lf 17479744648216) (lf 6588484109) (lf 6588484109)) (node (lf 8317833031813260) (lf 27405621300) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 34288819943) (lf 6274931126460424) (lf 34288819943) (lf 34288819943)) (node (lf 201089) (lf 6697973597108272) (lf 201089) (lf 201089))))) (node (node (node (node (lf 75399) (lf 33337176088) (lf 6697974670850104) (lf 75399)) (node (lf 31856089765) (lf 17074673999896) (lf 31856089765) (lf 31856089765)) (node (lf 8389164117101710) (lf 17488066179124) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 29678185) (lf 8316449356544008) (lf 29678185) (lf 29678185))) (node (node (lf 53287563) (lf 26894727240) (lf 53287563) (lf 53287563)) (node (lf 5588619561984091174) (lf 45111336) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 108183) (lf 8951013599386696) (lf 108183) (lf 108183)) (node (lf 31780409) (lf 7331287467587596) (lf 31780409) (lf 31780409))) (node (node (lf 9857674860046344) (lf 54041616) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 97855) (lf 33331146796) (lf 97855) (lf 97855)) (node (lf 117411) (lf 15347297047564) (lf 117411) (lf 117411)) (node (lf 206093) (lf 8601224480872468) (lf 206093) (lf 206093))) (node (node (lf 7661178405) (lf 13651992) (lf 7661178405) (lf 7661178405)) (node (lf 31327621829) (lf 33334816826) (lf 31327621829) (lf 31327621829)) (node (lf 17074703681736) (lf 16247776401468) (lf 17074703681736) (lf 17074703681736)) (node (lf 216399) (lf 6909078489036838) (lf 216399) (lf 216399)))) (node (node (node (lf 18098693) (lf 83496) (lf 8177093236006972) (lf 18098693)) (node (lf 15179471377) (lf 23110637598) (lf 15179471377) (lf 15179471377)) (node (lf 13040392721) (lf 14592989243446) (lf 13040392721) (lf 13040392721)) (node (lf 32408707761) (lf 6202638773266444) (lf 32408707761) (lf 32408707761))) (node (node (lf 14041895736452) (lf 32263436400) (lf 14041895736452) (lf 14041895736452)) (node (lf 94777) (lf 26862446632) (lf 94777) (lf 94777)) (node (lf 65385173) (lf 17069843214412) (lf 65385173) (lf 65385173)) (node (lf 17144228196536) (lf 6485625849009166) (lf 17144228196536) (lf 17144228196536))) (node (node (lf 76429) (lf 16517131430928) (lf 76429) (lf 76429)) (node (lf 97969) (lf 12530062748716) (lf 97969) (lf 97969)) (node (lf 27576869) (lf 15352399437844) (lf 27576869) (lf 27576869)) (node (lf 217375) (lf 8315216164049956) (lf 217375) (lf 217375))) (node (node (lf 14107828777) (lf 26648) (lf 14107828777) (lf 14107828777)) (node (lf 54368971) (lf 54050894) (lf 54368971) (lf 54368971)) (node (lf 16806894157) (lf 7328125834763272) (lf 16806894157) (lf 16806894157)) (node (lf 200035) (lf 8315766725174314) (lf 200035) (lf 200035)))) (node (node (node (lf 37556871) (lf 47793718) (lf 37556871) (lf 37556871)) (node (lf 12806297306258) (lf 33317480478) (lf 12806297306258) (lf 12806297306258)) (node (lf 32267147464) (lf 7262024408537146) (lf 32267147464) (lf 32267147464)) (node (lf 125557) (lf 8385169370662924) (lf 125557) (lf 125557))) (node (node (lf 6581131785) (lf 34124345360) (lf 6581131785) (lf 6581131785)) (node (lf 8471737907) (lf 26868748328) (lf 8471737907) (lf 8471737907)) (node (lf 128715) (lf 28486713428) (lf 128715) (lf 128715)) (node (lf 16807942717) (lf 8316450161850382) (lf 16807942717) (lf 16807942717))) (node (node (lf 18979) (lf 14183613110288) (lf 18979) (lf 18979)) (node (lf 30789702341) (lf 7473266202549292) (lf 30789702341) (lf 30789702341)) (node (lf 60132005) (lf 15348109172774) (lf 60132005) (lf 60132005)) (node (lf 203051) (lf 6697697108586532) (lf 203051) (lf 203051))) (node (node (lf 88621) (lf 12806265531416) (lf 88621) (lf 88621)) (node (lf 27567950477) (lf 34156379256) (lf 27567950477) (lf 27567950477)) (node (lf 8460567284127916) (lf 6203875186985992) (lf 8460567284127916) (lf 8460567284127916)) (node (lf 205173) (lf 8390121199556650) (lf 205173) (lf 205173)))) (node (node (node (lf 4758337233296296964) (lf 51167284) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8202250773) (lf 27412961310) (lf 8202250773) (lf 8202250773)) (node (lf 8600134121530516) (lf 17479744667706) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32946899156) (lf 6274931663331340) (lf 32946899156) (lf 32946899156))) (node (node (lf 9714463336047620) (lf 32526352) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 8809175004832938) (lf 32555048) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 48671) (lf 17486992439408) (lf 48671) (lf 48671)) (node (lf 33350241) (lf 6626776460582932) (lf 33350241) (lf 33350241))) (node (node (lf 30646815394) (lf 34124382224) (lf 30646815394) (lf 30646815394)) (node (lf 54365831) (lf 54041652) (lf 54365831) (lf 54365831)) (node (lf 6489413298765219912) (lf 16383600024618) (lf 6489413298765219912) (lf 6489413298765219912)) (node (lf 199997) (lf 8600951750447140) (lf 199997) (lf 199997))) (node (node (lf 14642600461) (lf 17481623703576) (lf 14642600461) (lf 14642600461)) (node (lf 106063) (lf 27674057780) (lf 106063) (lf 106063)) (node (lf 17487022118118) (lf 7330462296989704) (lf 17487022118118) (lf 17487022118118)) (node (lf 25007256592) (lf 8316454725253168) (lf 25007256592) (lf 25007256592))))) (node (node (node (node (lf 83595) (lf 34142485528) (lf 8316455798995000) (lf 83595)) (node (lf 25412586125) (lf 17488066179096) (lf 25412586125) (lf 25412586125)) (node (lf 15187877453) (lf 8457055581008950) (lf 15187877453) (lf 15187877453)) (node (lf 29676113) (lf 8316586795498504) (lf 29676113) (lf 29676113))) (node (node (lf 53302923) (lf 27431598156) (lf 53302923) (lf 53302923)) (node (lf 24878343831) (lf 26664) (lf 24878343831) (lf 24878343831)) (node (lf 8670640303869078) (lf 16519550525512) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 31773241) (lf 8597924872222732) (lf 31773241) (lf 31773241))) (node (node (lf 79387) (lf 65073168) (lf 79387) (lf 79387)) (node (lf 17062194719) (lf 12804923353132) (lf 17062194719) (lf 17062194719)) (node (lf 118435) (lf 14525079255052) (lf 118435) (lf 118435)) (node (lf 220433) (lf 6626091413294116) (lf 220433) (lf 220433))) (node (node (lf 6587436553) (lf 32241635352) (lf 6587436553) (lf 6587436553)) (node (lf 31329723081) (lf 27701320776) (lf 31329723081) (lf 31329723081)) (node (lf 29152811) (lf 5779876012365832) (lf 29152811) (lf 29152811)) (node (lf 218453) (lf 8386822127777830) (lf 218453) (lf 218453)))) (node (node (node (lf 43324037) (lf 27431573544) (lf 8319479992864828) (lf 43324037)) (node (lf 10703752284622864) (lf 26654) (lf 10703752284622864) (lf 10703752284622864)) (node (lf 15187874321) (lf 17479207796790) (lf 15187874321) (lf 15187874321)) (node (lf 16593399685296) (lf 8313701114325004) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 37557382) (lf 17488075881592) (lf 37557382) (lf 37557382)) (node (lf 7664849433) (lf 32241641512) (lf 7664849433) (lf 7664849433)) (node (lf 42571) (lf 14596210468942) (lf 42571) (lf 42571)) (node (lf 32831035) (lf 8315213211259918) (lf 32831035) (lf 32831035))) (node (node (lf 113293) (lf 14043757704208) (lf 113293) (lf 113293)) (node (lf 94897) (lf 7471891813004332) (lf 94897) (lf 94897)) (node (lf 30722629) (lf 14523474927652) (lf 30722629) (lf 30722629)) (node (lf 199973) (lf 6486041118662692) (lf 199973) (lf 199973))) (node (node (lf 10488934528992266) (lf 49176) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 54367883) (lf 55623764) (lf 54367883) (lf 54367883)) (node (lf 6561611630829422668) (lf 6695219449309192) (lf 6561611630829422668) (lf 6561611630829422668)) (node (lf 209257) (lf 8175441552633898) (lf 209257) (lf 209257)))) (node (node (node (lf 39657095) (lf 54085198) (lf 39657095) (lf 39657095)) (node (lf 8527424342803602) (lf 24452819998) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 124627) (lf 8950874281383994) (lf 124627) (lf 124627)) (node (lf 16808995381) (lf 6626088192068620) (lf 16808995381) (lf 16808995381))) (node (node (lf 9575649051678728) (lf 13646864) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 5660817894048293914) (lf 14595931543592) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 113245) (lf 8953351672225876) (lf 113245) (lf 113245)) (node (lf 6885977045520137278) (lf 6203739358644244) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 84643) (lf 27412961296) (lf 84643) (lf 84643)) (node (lf 30791801541) (lf 14591647066156) (lf 30791801541) (lf 30791801541)) (node (lf 27577895) (lf 15972892725286) (lf 27577895) (lf 27577895)) (node (lf 208177) (lf 8597653215539236) (lf 208177) (lf 208177))) (node (node (lf 14642600491) (lf 24460160024) (lf 14642600491) (lf 14642600491)) (node (lf 31867642573) (lf 13768878748724) (lf 31867642573) (lf 31867642573)) (node (lf 122479) (lf 7329775102217224) (lf 122479) (lf 122479)) (node (lf 199555) (lf 6697286402335792) (lf 199555) (lf 199555)))) (node (node (node (lf 26879528068) (lf 16517144830006) (lf 26879528068) (lf 26879528068)) (node (lf 15718443541) (lf 28486707230) (lf 15718443541) (lf 15718443541)) (node (lf 61017) (lf 17067427295290) (lf 61017) (lf 61017)) (node (lf 31780407) (lf 8315625259687948) (lf 31780407) (lf 31780407))) (node (node (lf 55913107) (lf 12530044393488) (lf 55913107) (lf 55913107)) (node (lf 96829) (lf 17486992433192) (lf 96829) (lf 96829)) (node (lf 12391577405141072) (lf 15348101308424) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 31777377) (lf 6626913899537428) (lf 31777377) (lf 31777377))) (node (node (lf 85543) (lf 33318563856) (lf 85543) (lf 85543)) (node (lf 14114132549) (lf 63540) (lf 14114132549) (lf 14114132549)) (node (lf 33483510503) (lf 15349722413104) (lf 33483510503) (lf 33483510503)) (node (lf 208191) (lf 6626366559638566) (lf 208191) (lf 208191))) (node (node (lf 14645746189) (lf 16520352668696) (lf 14645746189) (lf 14645746189)) (node (lf 6020121941324106766) (lf 28479367220) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 17486886587598) (lf 7330599735944200) (lf 17486886587598) (lf 17486886587598)) (node (lf 51181584) (lf 8319478382252080) (lf 51181584) (lf 51181584)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbb82f6104843e110804e0249bd66d49c4e6e082b60468b3a1e788ca0e186a63a98fbe3c245b716d8bba10684166d49c4e216a14e71187de1e796e94b5cfc23ad4e2f0c5831a00a8a320ea4e132b49c492eecaaa85a45b72aa82be0bb8aaa83b82be16d8e2e6f585b67138b3a83b8e120ad843e8539b52711811a1e78a762ee838538bc45a02282f516ddbd62aa82be1109c2638b85aa16d9bfe848801e0bd4e2f1119b521109c266f582b685c885b0af961a4b585aa84783ae38b82f6007a12a715885a848841a1109bfe6f585b6709612b0af8e2e0bd80926e0808a6d4804e84783ae8539c46586850a70984121109bd6713a1a2046879e84a838538be11e0eb961a4b582be2a88aaa38b9c566f5a18a6d4843e70985b613c9bfe8619c0d862e11e0eb8aa238b9bd683b9bee2a59c4a7138c328688a5e8539c46851c066046879e8518b8583cc2be83c4bb30af8bb1861c5aa16c9c3a14d84b212b8c9a0759c561429b813e4c1d68484e173858f9184dcfbe3a4561b0ad9bd60af961a38b8aa210682ed586c2ba6ff82b66f582be0eba18a0ba4e2f216961a38b9c554b5e0ee6fb82be4b583ae0bb82ea2a8808a71383ee6d452d78539c4683b9bee0afa1362a882ee0bd8442111841a007802601380927099b526f59b82046850a13b84d67159c0e6ff8c9a12d851614ea1866ef8ea63aa8e063828e964b58ce20d08d5271261378539c460af9c4e2169c56868961a38b9bd686a82f6013808a6d4811a1e7a13586ac85a715961a38b9bd68689c4e29ca14e711a0ee6fb8a967128c3286a9b5210f9c2636ba0a63e08e063a9a18586ac11a1e78bba0e2614f0af809a85361a729c8686019879e1a98cc62e2561b71382be84482ea711808a6d487de1e79619868c85a7159c4e0af8b322ce9bd638b82ea00683a138bdc4e83b9bee0af84121059c266d484f2136850a7039bfe6e080920bd8a262a58aae8259c4a71187de14e879e38b9bbd216dc4e83b9bee0af8aaa0bb82f60078026013808a02680926d49c461f79b821e78e122168b322cd8b3a7149bd61049c2613b84d67039bfe32684b6296853a2b19bbe7128e2f0d0954d384e1a2713485b7138a761e786862aaa0ee2e18f8a3e38e0e3848f1238b86a623181ea054811a6f5841270984ee1359c0e6ff885a3548c864fd61a330e9bed3a6ce0e3a660f783d9bd5867cb3a0e0619b2d18b4a26e61870eba0ee8619bed865c28e26e619311ea18f3a48fbe3ac618b0229b52006a0ee6fb82be0f983ee7099c4e856c5ce856618786083826d48b3a1119c4d860c11a0ee837d4b5c3062ad8ac24b58a5a714879e2d09c4d85fcfc23aa617b005801a0c78a320e842fb0af801a0be617709385f185cc11a0f386120dfa1263ba616f0af82f985ac2be0bb4e278498e25859c68a0268aae1b361632908ba9857c68a0268aae1b4615b2d383a5855ce1239361530af8a960bb61273ef8ea583be0ee84747eb24885691f7c7ea26487dd83bc2be10b842610a84027139c266d49bd6849a0ee711a14f2ab82f5852e0ca0a561470548f8e850cf4e38b613f25aa13b27688ed84dc38a84ae12a3a9613338aa12f3ed8f1183bc42a6d4806610b9c4e1e78a761a1842670984026f5a1260468b3a0ad83ae0af82f62898aaa7158dae2e28f823e28e063838ea63c4838a1a985aa16d88ca6ffa0ee6e0612b38192d5849c11a2ce82b60eb82be007804e02680927119b821a18a761e781523898e2a3818e0e3a98f120e286a616a85b62329bfe715a12332684b9847c2be846e112711a1160bb80926e0808a6d4804e00686860af8a222978aa22aa9c4e715879e23286a63c48e0e38a83a26f5811a0f58151845c2be0ba61130af809a2ab82f1843cf8a842cfb63a06107030831d840ca7a01a82e583fcb6204f83a583ec1d632685ce12e60f71739c2583ccaaa32684ba00782f983bc1d612e60eb19c9c0d4b5ce26054529b2d683a12eecb863a98fbe3e04bb312b84b20078a260be487f11288632ec8a222ee418f3f48e61062c18a00a818d216cc9a33a484b6e79c261409b8120fc83e21f884a21888364b1483f216884a4a8883e4a6485b21699122109921216c8722169909091c2ca091824e12e52af49692d633192fd21fc87e219884e654484b4ab92b62129295838cd3283860e70298abe0c260e330b8d9e67960df04f89b92cbc1322d383a92cacb2e2878b296e8c3420ca9ba182fc9f282f60db1cd871a24f60d72d68bf1349cb5e0e84c9f24f89ba3278a5a3628d251d8cd963648a591d5c7622468755834c68a2388aa61b560cf2d58b5226e60cb091824a01260c73f28f39830c9f21b7876e222882182fc6de20a60bb3638dcd82dc76e1f560b36eb9be20d29bf12fecb5a0ea4bf72fe8a322fd60af08da0ab3988fd239445ef0e683a20938b5e2d889b917ac5ee26d85e9829cb3a2e060a3126853104bc2160a74127049812e26e609f02482f9826c2b616c8381825c1d612d60930ab82dd) (ReplayFast.packedGroup 6 0x3be8ea63a482ca0729b9e0ab851612985360c08ab62808a122b09c3a000800e02a9c526db86d60b7838639f9bd63f08b5a04c8eb60ea85aa11e86423008db62fb46d70b281ca6e783ae0f783da0ec9b527099bd604a85ce0e641db6ef9bee0b281ca6e781da12b84b63269c5628281ca6e78a8216a82ae19c9bd61739c2614182da3a08fb63bc8e4519ccea63a483820df8a120038309076cea66fb82ca0729b9e0ab803a007804607181de07681d66e0806a19c871a12c8a262908c8a3298ca23269c562a0850e0b88e823a18fb63e78f8a3928fae382879a0e98a72709841e71386d63678ccd1b5c1ca6e78a826839a1623188ca71186d21b5a0da1e19c4a30c8b8529cc1ca6e7850e2a08e0e7138dae29c8b89383c1ca6e7850e01a9a0e68581f623188ca71181fa1b5479b0729b9e01a82ae1438a820b88e863e78e4a3a99bee6f583860469b525838e0e114879a07d4e0f0729b9e01a82ae1438a820b88e823ed8f8a1129c4e30e8d9e8294e0b0729b9e0eb83b20e99bd51c6c1ca6e7871a282c3da0eca0f51c6c5aa0729b9e6e0806a0ab83826f585ce709884a1cd82d519cc1ca6e781d66e0806a3a98e926ef9bee0ab8a06284830a003867216a871a6f585ce709884a0f682e21cdce823ed8ef2184471b0ab83b20df46730729b9e0759b820b284b23269c56143953d129c1ca6e782ae145853a6ef832a0c1449f04681ca6e7806270e82ae39e849e0e1837e2818b3a16a85b216ea0927139c266ff84360b29bee0d683520ca9c4a7039bbe2b4853a0c8802e12b449f39e81ca6e7806270e82ae6839a163ab8e0e3b184a66ef86720b982d62828a5e29e8a8229b8a860ca832e7139c567129c466fb9c0e3548c6a10d8b2a2c79c261c6873628d8a3e2b285b224f853e6ff8526127453f14f81da12d46733ab8e0e3b184a66ef8eaa3828e9639e837a0729b9e018814270e867271384561178a7a824832e83a46730729b9e0ab86727158a9a586a0922808a6e0c19c4a14985226ff9c0e3269a133548ce1586ca9a0729b9e6839a160ca832e0cd9bee7039c4a31a84363549c262128b1e2ca84d228d8a3e2b38aca6ffa09633a853e35cc96a24f46730729b9e2a085068249c260ca84366fb44a73c28e7a0729b9e0189c3a0b086727128ad21299bfe1559a128248d72711961a713a11a71584fa141850e7039c266e0853a075861e12b611b2a29c460729b9e326a11a31a9bee33883523549c0d846ca8a1a18b221be86a22318ced586c6860729b9e0188f823c28b3a586879e8698c021a79c561bea0ef2a38b2135ccad20b081ca6e78d7271584fa703853a0c6609f3138b2135cca920728d726e75a130729b9e2978a822a19c567118d733268ce233b8d522389c0e13d9b81155cad20b081ca6e782ae6839a160b98a5e29e8a822a19c4e7159c46326868a2968b922c78b22350a0da15580ca0c844a719c9c4a2b482c239e81ca6e780620ab85ba35c82e62828a5e29e8a822a1849e1299c4e7159c46145851a07483227039b820058d528348b9e2c74d7319c9c4a2b48f0a0729b9e13184de1389c0e6e09c563548a8e2c986fa35c9c46682c8e233c4d730729b9e01886862a186a22318cf119cce7a0729b9e01882ae29ba0920b9835a0d89bee703867235c4fab03383213d2c0968344d730b081ca6e79c2621284d21419bfe715853a326a095358cd622478d713b0cc4211e4e073a98e063ba8611397ca422fb4e473688615386cb4e2ea4c8f3269c55283caa22ea485b33b9c551f2cfb63e247ab86384851e6c8c62329c461e2c68a16dc7ce1b542f31a18a7e23286a50bbc2be82741fb1f287aa26e41cb0af81ca0eba119072c2ee70985b671582f2283804e0229b520269c460249b8236881c9073cfbe3b041cb2169a12682861a2328a7e1a18ef23838e463c48faa07d81fa1a886a633381ca07389621e6878a323898a3d282363868e5d3ecccce07da1563ec4cd30af8aa20bd4a7333387868684a0f83b82be0bd8a962a89c4a32185b671582ee7099c4e36ba0ee6fb8c3221698210bcc2ee16d9c560bc9b5229c8cd22818a0e29f9c46844841a6f5811a0e18ea63818eea7099c562168da21864cd30bb9c2616d9c563688cd1868c8c6232a18b1b59c45031c0c624f4cd329c8aa20af8cd20bd61871a286d5334c2ee70985b6715885a02680927119b82232861a3bc8e0e3ea8d36334553b033893d29ce14e0bb9c2616d9c56713953a0bc9b5221682be7118a726e080920bd61732b18b21851cac62c7612b3e78fad29cc79e019868636b8a72232861a1a9a12e3bc42f30af808a0bc844654e82f5847ce0e3bc86195bacb8211e92d63e1553b713885a83b9bee2a59c4a30c836e321957d0bce0ee6fb82be0bc8a962a89c4a7138c320db8c8654e42ef16d9c56216a0ee6fba14e7118a7e0bb8a962a89c4a7138c320ba9b521f7879e59184125869bd50bac2be022843e0ba561b2cea1450bbc5b6715a14e7118a7e1a182be)) (q (ReplayFast.packedGroup 6 0xab83b207e9c2610d8e7a3ef8ea619c837e6ef81120479b6e0e0c0c205f41fb0719bee0729b9e0ec81da70385aa0d482ae6839a1617585d207e85b639e8e7e3ef8fc23a98eb6860a19e11e9b527138c02393887d07ec1c66fb81ca6e783b20769c0e0d482ae6839a1613d84fa6e09c561c681fa0b78e7a3ef8ea6860a19e0e09b527138b32393844a197ca9a2ed41fb0729b9e6839a1607e45b70769c0e0729b9e0719bee0d485b510dc1da70381ca6e781c66fb835213a843504ec13a26e45432d3839d071c66e150865e5869b520729b9e09e9c260f09bd6150865e5869b5207182ca0729b9e173812a70983f671386d72d383a1197c1da70381ca6e7865e13a8799197c1c658341fb2a18a7a7119c4e02581fa83445b70729b9e0ab84360b5871a709454370e81c60b286d616d9bd61509c2619785b258545430769c0e0729b9e0d89c4a0719a0e68585427138c6a2a28baa2188a422d28b46277824626e46d770e81c60b286d66f5879a19785b254d46d70b286d629c879b19e9c251b5c432071953116dc1c60769c0e0b281ca6e7832e0d89bbe7128ad216d465f0728c8a6e7455331a8a8a2b48b1d150c1ca6e78a7a10c81c60769c0e0b282ae0cb9bbe2b4849e6db855216d9bd62ce811e0e18eae3ed8e820b9a10215045b70e6802a0c745530729b9e0f283fa6f59b52129c12a0e644330769c0e0729b9e13d84fa6e09c56101c2ca3e441f70b284ad071c3ae1019bd61299bbe07180c210c9c2607d81da70381ca6e784ea10d8e7a3ef8ea60b2831e0c58ada15486d5127cad284141f70769c0e0b281ca6e78362384831d071db6e1019bd604784a66ef83ae0769c0e0729b9e0ab843270984ea07181f610d8e7a3ef8ea60e18b3e7148ada1e644370729b9e0ab843507dc3ae0729b9e0ab9c3a16c837e3ab8ea63ed8fbe3a0849e0b69b5229e843a71341c70769c0e0729b9e10c9c2613a84a66ef81c61019bd60eb82ca0ab83627128ad21e69c3a16c837e3ab8ea63ed8fbe3a08eea12781f61859b5201c843a7119c4e1a28a9236b8c8e29644331019bd61978431129c4066f581da703866e129438b02a82ae16d830a2808a120b6a0a60e245b70ab8e923a58fbe3f08e7a3aa82da2818389129c1ca6e7832e0eb82ae70e852210c9c2613aa0ea3ef8e7a10dc2da12982d629e9c5616d9c4d10cc3ae0729b9e0ab843610c9c4e3839b512adcf9e3bd485b47991e237e91ed155cac62fb438b0478385071c3ae1019bd60e29bbe0719b5210e9c4e10c81ca6e782ae0769c0e7098a7a13a832e0b68e7a3ef8e923a9855619b9c39155c5222ad438b0769c0e0729b9e0719b5210c9c2613a843a7138a7a2cc8a321019bd60eb82ae15582e6001879a70e85b238183891e6c2ca1548319155c4327098b320eb81ca6e782ae39e8fbe3a9879a0e285aa155479b3a08fb63bc81da70381ca6e7843270984ea10e9c4e28c83ae0b2811e6db80c20c9855270e85b23698615155cb320729b9e0ab838a16c855670e41c72cc84066f583ae0769c0e0729b9e0ab806204681c6713843670984ea07d8e0a39e4557154879907dc3ae0769c0e0729b9e0ab82e60b58a6e0cb9c4a1559bbd071c1ca05084062da845e6e78a7a0188a420eb81da70382ca0ab885a231862612e81c60759b8213d8e4607d485b07284066e78a7a6f5811a0188b322918a4228883ae0769c0e0b282ae216879e8469c4600780966e084f60b98e7a3ef8ea60e285aa12e485b0729b9e29e80622908a220ab815238a8fb63a082e613e8859846c7861e7a189101c40a6d4840670983ae1039c4e36981ca6e782ae29e80620769c0e70984ea0b9a11e3a060f704c83a1076c67e07660eb3a48ea62ad60a78498e79826c2ca32684b5684c2ca32984b53c6cf4e3c6561b0729b9e0f183f283d4faf84d8e793bec2ca28984b53b1ca262908bb5393c7b21f489b9391ce4e0b98f4e3a24e0f2ce811a1278e0b8498385333c7ae26e4a730729b9e0fc83f629c9b51322c3f20f083f66d49bd629cdc4e04a8b4e29c4ab716c83820df8a12003831129cc40a0e9484b1b980490c8c68623286a1076dbee0729b9e076832a6ef853a0b2835a7128ad20c880ca033802e6839a1612d8ca224f8d5a16941db076853a0b2884a0c5853a282c2ca00b84b5212c53a0b28a360c6479b0b28a32290832600b84bd1b5dc5270e8b3e826453f39f92d611e41db6fb81ca6e782ae0768fbe39e853e709884a1e686d60b7479b0729b9e2a09c563268799212c2ca0729b9e0eb83de0ec83e26d49bd6713812a856479b0729b9e2978a6e6849c491c6c1ca6e786d701a85430189b820a19b5114fc1ca6e782ae17f83da1299c5614f9c4e29e82da0b7884a01380720759c46238820514fc2ca326853e0729b9e0ab9a0e6858a9a16d82d60b7884a2a18a6e8259c4671285421a28096238a0da1b445b72a681ca6e7804e01c806a0189c466e09b521a288e216d44a70ab8a8214182d9076dbbe6fb81da) (ReplayFast.packedGroup 6 0x2386cd890cca6825623f083817608b8f2b3968f2988ec89288262371b6817688d8f29395ce5623462373c8871188cc1ea395a22f27481ea33188d1878e1a63ca46b725a8cda1ad95313b8e1e23b8622b05d89e5889cd8e37262233728dc618b8bbe0a98802887cf2e39b410f02f810d886c1ea3a462178398759884c12605b477b1de8bda207620f057a2013cace6a3ca89e5205e0ce2058781882c6de2086207084857608d62031dd87d987fc212161823587ec0821b261f72a68ba93e5c21e3e561e33d38af16ffdbfe1319b9d33cc76e2074ce733c8a2633961db824837e12261bf26087fd85ecd2237261032a486cd395ce5608b60e724d8d6d711c0961b35ba31b7874d3f2c57e8764fc30878fbf02e893d3eec6be54c4fa32a68a9e3578f9f24d874d3e5c21a0124e2b3358e29279c9e687845ef0b185ed076caba0764f87142a1bd3c9c8923c94f7f2789c450b7ca860b74e2f0b18e2d129c40a12945430b185413dbc33e6e84dbf0d3a0e5128c2c685e43870aba1010a8c9ee0a843030ac83010aec2ba128430b0ac83090c4c2b20c443070ac83050adc2b60e1438f0ad838d1a7c6861a746a31a186a11a9c6861a942db0ab82d90b9c2ae0b947ff27987fd234c8b223448cf22c88cd0aac9ee0aa429b27b82990a9c9ee0a949eb27a8dbd201c9e6201480327988010b8c2ae0b842d70ab82d53d0cfc23d04f0f3f08f0d3bbcfc23bb4e7f3f08e7d3dacfc23e1490f3ee890d262cfca2624f033c08fa13d3cf023df4f1f3c08f1d387cf4e3874edf3e78edd392cf9e3924a1b3ef8a193d1cfbe3e54e373ef8e35286cf6a2864f433db8a19262cf46262490f3d0890d87ccabe0c3c2b20c361ef085829f27b829d87ac95e27fc9e227f61e700e84b9239c96a27588e512bc2ca12b4e0b22d8e090bcc06e0bc60f70b1a0f5841c2c28414c8f0b18c8d2cbc2c62cb61230b2a121349c2c634960bb27da0b92fec2c62fe42f70af82f51b1c68a1b146d31a286d132ac8be32a41e323081e10c9c2c20c9439b0b183990c7c2c20c7431b0b083190c5c2c20c548f722d88f523ac8b623a48f322d88f11e0c6921e046cb1a286c91b3c68a1b3482327c88211bdc68e1bd43ab0b183a90e7c2c60e743a70b183a50e8c2c60e8482727c8825207c9f2207482b27c882920bc9f220b4dd727d8dd5371c9f63714dcf27d8dcd6e7c1ca6e75bff0719bfd12ec2ca12e44bf0b284bd12dc2ca12d44b30b284b1825c2ca8254dcb27d8dc9374c9f6374561b345961910dc2c610d449f0b0849d83fc2c683f61e30a689821ff61df00b8205876c212383c95e27882366d48e0d875cb1635761d301d80f9873caca2c961cb27c86de24f61c76d29cbe0d39d31870caea1c561bf13f850e7aa61bb3598d6e3358e451c9c72624f61b715f82123a44f132e187cb1f28f1186ccaea35b61af2a58b2186ac9ee083829d869ce5a08d4f233ee8f21481c0e24815a0f1b687113f4cd0a3594f6308382313cfc0d608d412f27b863e04b465327d86513c9c6de6834f073d88f3d38fcf0638f46d73f48f2508ec2c61b5422b08e890208a56af48288565ab48e722d88e5381c8b638161a3248893a359619f3438afe357618b27d8d0a37260b37c5837682c6183224a0bd157c76e26e455b156893a157615b0838e91855c99626685f184fc812062613b22da13d847c532846c5be3b48ee73f28ee583ac8b21a688cd834c07605b4ecf3f48ecd829cd163478a593e9c8b684e4f2f3e98f2d828c0da08d457b33f857a828609f13f822d715c8be26e5c533448d65712c0da08b5c47255887a27f5c3b02b810139dcf0639d5b8339a85323b5cfba3b55b533d68e5b3ee8e59685cd0e3418a59683cbe62074fab08486326834e633ea8e61683c95e27882424b5829d682cd8a3618a59586c8be3618ca923bc8b627588ed239c6aa23955372a28ba954cc8b623944af07584ad4b5e0aa08c410f1b9893d042c10a005810d391cb0a391529b2b18a8a8274fcf35b8a8e33b4fc72f58bde2964fb715d85313eacfd23d44e9325488b23a44f933448f3b25c8b1635b4ef73f48fcd3bccb163214eeb08d84ee08b4a0703e8759194c6522814eaf0908d7e27b8216126863216f8ee63f28e660a74eab1b7875d3a9cfca3f1451312685113a4c8d208c8e573ce8fca3954e833638d0a39cc9f61928dc9391cd0a27d8afe2968d8a2f58dc538ac8b6336a0ce2964e1b3d88e71384c96e3594e0f25789fd0b7c0720b74e0b25a89da23a4e0727586aa23a4c8f04a9299322cae22b7893d29ccb5a2fb4a073638d22372487f2998d322bc479b0b08ae23ea47372908a4a07784b91c6ca8a2ed46732a99a09175ca8a2c745b7354844b2a38b1d10cc40e38641fb0eb8ba9076cdba3058bc5071c1da70381ca6e781c66fb835207e843254f44372d3812a10883a50dfd2d639f41fb0769c0e0729b9e0719bee16a81fa6f585ce70984ea0f6873610d41fb0769c0e0719bee16a81ca6e78352))) (q (q (ReplayFast.packedGroup 6 0x2aaa16d520d48218e970518dc63618f94855a3c01a00e82055a2c9c2856494f256894d5a0c16a118567f08392d686a567b2248c81503c0da383494f253896650356771cf871e24f4acb2b38aca24f5417505895e66a5673606980e379981159bcaa2111a16d599d86e53f863e6725663330925d33eccfa33f987d593c5f234985e958fc01a0e8535f274935d3c1c42208e4ecb3c18ec9144c606144563b85f8eb558dc6de224875d58bc24e8ad46bb1ae82023824f931688f91588ce628b7422b0358229481c0d6481547b25c8b161d3535f0848cc64d754771ab8b961f5546f82aa25951ac4aa33b546700680fd518c5a2714545f208a0d5516c6461a04a0f2d38a0d4d9e21e201535f15d8e91485c2326d4a2dd484ce5a08b520f08b8eea08d920b13285bd480c5923cf51fb04a83a146dc88e209509f02da1d13f3cc6a3584e5782584b60a5803a007816d1fec7fa278d62658c88cf37d962d1fee29e42787fa4d6935e4d9918e4d8930a2338de24da48cf2708d0a3a0934e0908d7e233a2da8b2934a25c864e4d48dd221e8f7e2ef8be63d493561b586da05d8805233c9f627089e222c8e66063898a3d487668b78f7e21593523c993551fee29e3f387fa39588ce08391b65168fd758c8de258d47fb3f3909e1fe85a23448f3a5b18d121688f3a47e47fb3f387fa395d46e51d8de251e47fb3f387fa233d6be5ad8de25b047fb08389ee25c8fce8a7909e22c91b648296c65b396665b48b162748d7a340863e39592025a08f3a358a24a090893632b8e6639a8e1a831898a2438fd623389ea1a587fa1d388925ac4e575b389d2083a29e39588925ac81760a98e66831a22e593520b083897242789c247e8b16482883239592023ce8d6224d8cae1d386962338f360639212892a25a59c4e572c58972188824e4838f3a358892a24c89363438cae1d3875e1a28aa602080d28618e5627781e60a587ae26e92161d8520f2c5897219a867e3208c862d08fa22ed920e357a19e24d8d061d3875e1a286b2296921700c80f9483ccee3258c9a17c520b2c589c225c96ca8b78f3a3588f5624d8cae83188ce1a5875a034920a48352135a38de25a2520f59b8de259c520b3f2952d47ed6da37896d546dd20e4848de24854fcf8a7909e46d864e3f39456588820e3428dd23a091f651691fa21e885648251fb47ea2dd516d6ce5a780da8b851fb0838dd23d48f563d6818e8318e5a5a991fa090829a05d96522f99649482d6a22f9969547ec6d606396765a1a22a2f996793f3cd0a1938dca36189723f351b78a7909e51991fa51a947646d945e5188212036a23251651fb3a091fa5af96b6482969a598967e272963e89651fb08391fa5ab966e59780da88c96395abc20e3a096ae86da25a3998e6a8318e5a5a9964e21e96415abc20e5aba25a3998e6a063a0c63968f525a9964e8b7c9c227f62d32f9881d86dd67621e9681869c9c23df56af59d968a5a089d23df8f52063a2d158fc18e3d48f7d480c20e58fa2dd47ece8248491fe480a25a399a0c688b91f9519cd0a8a7a1b65aba1a651b94722708f3a5b2866a2158dd22f994655abcd0a5af96b65ae89ca3ce96ca19a96ae8b9cbe637461a7083a1a68b7d66e58e952e035a231869c20e3a08d0a58f8f3a5a1a25a54b8e6a035857e869563f083856e54b80d608d8e52063a25a5a2a23258f61b786d952d427d09e8a7a2de4d796b65b3920e5a780da51b820e8b8e2325934fcf1688d223f38fd18b7cdfa58c62db378a25a4da8e824d362d71a6a05d8b4d61289696158b3cac668262cb404900e3428e824d3a25a4d2864e8b1c5a23728dd23f48d6e3628d862b18a8e29656a707aa22e08b80da5a962af3618ced5b7da0a37156cb15ba2ae54b509f42789725b796ce37c96c95b7d09e25c8dfe5b7412f394897a063812d8b0c08a85b629b2a690a32d08a59427e29e8a6963237e8df237790a24d7909e48396ca5b48d0a3a0946e35b96820838b062c4824254ba2a2035966618c857e82ba1ed8afc0d61648e0d8aecd222faa2a1852c01a85262b736385f1852c9de057a149895c17689588018acc2420a641bf06f829a050823e0a562af0358e0e3f2820e51762ab05d82998a9c9de26e62a31939a0a372624b090a2498a7e29e4d6895e5ad629f25489464d7629b8a68dfe37c96cd8a6e29a5b296df37e96dd8a6e29e15b85a254ba29a86d629f5af8dfa5ad629b8a6966e4d996ce08480d62708882383629b37e89d2599964e4d7821233181ea0358e558a5c0d63f261b786d92098a4cf1e3a3628f03589ca3f261b7463920e48491fe47e89c207a8cc686d628b1bd893d897e25e0a662873258ce1375cd8e3756283891829589fc6de207627b2f98dc51b2c08e1b262772a986d189cc1760a8622b1b6a22982dc88e82d626f3428d6d89acd0a37162672aba1853d7cf2e3d76263234a0c63d589fd897c9061ff625b18c824287b62572608299894c6de229624f24d882d892c63a86a6247) (ReplayFast.packedGroup 6 0x3a0916a3779165925cdfe37c9165924e3962e98b463715ba32249ba1923c8e21b4561f2b18b5229651f7587817647d648b04ca4732d683a16b5e48a91c9ad60f69a7991cc3b691c648b6bf9a820f09ac591bc01600a816d6c2e46e92283da0fd9b09922da820fa9aa51e2c08e2a78789436d0da4378a59921c1765db64472b48a9685b9a4b005831d690e4466909a260fd9a49902e40a582648367399e691fcde267a4f0704a8f0591ec3f66c55dfb0b282c617e598b27c89f64b4998a21e992d32accaa2964b672d98a5936fc0aa77e42b30ac8dbd67fc0b603e59f767d99fd91dca320e864730ec9a9991bdb2e6bf83e26a6646b04a8399919ca968b05af76bd83ee6c56463151a45f2b48319916e45a68d9a420f69a25916e45a6a083e66a6645b0f783f26bf6457090a1a9914ca96913c07e85b644791183fa0fc9b2d912ce8a38780e5911da9a0ff9aa55a4c79e5a45a9f1fd92c5686da060d59a9967dd9f668683566a759f70d699f5910cada0c95b0337893dd6acc74604059ff6a099fe0d99b016abcad20c95a7369c9af66a0832e6ab5a739109a720d49ab1910c33a0ca9a9190fcb3a0ad59f70dc99f590ecada0c6643737a97a990ccd662c7642f030831590ad7a63788dde5e364272cd8b85908da9a6bf832a6ae641f02d831d906da9a3699aa5905c0b60c564132b4831d6afe4129059a720d69abd905c3420ca9a9d904da826c083366ab640b9028de2903cdda57a640b5808dea57b640757a8de258164032a08c9233263ff0c7803629663fb029a3d98fdc0b68fccada0c763ef029830d856cb3e0ad4c1f29b8c1e2aea15a0b663eb307a3e72ae8af58f8c0aa8f663df551956a18e94458f6cac20c263d737a99d18f4c9f227d8b5a2b18bfd8f3c1322fe55d3215888257463cb3d4a2df251a2dd8f1c9f2511817655463c347c91e237891ed8efc30a8eecaf68edcf4e3a8483b20e91d58eccada84163af01882d5064c0c2064452f13b84f67b6452b14b890a14a63ab019869e84c81498e9c05a82463a32d3840e83d639f8438b858e6cb422b68c522048bf1863c0aa2af9dfb11fa18e0c259532808a122e14e233c78e21644d91277e85027a6591313584d2771590b8e69912211995121dc4f61329e7921ac86a13d84ca7a8486b7ae84de805485321a885221d99098e6c83a21799218e5cb422e963932f886ea207638f275876e2238b961af87d58e2c73a2a480821b463872a28a9a357638323e890627f8e620a7637f277816a0a5637b73d9e820fe9fed8ddc39e0ea812a1185e370208a921ce86cd6ebc41a8ca5b8b6eb835a0d083726e25baf78d83660cd9bad78dde366e463737a583f27405f5b7d69f927b383b27fa5f5b7d683b60f69e697d6de8e0f09f5973edcfa7b39d320f79fe973ee37273e83da72963730fc83e67a3636f2f9889e321636b2088bf1728dca27b283c674b5ca30f383c272863677e39cda0fc9e658d2e3668d29cce0f29c998d2c3d68d2636774d9ed20f19f958d8e3620f383f279b636373883c272a635f0cd83427a0635b31385d57a1de868d69ee20fa9ec18d6c3da0f8a0557a1de867fe83f67f763572a8a16d898c946898635334f9d118d3c1c238f8f65588c946588634b0fe9e598d1c08a845634318c947d8cfdcb27bd83ee7a5633b2d6839d78dc34e78d5e53794a33a7f083b27a8633b0ef83ca79e5e537db9f4a0f89e518cde3368ce9ea613f9dc18cec4fa13d9e058cde01a77e850e7a663338cc9c920ec9ced8ccc3c60ee9e798cbdcc67d283de794632b2a8a1698c9e32621b88824fd6327469886a466632337d94b18c7c80225dc97627f631b0798e058c5cdce3748d1e6826313227a30f321881231e630b02488f58c1c09202688e98c0c9da54c565b18b8bbe82e56475968b722db9645596d7e62dd965960bd82e378982925fce6e3cb8e6a27b81761b6890e25f87fd8bfcc9a8beca9a33862f737c980d328c4b23298ca237262f312d962d8bbcce22a988e98bac99626685f58b8cdda60662db1df8049381c96a38162cb0e88b5a2d38c7d8a7cdf26056293021808e23a624317da24217a622b8298dd159bc08a59b61df0488185503c87a50361b72248be6320617f3638e71856caf6846cf4e3a353af18193ad714cdea37d94413abc6063ab56db8a4869d4d9c2421818d7e4d956d70f783fa77c56d34ef849a4f656cf2bd80ea5b2ce1e3de56c366c8dda66b56bf20488a5386d42637f943115ec57a386a2593a4c1ea3a456b726b8dcd4d9c49a18ca11a15e535f034875115ec21615e4edb07a935d386ce1a3b642ab4d982a915ec63215e4e932748e914b5c2164b5a1ed3b2dd020f19f61144ceca14456b35ac990637a98e95accdda37d98ed5a8d6a25ad96b27d483f273056b70ec83de0f69ccd5acc3c20f19cf55a8d6a27a09c8e0f39e4d5a8d6a272283e679656af0ec83e20f69f955a9c3c20f29fed5a8c3ba0ed9c995a7c3b20f79ce95a6c01687756970249487)) (q (ReplayFast.packedGroup 6 0x1fccdf69839d9635d898a24da2d227b8cfe37d895a27e87f2243498b37d8d2a26289ee22cc88e22c49ef993858627b928e63689c292995a527bc24289686325888e6a4b68e5a48095dd262cd7633f8df62568d2a20c89fa1fc88b2243e64a50148b326b8be68e48f26374866e31f8c822e58b251fcc9ee215928e4b6824289688b23998e6a24387f22625d9737da60e34a85a69949d9624da2d2995885693ca51d765e65233f895a89e8dca18b8662062a646161a656215817676682a68889d96225897e2609b825f466575fd857a6326653497857a4a3664f4f6863299162d31db888e8b464f3161895a93c92da6368176090a61603595dd93ce2de3d48f5a0638e5a896a4f1992d2ce632a25a39a8e5a48095d5991d3da46a941a50182422159621990c76e3c9568b07a968998fc0e2383561b5868fc535ccd7237263672a7a185025c0968d9663b3c08ea198dc0928454f9b3da8f99398ce6291566330f68c1d8fec33e8fe662f0b282c617a662b0308325989ca9e2a69531988ca322ea661f85387e5986cb6a8ff83d60fb9f4d985c20e82b8299984c0ae012660f08382164ef660b01682e1981d74a1a69785980d2da4a9869a4af46cb1ee86c997fd77605d924197eca2a01265f71af88f597cc3924cd65ef090a271049c1261e065eb24989b9967c6ba967a4c1978c9ae265a2861afa5e1979cb9e05a87e1978ca9a1f565df23986aa3388a8e1d365db063a5d71b5a255974d78e2f9976d887c1761daa21d973c41694665cb0eba211971c6260a565b72a786c516fc4f213385bd887c2a6887a5b5970cb621e065bf1d889b996ee05e1e79d2d96dc8421ff65b324a8dc5965dfca1029f7132fe59632f9821212c68e21265a711b81c1878c6da87860df83785ed87bc9969695b8308392d687b84d66e065af3c686a196acbfa205824a26e65a726d8295968c08a945659f3e586e5966e0461409ebd644d9127aaa00e1379e09965ccbe33099b9964ca2a28e8b1d963ca2e28f8b1d962c01605b6587048933702b817d467d336037919d899c09a899658302482f595fc7462ca657b024a35595dc12205f652707584b98a0c9da23da13a949a28195cc3160c680ca322656f823a00a0f69ef595acb7611b814673f481704f83a91b9c6e620565670af82c6113656318f970d957c62a218655b956863a18c987d956d8ee18f9839840c72e84065570938d8e17d65532d38ba5953c092081654b3258d99951ca222908ce1950c0ae03e421b156856a08684b994fc40a946653b2a9808e86162ab083a2a994dc4c678065333488dd194bc91626e652b27da0fe04a89ba36283a5935cc9a93565272a68a9e23d65234e686064f3651f4f6857a4e9651b04a816d945caaa0bd65131819839943d79a18e9725932e13a932546f51b95ed942ce6a3969201941c6ee20b546f51b9201940c9da26e64ff27c86de20564fb276a2ef8bb8fa593dc64a82e64f34a3920256964ef60d80da4994d1b3468a5228da2a193ac48e1a064e71938681938cb92296636f8db8c79937c64a1a062531d6a2521d564db02d8101935caaa33864d3209882e1b788ad933c9f6363a0de17d580347980da56c4cbf32e8cbe60064cb85988f5482c4ee48241bf08381e608981bd931c016006817d930c1fe080804992fcb762de98f592ede925209f5d75fdfb282383c27bd5d6776b9d660f09d7d92dc68e22e893d92cdc7e71983e271b45670b282c215964af24a88be12e856592adfe27fd88ca77b40f71d787522a4a18503cc0f200080f5923d05e418804988ccd2234584b5307c35a307618f0d0a18d3a4ccc63a4590b254a231480c9664804fa32a28fa1214c852642626301e80f95a9c9c2898452f13f852d520c3b25a95417253941518dc63652061ff259a1fd8d9caa6923635b2b1a35988bc07e845620f277a20d83ec95288b4f2727d8f250b7c2ae0b744a70b184a53cdc2ca83e48d307a895e27088d23cd818e86a62db20a88261bba2d935ccd1e3459a0a3f18dcd205c8b635c413726e813620562b780f9d121e7a0317a3c96e8c05e47188824e192a2b56e2e33678484c67744f6f6e29e8e3db9e460d59bc1728dca28d964a70358e0d928c2ce8d283f68d845df17789b9927cd3e79a649b9259f820f89f4d925c3b20f29fd58b5e376114627318ea27120dc8368b563ff73c9d1e0ef9cc97c5c6921a3a2d17a3db8a6fc9e8e0cc9f1551ec68a1a3947943ce49a37b8dfa296a49643c5b7725b89da23a514f25b88e943cca5a8ff918a45e89f622e80461a38d0a3a0893e12e896e25c802600d80fe01182064188ffe43c914e40d912e083888227081ea036a2626dd84ce38363ff296804600d893a088a49e45e85a24628a5a011a22612ea3fd927c04600d82221939189588d6220a7649b296a49a445a49e43e90ee4598eae414649f296804692684ba925915e1689166377916a193a3ff8ff8559926ca5a925a49a4575a6b09389b9699da5e69a84ea699649b) (ReplayFast.packedGroup 6 0x1d890023df91314aac1e6257820e77ea6a608c8e52396818e3d6a1ea4aa85f218b866a0a9a65a49152ab825a09a29388e635d9a6e4aa88464b45a6f3df885664b589318888b62318de22728dfa09389de0a5a37e3818166663989225b88ee4538cda1a287ba1f387ae20089ba69ba47e622a6a26505a6f9a9998a1d882ca98b866a644598b2bf8d0e35b867e3214803906880269b85026c7480320099899a9c5761629595624cde2272a5ea65298929a8c87a0368576383669f2aa8ced9a6c45a334844d9a5c3ee726669325b86461688d12518868235b88e231a8c721f7668f1d3a20e212668b46a887a4fa6687075a54d477d1de03695a99a0ca960bb65e3238a5e197dca9a33b598f521a5f685b52cb66388824b2609f827823599fc646168a62e9714803215884620092dd99ec8c222f84b599dce2a23b562f99a8dd7194a17e3458622192962e09389de375a0960a5667399b983237e982599bcdee378982199ad70237896fd999cdee3789431998d43e3789439997c8564af8f528b797854afc85606386d686f8dba4af665b05d90e2971977993ce4f255a665737897ad994e64e37e8dee510664f50c8de250d61a78698dfa37b88828b799c9869e64a66ea1a664f664b2728de23df9941664d99237e8dee66859936658de2664647f91f8dfa37b930591fd2f637892f967cd9f237ea47d67cd9e637b99f1990c76e94165eb4c08de24bf4dd71928622277816a37559c327289c267065cf035a5cd23bc96e23b65e387d87e5977cbbe26065db0388fc9973c57e08d4f5f0838f6638f8f5a3968f520638f5e08d64f305d88563d4818e083a4f225e8299971c9f21db888e8e48d96947895a2c28b963588aa61f564f3257820e3d98e3e3d68e5a3d4818e0358f5e9294d973658bda93c651f00d80421a3817e20861bf1b5818e05d82a60a8890686f64fb08382a593cc9f21db888e97a8cf18b9cb0e8b9631f022a5cd375cd8e09389f617da0de323892a37562e72c08a598afcbe646d62b340e8d76502625f1f987de1db88a9895c76e2096223093a5c53c5d65a8df4e4b3928f1587fc8822159859878c76e22387e1766c17246dc76e46d4d7722d89f21db888e8e48d75157c9f21575d971b088e9715c48e93759771db888a33d59576119905596c9de596584789297b1596c9b209687e551dcf0e3dd52bf215a255452c27e26e514789589062014f5f06f822d3c9c9de05a8ba21188aae1f949831db888a89f49775caa25a5c447ff39b818e3cb8f5225d87fd25fc9f28e48959243c56e3d8480338192a91dacdc63728bbe18b898a0a8897a26089fe3d788011d9cdf65e8458737d8dfe5e88dea37d85861da9306510820e24399a21d99976271886e25f476727c8df637a918a461824e277876e223a39234b994e21e87663968f5a8b799ca22d8d778e3a5bd34bc88e1dba39227c86de1de895a2e586ae82d495b2968762715490f215820e37d8dea243897a25f476b1618df6256865293da60e2ef8be6490977621581761da898a3d4829a25e89fd1dac17606386d60a9965a895458737a8df616189c61da9306510886e083897d1dac9c6256876a34b4cff348864e374476b2718242490886e27f8f5206386d68968cfe1da81768974d2f4a393da21b820e8af95a533fccfe083a60e5018d22193a2e533fc29e18b9716348a2e65dd458737a8df616197b133dc9de33d490f0838dea37d8176243829933dc6aa381826e1f6497f8af9609243ce6a39687674809609161cdf62568586348864e3748bbe2f9890e4af98ba6558176215898a1d9490f348864e3748be62ef8df6243977637d895a490817626287664f6820e1fcc29a895897a1b58f5287a47670908f260a645871fc8df616198ba613857a5f9458737d8d2a22c8586995985d161cdf634a88b2451a60e2568d7605d8766247893633d8d1633f8586611984225fa2b1161c17616193da62980da1b68f2a87f4cff225a5dd161c57a4e98d2a1618faa079a4f91d9cdf69838d2a22c914635d8176256876633f98464ef984203682420a6a61634b897d33fcd2a05d876637d895a33f93da16198a6036a1e11d9c9da1aa8e0622588e609b87da97887668884cff33f817634a88b237d895a15ea25a39b818e25f8f2e3d4a31e2ef8dd219a818a45285864e9514b76688965d25147451914922ce2d224d88b1452c95a4b398ca501887a090992a381985e18c858607992d522cc8b289e51472158d7799492711fccdf625687f2348864e3748bbe2f98d7624392be215995535dd77635d8f27083938935dcd764a398da8b7a5da3d44d77090924227ec17627bc29a262ce6e0638f2e3d4a31d243c64e3488dd22f98bde37289ae265883224392ce452914621ea2a251d9929243c8321938d223748bde37289ae26588562118ffa3ff92a651da2a11fccdf698387f24af98ba4fe984e8968e6a396920257247f337da60e1fc92724ef986e270890e8af9591243c85621e985e9909845)))) (q (q (q (ReplayFast.packedGroup 6 0x4839809234e24a39a8e5a3998ee664c97d216fc95e18e8d8209081ea23485be3d846c30638f521b0887a231a2de65f46c364a917264c424b8928e6a3968de204b89de22d8e3a3cf876e223a3928e38dd62f6890e366855e0928256096914e1f8868a1b08b9e8d58a5a0e9912a429887a728490f25b895e3358d0623b8d66079890d2f6c88e1db89de2e38bda1de87e246d86ee057817d3cfe24a39a8e5a3998ee6257820e378863a36082423cf80da231823608b920a5fd4f3f38e8e6a396895e0838de23cf97d146bc9562315173215a2dd455cde216197a9212c6aa1ae8e0625aa20e07981fe212935e08b48c721e81762314f5f04b858645c99023d798aa64189724f78dfa63e8b1638e98de455a2de21586b263351573d5a0c683e97c93d7c12e45c93de3d798fa37e99053d7c0da21e895e083812e161990264189ca3df88025038f56633a0c63d791566374f5f2778dd65f28f5e15d8ffb05c8ff91ace0c26e896361aca54145ccde204b973145bc88221e9941455d7ca83e9905454cc9a33b513322088566314f3f56d858a3cf510b246a0e5400d89e629a0fa5ef4ffb8e3876e223a39225b91b62f6a51e438971a2968cd65184e3b25b88962c586aa38187561d380ba8984dd7223876e22d89de09c825e09e88ee15787e22e3a549365c0da3ba4d77215887a6264d2f34b999e892940134bc176090a2720a6820e50f49e705d9771267cada29c46bf21586be8f24987363a269231c6da1ff46eb2e787e51afc85686f46272ef9d99080c24e189a37d04bcdd604b41c7999944104bc12e080938906fc1ea5a9412f18881c6080962e093858691f99f204b864634485a298b81be25c946235b8b122c186be46299ee5828762220858a17c823251a46bf98b81c6080962e0938dee45b95fa1d8858a17c8d2e51a41bf188864698ba47e257820e09389de27980da06f86be869898667246bf46280da21e85a2344895e08388b625b946235b8cda3358aea88d999227c876e26e961e1d886ea582882e162a4a605c86bd06fe47e27980da188864698b895e083824e2778dee06f999227c876e231a1a666e89873d681ea48448c745b85a2344864622d896e26e946235b8d92336961e57e810a1629c0a36e9c1904bc1c691f895e083820258b812e261989667b8576220899e08cc95e0838e0665d81e6664823205d8e52396818e3d688c60a64987257820e37b988615d8d0218f8d2e66e81ea08c92d639489863bd92be27aa5de6644d2f257820e3819976079999208c92be394412f071a47e080962e27997b2036895e0838dee6218576881812e50349e764f8dee653499f67281ea48548c725ea1e9071c20e080962e09389de16186225ea81c62318d121688f3a99f899e4b392da4a991ee21189c2162a63d267c99e16289e65d2499f58295b606f95d5231c1c616189de093820218897aa23188962c5947a25c899e1db8d2e58da23a00f9335267d2425dd820e9978856672a4f28b748c70718586277824e08097aa58b899e1db888e365a51e5d288c62798ffa971897e19f8b0a2e58c85279c20e50389c25e148c715b8576442a5c5071c586277824e08086225ea962e25b88c6279864634485a2518a62e1a08d6e99f810a3368afe31c974a35d92ce3ff91ee211876203881c617c4d7721e80da6ff9c0d231c24e2258e061ae8cf607f89ae77e88c5279c8b6277824e080962e26789f21db888e365a3928e389ba36490d9267c62227789e64c1989665399a215d899d279d74a5dd924206fc6da211895e08380da05d92be267a23e1ff8e3a06f499f257820e036940e05d86bf25ea615080cdd6378938e0808de237e962e08386be66f8e921ebc58a57f46bf0838202378962e09389de16186221af87ae15ba6a61918d1298b86823ce810a12390011ebc20e2728e9245591524b7940e64d8d2e660885692995e11afd9c63a4858a581420337586be37889ca37e962e09389de161943650f903e40ea2b218891ae21587ae09b820207f88c69a493ee4f0821620048c725b88962c586aa9a3480321581762558f7e1b68f521ff86d627947af25b862240e903e22d824e27782968df88ee453936a33687ba1f387ae1839b1e662a5bd1afcdd61af820e37889ca37e962e09389de1618622191a62e200826e231a47e67a917225b8d1251888e257f858a929883221ea20e1f69942267a59d231c64698b8de2272a69297a91825818d76162a4a6215999d200c6223788dfa09389de0a5a37e059998e5e98e06191a62e08388b62318de2042900244c896e34485a223b914e35b8cda1a287ba1f387ae2bf880296f513337889ca97a994a581887a929500315b858a47c960654b95ba971818a996860e0369b691afc95e0838de22728dfa58b858662481e61afa47e622857608c8e5a3d6a64a87a997621599951afc58658b820e62481fe09b81e6188895e37889ca09389de995896e4aa89ae9a982323968f5a87a88321f68cf61a288e21afa19e) (ReplayFast.packedGroup 6 0x8c895e070822e18b864e9158e6a0638e5a3d4a1ea272974a5c580da88196fd08bc23209586c234289de3728dd23618d8a2fa822e87aa2de272978620590d908bc2321b082563428dd22fa8dca1c5820e25789de3d68e5a08b823e2058dfa5d297865bf80da82781bd205ccda205423f3628d8637e90d908bcd0a3748bea37289b627d820e27797465e890d243380da08b81e699d978264296f5070c23209586c21c5820e257812e27781c218b864e19888b227f8f523d68f660638e5a38fa1aa5c7897608f80da08b81e60a5a37e050a5a658548b32729731070c23209586c21c58d0a27d812e2778dca37489b63618d8a2fa81c227289c2446911e6368e2a682881725b8fb91fac9723e847af2d88815091c246395476b348a2a1070e1ea083812e27790ba1da90b629681c22a28a92897827a05a84921a041c33d98e3e3d5a0c62778d6e358896e2a68aa6400a25e036814209e81c211986811dac56e503a4a65664717342a2d28af8be689e891a1a386ee3748d8605f866a00f8e4635b46c308c8256257820e1b0871639a818e3968f521eb876a1fa864e22c89ca87a95d2973a1fd22cd5d6973985d1fac972342895e3748dca3618d8a2fc8a1e2c18d6e357856e3d8a31a33b476b25c818e3d48d0a05d8856262876a27f8bbe3618d8a2728dd219a8d6e2c48b0643647af1c5818e3d486c225787ae1fa89fe27297751ebc18e3d4885623189fe27297491c5c6c208c8256342820e04b8716090a25a915829a18b81763748dca36287ad1fac88221e99211ebd70a2fc85a22b18ada1fa8d6d1c5d1321c598ca37e98c51b0c232095884a1b0885621e973d1b0c95e08c825621287ae0638f5239a8e5a27f89ca1b0896e24388b25dd48d3036920d22cc18e3d489fe2728d0a05d88c6262912a44b8bbe3918dd219aa26d1ebc232095884a342820e04b87ae090a25a915829a18b8176372973e5c2977642f90c236180da1688e465bba26e642896e5da484b34289723ce889638e8b1619f866a3578c863728a9a8ab47af35d97221c5c20e05d829a0a9897a18ba1ea3748f522efa5d5095c95e0838232161825609087ae1c5997683088b267081720a68e66063a0c63d489fe22099e666da0fa607471709585861c5884a24288564b2484b16182561c5818e3d48e6a3968e6683187ae257820e22588d227f88566669142212997a83e97f1234c95e27299c245d88491c5c20e1c547af095823216187ae22c88d1242c18e3d4a1ea27297a9234d79e1ffcdfa5ea47af08387160638f521eb992666689ca3df47af0638f522578856231a1ea27299451c5c2422798299095c12e161972d092e24e3744233092825608c943637e94411acc58a9294233257820e095824a3d782421c582321eb829a399818e8318f521ac888267b99be83ea6711ebc17205da0c26644233083997699c999205d88560a68232063858a3d4a1ea27296091c5c58609599f2257820e092812e27787fe03687168698f5a396822e1eb99ca07aa6711ebc20e37e99be642a6711c5c7fe036916e257820e25ba6721eb8e6a0638f223968f5208b8236881a1ea079856e272914e6258696344a1b21c547af99c87fe08399562728dfa1eb940d1ffd94e37e9941095c24a095938d157d3c23ab93a9095c95e095824a3d7855e22587fe25c8b163e4947a234818e3d486b2215890a1dba3928308bda58d9ba202b93361ab803a00f8a5a08888be341a1c9242cf9261899a23ab97f9234e25a5c647ff09285865eb455f257855e399818e8318f521ac887a653993683e97d51ace2de27f89ca672455f083974e5e29846036990a5c042570928f5e161825650f903e40e8e3a25b93ee51093aa255887a2728eae3df93c23d685a234494623c88d6e3358cda2ba8afe4d18a5a0378bda6839409095c24a3d785862578256083889638e997645f8d2e82a8849095c20e22d812e27785865eb86b21db888e8e4a38e2f687fe3998e6a3a98e5a2438d9a157825609688ee45387e232b868a2da8a5a43d918618189ca35f8db11ffc2428968ffa0a646b325786b20638f521ff89ca69b89fd1ffd94e23199a11acc20e090829a05d992e66897fa21e80da2728e0e16295d916fc63a090817621585bd189c5a21a045bf89ca3821ff424b4558de23d7863a360812e092a6661ac941a16f8f924efa60e8968d029918e762608fda2ef89e916fc9c218e8d8209093ea9a285be3df96225018f52242818e3bd89ea18982a11accde2092903240da6664558f5e18e812e38e896e4faa68a4e985be501876e223a3928e38bda2968cd634188ee5188d6612b96d219aa02516fc95609088c689c424b3d7824a8928e6a3968e663b9895e0838de218e8d8237b824299b920e03595f9092cf5e455824a23489722c586b28928e6a3968e663b9820e3788dd6215997e16f97f5375c18e3d48de28b7a65e65f48d33d79156092a24a0638f5239a8e5a3998ee6257820e378863a3608242234887a036a2de)) (q (ReplayFast.packedGroup 6 0x3dd8f7a1a88e1e03b57132af961d5c2cd5e3448d0612d57078548d615bbc3ae8ca56b72aa92dd59fcaaa563c3ae85a54c39518bb54eec0924a5c3ae8454fb31e49295235c2ee5218cee2f688d68c14c93232806e0748c921398fb149bc9728855103026a309201c6da213880543fc9a689a424b5ad82493d7c3ee70b4beb07a967d1e0cb561e049ef49b988627b8bea62249ef61c94c24ee89ee18b864a60fa4560638f52392810e61249ef62194c24ee820e2fa988a27b986a4ee958e5ee4beb378987127bc9da43f910227d8f5e620896e34291de27b8dca2fa89b638a9a0a54c8a9235749ef530985a05d93ba0838e82477987260f8bbe257a1fe09089ed563ce92162958d5aecaaa96085ea8ba8c9a8538bd95a9caaa96056630b282c2156563737b8dde57b562f36e9569003cac22cf800d587c30a8ed8af14b9d30237892e5582e0fe2d3813a0e955f7131a029578c03200f8185576c8be12e55d784c8151574c7068ea559b1e7a3a9558c3d679352af287a62132ed2ae32e9231549ca829824cbf32f99e66078cc666d45bb16e85265c15483833880a1e04cbb32e966151ec652242a33a371546b51a96ae5209f5151ade827b483be796546731793b1510c0d6254a0ae915543f3769795506cdf25e553ef34f93ed504c35e0d19e3d502df320cb9ec93e1cdde5e546c31b08f8696654071419e99500c4da35d53ff4ff84ce13e9e9d4ffdeaa138a00d4fbcd3682153eb075a09619184b94f9c9f61938d2224f89a637242ab1b6884e05d82a94f8cc5a4ec53df109a22d4f2c5a234485614f1cb7a2db96b94f0c0ce0c753b33918d8689a53ab2e58a594e1ca8a358529f11e8eba3a6a3e1477cd0a3744b6722e88be26889a62d9519f46791de03880d64a7519f46793e54deca921b4536b1e387021a7535f23298094b5ca7a01a92d60e152db2a281f9221cc0e1fd8885152c92215292d94b7c42685a52db1e68326032893d4b5ce8a232a5ad0e1c50e0e152d384382e5450c73a45052cf55892cb5568df6559522f06a87f648b52bf00a94654aad2ca4aa92be14184d278152cb4b292ce7b684e67a752cf135850a7a952cb7709dca1369dd14afd2aa77f84e278a52ab1438502137a021485d50a5438dda544521350a94263769421483dc52998520b4828dea37d9305482d2ee37692e946dc02a00680f946be34a8d883fe0f49c89461cc1290941f3232806e07c517f303a42545dd17601a80727865177772806e7b151731d2810945bcd5a1cf8b29455c02a0c7514729b82e1388c51e38842b70cb82e1003c30a00382b5450ca922c95133258a0a1392c9c621ba1e907cc1f239286a544bc53607d41ef07481ed44ad03289488ad43dc6e21d650bb010802605b50a700f802205b503b2a9a24540cc97222b501b0069019400d00237f8df657e501b04ca699400d5f637e96013fed52637895213eecdf26384fa395c831a2b499f53d9cf5e61e4f635c996f24d997953d7cdf637c98713d5cdfe5464f3f3cf95f657a8dee5814f3f3cf95f237995e53cfcdea37f95fd388e136073a3ee28582b903cca6a1c180f2388869d3c3cdf63768df26754ea7334845a8454e570afa5fa0bd4e3f37a8df660c4e3b6c48d366ce4e0f32684b1375c9de1db888e979497729a82b21a78f0e3a546a32a18e7e3c386a20b8495704c83a9240c976255471324089061c44db32d783a535dcd767a9a02213aa01935dcd767b684c68114d7713084d27af4d2f1938d2225ba2c533dcb4e2d185f51bbc81e20986ee05f4bdb33b914e3384b6b01f8b632a582f52c4c0aa0c2498b77184e67af497725d898a0f683de74d498b25d9cfe0fca37925dc3f60fe83e273d4957255897672383fe8de49770faa695255de9272a83e67b4490f322a289242cb5e0e748b322d88b1231e1ca93f88b322f8ced220c65234883aa2d78dc5212cd8e37146a307a86a11c5c01e00685ce10483a629084b9014c052298879e1c1869d1b5c5da2fe46c37829e121419dc50a8cb620e842572c48b06682422f08b810e08c8256215887a22082a1095c10e08b82564de42a34f8884a4ff425708c8d0a08f8f528b78176043812e27782561b082420a891ae0a98bbe3748dc6193866a19b866226989ae36286d64f9941a2128dfa50446d734289f6277896e2058fd235b86d62128e0633d86ba09b81fe59d82f69788222113802a0ea46d74fa93b23ab93951b0d3da4f289ca37e8f7e4f48e3a4f14257342862e3728dd23618bbe09582420a9829a24089fe27293890a9ce6e2628f2e23e8805095e2de407901a4f693ca2058fc637e93d108fc17606386d686f862e3748bbe451422f04385864e141c300c803e05f410f08c8256342820e25786c21db8716070a0c2260888a65d897205c8bea947810e372862e19382a639a818e3968f5208b88825c4a5ce557422f257a1ea8b789ca577a5ce61b410f27d89a6043817e00fa20e1ab9a09070c23209586c21c581c221e88825d141c3) (ReplayFast.packedGroup 6 0x342823e3d48e4a40747f325c875916fc20a3fc8e82588900508cd0d608c8ffe1fc8e82378900508cc7f216f812e41a8de208c47f30828ff208b904d18ec9d645345bf36389f61a488ba093a2a50a9c20e05d88560a987f1082c5be082905a16f820a40b820a16f917a45789ca430895e18e9106896818e3d489fe2158ff518ec20e16f820a457917a4308de24608cfe2ef863a3fd46eb083944116fd0ca16185934148df6418438b7e39f560f69e650aac96a8c0429b25985925fc4223277868a1a4816a1ba420b4058fea16f829a0828d0a43088560aa85a208842ab28e80360c78856617822343790728a390b1082cfea009803608280fe16f90c20a6885634285aa291804228e8a2a24882aa0888d6e2018b223138c5e31683aa061831e2349bee7139c0e0729b9e6ef9bd66db9bfe27883e20e248d303680d641e48074308856408802600d80fe28e8a2a2c8900a3178c5a037831e0728d19088c03601185a2088420b16f8d0a27d897292d820a0aac04600d8cfe088420b16f8d0a27d897292d8fea0aa90c20a68a462938a5628e8a2a2ef902a0828a462938a5628e8a2a415863b257885609089f90a6c5be3fa829a43042ab25c868a009868e2c5973e1d6429b4098d0a27d90520908176083829a39a8e5a0aa8bbe33f90fa4c2894297390850aad052409820e09081760a68e6e3cb8a462938a5628e8a2a0aa88064498f9254e42ab4099052083824243e930a18c89720aa912516fd0c23fa903e16f8de243b90263608fea4308a462938a5628e8a2a43c915a414824218e820e3aba5ee43e8e6639a8f923b98e5a449896223445bf45990c23fa903e40d85be271913e08cc23258345bf2578026011804200d85be923503f40f916a4628856272a1ea3d4818e41a82428aa502b43c9029262d4728cd84ce1388989588cde23ff505743c905546bc7fa92891ad585c932359540735d961650193fd585cd7613c93fd584c266865560f00980460108036923554b7a69fb60ec9f6554ed0f245655371a2869258454738cd9b8a13284de7af54672938a5628a8a4628e90f1515cb3629e8b82843a3a550fc1765de53037259cca0f29d1d2f4c62217a4bcf4829301284cbce2848bd14f8c58e886537724c892a0a0825e86653637488d3e752535b2e6a4e14d5e19a54d4a67299870601b53532aa91514d3cb624d2e516357532b73c9c960ec9cc9481c122962a1dd47fd1fe4ca80da55251ff03580de4dd51f7426979a50f9791463c4ae3838fa5426d09a378a435426d7ae37d97b1412cde243750476e6833e78f501321a9e0d3edc64e34885a25928dc93cac2121268fb5213c96271246db05d884e1b6820e3ca9131403e306521490f54e890d085c21660c4fd73438afe35b4d1b2789fce7c7832a7ac49e32789e8a0ce9e41278c32e0d49f111fec7fa3f5456312e856123ae10e0b748cf25ba1b91fed6321fe9625200c64e94c8bde1da47fb233962637e87fa20088ea411904a519947123acd0a27888e9200c7fa589880219391de37e8d0a278962a31788e9200c7fa5898e8237e89ca27888023468d623f48972403820e426934d403d01240394664d8480334289e218b91de58a8f3a2f991f64d4918e4d5934a20051f734289e23ce8be6317952e90e810a481818a47d9b726d9834a6d74d1b5898e8234691fe4d3e45658551ff5898d1a08389ca42696263a08dfa34289e23ce9455426c18e3d48e6a396895e54b920608d857e5978f7e47f4d1b3a08dfa34289e24d39362346934a0908f3a35b9352463896e21e96224d647fb34289e21fe88eb6168d6d1fed8624268a8e3538d0a278864e5988dca5948682265868a1fe827223a509b58998623538e8237e8d0a27d87fa33594564c2909a391530b00d8046088a4b5346ca8e3a08dfa34289e2404900e4d88e464ec93e23ce8c9a3468be654b960e4c2586334289e2618451333181ea83e8576144586338487f9617c64e15a568725b8d6d59ac96e33b564b34289720958d6d590d4126ed561327787d5583d61258589e25838eae5928846590560f583849a15ca011594cd0a477a2ce3725457594966a5a18eae51c49e327885a22788fd658c96123a096165838eae51550ff27da43a43fa571616c96e1fe584b01e82053f5cfd65895847257983f084a5cd60cc49a0908606847580b0c6a43a2b78dd15fec89289f534b4d282164c257f721ba2955fcc0d6090a615440cbba440a115172ca8a3138ba9171c5c61728e4d306ca6a1bf8c1a1a794762bb4baf2d08c562eb57d31bb81895f2c7ba84048232088bfd5efca92891561f2af834a02a961d5eec22601580ed333c08e333a2115e2c3ae85457730eba4655dac5aa12f49770d38abe1c1805e29d89760ac8b768ee4323022929501bc06e0c8574f0eba111388c1d2388574b0298abe0d3830d5d1c3ae88b573f02c80f95c8c3362af80aa8ef55271cc80fd332c7ca2df4afb2a087060d995263a18e8e84a8f4e3328a162be571f))) (q (q (ReplayFast.packedGroup 6 0x2a68a9e6b99af26b78d3a3688af9064c0126aa851e6bba3f667e835e01681ce6b480e60b3911e0b58e863b78a0206482b691741930b381ce0049aaa1479aee8fd99fa016835e6b4911e03982d62808e8684a8ab63b79aea16588be2309ae60649ade0c19af234e8dae40986166b2430722d891294e808e1ee8eaa89d41930049aaa1479aee8fd99fa01680e60d781ce6b4911e0b58e8a3878f1a6ba8706014902a68a9ae20649a4e0288305165c0126aa851e6bb8ada0739ad2159911e1fe892624b8912123a43a4f98bf5159cc562d08bf10adc51616582260ad451f1478bbe0049aaa15b89a624a891237185669078ad26b98d6e0d88d3e58145672ef89a624a8dc667e835e55a451f36e866e6b644bf1be87061c29ade1b29ae10c3c05a03983520b58e8a38780126aa8c1e0c09aee8ec9a4d0c0c0a206880e90aec08222da27687e86d26bc87862a78d3a6ba8c326548af1073c0e60049aaa0b0856e0b388ba22d88c224a891209c9a6201a81ce67e80b619e9ac20d482ba6b991463a2a1420c09af235a8d3a60188ca6b7827a0209a2a01283de044965605484561e1a3650c0c67a6b082ce41e9aea0f8827a41e82ff11587f90aedac222da38a55d9ade2329af209e907a11590d21fe41cf09c9a62039835e089932d039c4ea13d85ca6b4401315b82fe00480e613a84c60ae8fea6b485c26b240e7004832e22d81ce3a28e1e0c08a8629e8a8229b9ade6ba9af26b9878a8e29a2a67e8062029830e03a80e61be82260259a610c0c1ce00483021479aca22f851623084be1709ad216a8e862ad85666b083da184456719b80110c0c5fe68a81ce3a18ede39ea1360cb859609b9a62159822667e90ea69380aa0c045ff0048d8244485fe05089aa22d88c2263984a0a551131989ad1360c0120cb99fa029830e4449a6209c81420b39ad20fc866e285c44e54b4a0311787f9172c272698430f06b866e6b0430736082b709b9a61073c1ce2978a8222c9af1004c32e0bf856e22d892a24b856a6b685220ae80123a58e7e0ad8a8629e8a6e6b79aea6b9878a68aa3ae0eb83de6b08c6a27b886217287b66bb8c226b842b70048e9639f892a15b892e0bf856a0ae81cf0ad806a0189a6209b9a29004c92a15b892e0bf856a0ae9ada148832e22d80120738e7a0c1a1f20c39ae628082b601c805a6b7a38a67e43070cb88b600080a60ad914667e8a866b9a38a6b742bb131a67a6b240136b685220cb83066b685220cb8a164489aca0ae80120c0512324a856e24b82fe15aa67943ac07622e88c2048a611159c56e24a892e0b282c21599aca6aa851e43a511f0fd83c26ba5117244a52d444c33201684f6089a44a0ad51070cc90f9221c1a61e3888543ecac28f8a63a2f250ef0ed9d35439d0e643b9cc20f49cf543bc3fe0f59f51439dcfe7d783ce7fb50df986a3fe0ee9f81435e61a7f550d343483de0fb83ba79b50d34349caa0ec9ce1434c3be0f89c89432c3de0fb9aa1430e1665a9953142cc4fa57d507b2a688b141cca1e2888bed415c8b6940494b00d804205f46c3252a0e914bc6c2415852e77284fa78a4d7741c93fe35d50735009405416d80e8a79811415c6c214b84ea13c9dd1414ca8a8e54f330b78a5681945df17885dd221d02a1c0a12e3cc8885413dd3a7b583fa822504b4ca904a79f83ba795504b0f783c67d3503f40fa00230ba00540fcc0a3059ffd24ec93a01186921a3804200d903e4398be605f882d40fd04a432493b51990d1185c59a18585165da41930488812064454b24e854903cc05e03c46a301a86a1406c1224064ccb01c8cc9324c1324cd4a7f29f8c9140dc9c65fd502f348947940aca764da5027138a4013fac8c23fa4f2f0108f2d1a9ca861a945d30ef85d1283c41a28345cb2d085c901bca7e01b4eff1a48efd408c07e945413f04fa5c10a8c13e0a848172758815407df1601150178418a3283d500b15d9b81401cb5a96a4fff8ae8cfd3fdc2529334feb24ba4ad3cbc03e8524eff94780451a9c0721a94e6f2258ef1240c90239b4ee777683c671b4e6f11887f9360c22603b4d1b27789da8614ccb2a196da0b74a5729ea091174c11e90f41df17481de8484a4f7ad8d327af4a4799c967128ad7a25bd97824e08eda27b49ff2759d9527ed5e658d95f1278deba0fb9c9525ac96a278a0b20db836a6f049e325a9bb27c283727c8496b25a89e20cf834270449e325a9be20d39fd125ac33a0d283466fc49671499e99250cb4e19748d376f9c6677383ee1fe48738c991a250788724fc480771d9c821339c7116fca7a8e9457b29d8cca1a9451b55e9582378958508fc51a4e442333c08efd082c57a543404708f8232161820a188823229380464598dda45a864a194a2f1164dc7a71b83da719420b08c820a4458df6447423f16482334328232435820a43085be20188d2447904e378823d234ce822918a3a2ff48072918a4e28e8a2a4368de2201904e2619069201c23e26190e508fc8564449122) (ReplayFast.packedGroup 6 0x38c8155014c01269d802267e80f66b09ae60dc814268a81ae05383ae1109aea2988c320739ade1c180521e78f1a3e38f7a6548af5073c01269d89a222d88c2263a266857809a1f882062259a62469925607a9231053dae6050801269d99fa24989128449ade1d68706073907a95e9af20539a61073dade68a80f66b089a22639aea1f983ee5a4414f67e801269da1126b7870603d9ac20dc88b623295a9050c01269d82ea00840f367e80220049a760539a6208981426b980f268a808a10f848a07394864e584fe6bc40f30509ae667e801269d80220539a62089891203d9ac222d892606b80f2899a15e844875e11088966ba8c3246940f303d9ac267e81ae0509ae60049a760539a6208989120da89266b7875a03c87061e793966ba84fe41e9af1050d9fa0049a760539a6208980f66b0836a0509a2a008801269d89a2263a15285384426b787e66ba879e4cc414f22d88c295341430049a762a58022022843e85b402326a89a622f88c200885f617e864612d402322f88c212e9aca6b4814e22f88c212e9aca0509a2a00899fa0049a7602280f66b08b626b983720c1448b22d8926244875a1d787ba89940236b4801269d966e0539aea6b4801269d88b640880228539af26989ade36b935d0c3c07e3a9414305080f60049a760c380929a6a6350c3c14226a898e0a543076b980d20049a7624989128539ade1d6870655b42bb004a14e69d40f70049a760ae842626a89a622f88c203d830612e84b614d85f50c1c01269d82ba1099ad26b2814e26989aa17e80f610b9aea10a9a2a268898e8539ade1f9879e5f085ae165414f0049a7613584da69896a66bc40f70049a760ae842e6ba84266b49ace0c19af213c8dae560801269d83066b3814e67e82be24a89120d183766aa9ae62b48a9603da4310c1c01269d82ba10a84260b9c9aa26396a60a542bb0049a762ee9af20ae801298d9a750aec01269d89aa26382ba6b98a9691992de0a542bb698801269da1126b788ca24989120538aea1d699fa22d919d053c01269da22e0049a7600889aa263842a1098295018c7321f8402301f88b62308205004c8b62308022004984a69840130049ace19f80220539a4e0b99af201a82ba6b980620b39ac20c3835a01d830639ea13611599fe6aa44572af8b11053c2e66bc806a0ae9ae600880620b3814e6b0835a0c18e8e3d3830e01d90ea70e82c21be9aaa31084750c3d07a11542e701883ae01a82ba6b98a6e14382e639ea1360c39ade1229aaa0ae9ae62af83361478b1269345971999ad9147c022020a541122c02202099fd11dca6e0cd8abe2bd430f01883ae01a82ba6b98a6e14382e63a28f1a0c380210aec02201883ae0049ace22da38a6b780722a182ba69881126bc850e0b98e8a3c6830f01b86fa04242bb06480210add46291740f731a8c5e2d94023008814e6b0402367e805a01883ae0d5830639f8eb60ad9ae206e80226bb8c2a11f402367e82b66b881ba01683560c18e7e3ad80620eb80226b98c46122402367e82b66b881ba01683560c18e8a38788b62b180f60ae82c20089aaa02980ea1be87024de9add03dd9fa0ad9ae201683560c18e8a3c6846601882ce22d89262449aea115902a6b78a9202386d205a80f50add9fa01683560c18e7e3ad82b669381a211d42b767e84660ad830e6b9851e31686fa20488a9147d9fa11982b60c39ae61be805a0d5830639ea1366bba3fa6aa8ad212f851e3049ae90add9fa01683560c18e8a387846601882ce0c09a4e0ad9a2a11581ae03a80a66aaa39a6bb8c2614742b767e835601683063a28e1e0c09a4e16582b6147c51e67e42b730096be0ad459701883ae165430f01882ce073830e11545971e187ba3329add147c05a0d5830639f8eb601883ae11e447701883ae11d44bf2a28c662c8430f22d86fa1c19ade1eda5b50c1c0620eb80126b3a0922a08a6e6bc81126b942d72b182b9073c8b612f419322d88c26124063018814f004867e6b3411322f88b62a38d5233a40636b087fa0f79a2a09e9ad20f687f9004c0126aa81ce6b481926b083da0d481120188e7e3ad814e11d42bb22f88ba2a290a1053dac2053849e69342b73099aed053c19a06881aa68a99fa6b880e701d80b66ac40630649ac20d481ce6b483da03982d60b6806229e9ae9044c1926b081ce6b483da0b3811211487f9044c112018c8b601c80626b7878a68a41130049aaa0ad99fa02d81926b0835203981ce6b483da6b98a6e0b68e8e3d38e163a2a1420b088ba22d88c20c180820ae87328d9878a0129ae21e19a2a04481b605343070ad99fa0649ac20739ad20f69ae60b39ade0c1844e1fe43070049aaa02d807609b9a620c186fa03f43070649ac20d480e60739ad20f68a6e0b68e8a3c680126aa82c222f88ba98c806e6bb9af22b6a2990addae60649ac20d481ce6b483da0b388b654b830e11387061e29add064c1ce6b480e60049aaa0b088be22e851e6bb8ada8fd99fa0648b422968a8a)) (ReplayFast.packedGroup 3 0x50c56e34f8e39044c4121fe40f70c7802a2fe40f33c08bc5008c9a696c40130049a760088b6a0049a76008807e03d9ac226888be22d88c22639ae60ae9ade0509a2a4089af203c81926988cd22329aea1f9879e56f97da0d084e66aa9aca14e84b503cc0f20049a7600890226bc9ae66b38d3a03d9ac20db891224a8d6a0509a2a0ae9ade268898e2a89aea1f9879e57140f30049a76008805301f82f5008c01269d802203c9ace67e80f66b080522a581122d89af20baa152853a5820139a2a0eb84426b79a6206b9aea1e782f2053cf1e))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,5378642594998538279),(4,55399466),(8,66968787),(17,105667),(20,59853449),(24,2180686195074455115913),(27,22280832846357),(37,32935873173),(49,4439367835568381575),(57,16039733435017),(60,14328713155761254),(61,16454873863847),(66,102537),(67,14100519989777),(68,25412061740),(73,1182753896725525078054541),(75,27563704863),(77,2310156276534588028047),(78,4511425704497862283),(79,27702433451),(80,16798746210873),(83,11440149518883332),(98,105615),(99,211743),(111,4088064381053465),(112,83599),(113,17486991901208),(114,14315832778760),(118,25166254494271),(119,32932980379),(120,12252775786643),(123,9714466960714244),(124,1080938646923865238034),(125,25012299410),(126,16524545476653),(128,27563743892),(130,4371190096096821),(133,591423189631719102507551),(134,4440069733091471014),(136,32400311981),(138,9855477985060881),(139,14183752285713),(140,188223),(142,31854777994),(143,6407892711269912),(145,4367239045208172204),(146,17555464748174),(149,4602520039787431074),(166,2181820919266419214),(167,19662099985430),(168,53303467),(169,3876957330354705),(170,32805065412),(172,39487557129),(173,17143960023207),(181,16455825729186),(182,10280715588489253),(183,20075359784997),(184,10280715587439108),(185,16864641108620),(187,30646815381),(189,59853444),(190,30646815371),(191,8315629300946988),(192,4758337853920645636),(194,20217226874374),(195,6626779440945289),(196,20217230544390),(197,47795846),(198,60386471),(199,60378758),(200,43325997),(201,30917873286),(223,156453),(224,43851402),(225,10281891470002709),(226,1921854294739407362602),(227,20492646372874),(230,25009673866),(231,31455795371),(232,31452124810),(233,16105367230090),(234,31455794826),(257,32932193941),(268,16524543877803),(269,31858448013),(274,17075376607974),(277,20217629527567),(285,12674084645129765),(295,61165199),(296,23130361477),(297,25010984589),(299,25012299413),(300,32529542323),(301,32528492178),(302,32529540754),(303,16317849117384),(324,4403895599917593),(326,66611240),(330,10911423485731878),(331,8597930790430773),(335,20149851936808),(336,31858448555),(338,8107689538571927),(340,17074301002407),(341,17487022118121),(342,13081444705446),(343,4582069452575358488),(344,2273315703342833151122),(345,16455824940209),(350,1145719587595170646532),(353,31769119),(356,1737170257492674095116),(365,16868545252537),(366,6556808622396967),(367,10281332988987913),(369,2189945772035003479693),(372,20493046666767),(373,17074704732902),(375,4006951489216804523),(378,13081982624938),(379,7826077119501962),(393,17136700452528),(397,25012272703),(398,17139791923348),(404,66942647),(407,16868142848172),(412,33350322837),(423,11406618723912196),(424,7082196636039131669),(425,22276404709925),(428,896327230635194461201),(429,17141943347913),(430,55939717),(431,3418735867608593),(432,11970670339856969),(433,15696548434117),(435,15695473642116),(436,15696547383940),(437,16449637537418),(438,2784589441151505),(441,8670639898832007),(442,785105595571998831121),(443,16383207117962),(445,15833181032070),(452,11547631627283976),(453,13012050987653),(454,16317984118956),(457,2273154701721233337481),(461,31590016667),(469,15970888681608),(472,8847113526539938),(473,32244031585),(474,8987851014893218),(478,16592989691590),(480,16451657373322),(486,52260007),(490,20287290888208),(491,53310635),(498,187205),(503,16245767637132),(506,17143019446473),(508,8776878598490248),(510,88108),(511,33317511777),(512,8988606929137314),(513,2253823699325828737036),(517,33480354509),(519,16383207118022),(520,2347050187581398027406),(521,16383207117966),(522,16383207115918),(523,16383071587470),(525,1921998826287383482940),(526,7184288587730960),(527,16520376848465),(530,34290130107),(531,9856644067895313),(532,8458432946422353),(534,62935056),(536,32274487468),(538,4257884226808998421),(540,32265773592),(541,3212766661833941013),(543,12674429190720552),(544,17555458446986),(545,2003438906652758532),(556,64342227),(561,4440177901580423830),(563,2356454126572395917474),(564,2179892397837290326036),(565,8636831934535845),(569,32805067465),(570,25091881586725),(571,17143954774676),(572,16796599290004),(573,16797136160916),(576,16243075664012),(578,33737496747),(579,2272956331818542517910),(590,195),(592,16868134967467),(594,99983),(595,55636569),(597,31455794831),(598,566865534806481813436712090),(601,1700312792289846775332),(602,8175442374234153),(605,3842321375579657),(607,298910405483810527054027113626),(608,31998188233),(609,34290916539),(610,8597655107217461),(615,17487022085799),(632,2180036229888750148132),(633,8739896604500495),(634,13449173917031486),(635,32260022326),(638,34154266664),(639,14872049166469),(641,4186954117812391044),(642,32528492167),(643,32274470565),(644,25168269336142),(645,3392911073629722664),(646,7011619336587609122),(650,32267922544),(657,34156437556),(659,4403688677065388068),(661,10281332988987908),(665,11407790846519817),(668,17487022116011),(671,8536936703509),(690,8213862748890262),(714,33349030600),(715,31858448015),(728,61164164),(730,61164169),(747,8425382100427436),(748,12806297311397),(750,64313509),(755,34156379152),(756,25550480554),(758,8636831934548116),(762,813190148403008123929),(765,34154340046),(766,32126883466),(774,1108807944036473145860),(802,8142874722520726),(803,32123213453),(804,44899977),(807,41280851924197894279029089185571615894),(808,17549016788147),(810,1182864974000693092902050),(814,33341630992),(815,17074698119792),(818,2678969353654309),(819,2309849960702234670221),(820,62212740),(825,65137364),(828,16383207119558),(829,8354870812833434),(830,17479206497888),(831,66968759),(838,30659676804),(841,33733826186),(843,8989154671685282),(856,33484296376),(860,4602484304986602658),(861,8597930794108981),(869,2584132010046342310929),(876,17273598334602),(879,1034856863838970322959),(881,34291182830),(882,34291182782),(883,34291178686),(884,34290130110),(885,32400841389),(897,28642218644),(898,28641167508),(899,32932195507),(900,17144231340728),(901,208749),(902,32244822552),(903,207625),(904,3588920376148969138697),(905,153357),(906,603204246493442935081223322),(907,25012295335),(909,199439),(911,34123072052),(913,4602449191089046690),(914,24202295128593),(915,4511953607518925965),(917,11358345694340),(918,215833),(919,17487425036006),(920,24266312269337),(923,8777501773238960),(924,34291182779),(925,221983),(927,201509),(928,66974395),(932,4403895196725782),(934,203559),(939,8597867883039),(944,20904826656808),(945,32677140652),(946,2253679302109797833253),(947,211767),(949,215863),(950,8601357543961),(951,204601),(952,5642736568819566632),(953,1626381143147302636052),(954,5047132006406958088),(955,201533),(956,8777501774025392),(957,211839),(958,30783661714),(959,106691),(960,208751),(961,62215821),(963,34154281593),(964,5858627669931890732),(965,8317625661741716),(966,207685),(967,208709),(968,215881),(969,8071335862427821),(970,5588619562386745881),(971,14112764532358),(972,1381111266239533025348100),(973,16861685962389),(974,17144230548152),(975,34156437544),(976,7083676930625537058),(977,199535),(978,32936921749),(979,208745),(981,16509349184030),(983,2180107296821870860808),(984,12798088211999),(985,16517133811766),(986,201581),(987,8174891275718697),(991,24202299085329),(993,33350240),(996,33483494071),(997,6838365632402564),(998,188269),(999,8706511870202564),(1000,1996037799320428285993),(1001,32805857940),(1002,1749476389053805076),(1003,151333),(1004,3681979746311479309),(1005,8989153061072546),(1006,8457047932977210),(1007,4439367835568378503),(1008,4439367835577029255),(1009,4602202831495201954),(1010,1750639122602799624),(1011,8777708611137713),(1012,17556950855864),(1013,17143556845752),(1021,4601426638418310795),(1022,17488064594462),(1023,8987710757367458),(1024,33348960808),(1025,4512023977606608043),(1026,558052020760602333688857),(1027,8635318493599909),(1028,2180036724131590336565),(1029,23130361487),(1030,12942929370763),(1031,34288804035),(1032,64309897),(1034,11407237869474308),(1035,34273581227),(1036,17143418954444),(1037,3418182885061137),(1038,16863704746637),(1039,8390129538359856),(1041,1736990112672209195556),(1042,3320853479591800877),(1043,2199420568770440624173),(1044,16524814701260),(1045,17209721459866),(1046,33348960308),(1052,34154340069),(1054,64346835),(1062,66711649),(1063,43850377),(1065,27425588877),(1068,4403828994703911461),(1070,27431622797),(1072,3970782161138698901),(1074,8318033647131149),(1076,8315216172442157),(1077,2180036654174075641901),(1078,16661580728444),(1079,2180036654174075642413),(1081,4258024827672092717),(1082,14521590422153),(1083,2180107440857894114828),(1084,8530729332982897),(1085,8178677567555720),(1086,2021525393107865103),(1087,17556943498407),(1088,29583825061),(1089,1035021001271092190729),(1090,33481133752),(1093,17209454072986),(1098,4494045449186019464),(1099,13150433142418),(1100,9856648229432337),(1104,17073763355273),(1106,8811376984798349),(1108,32943220915),(1109,60378763),(1115,16524004139705),(1116,61190793),(1117,6909078241572869),(1119,6561154026619312172),(1121,6561154026617987628),(1123,14872044203187),(1127,28506630153),(1131,8316454204688524),(1133,71305),(1143,34290916542),(1149,130296),(1150,31452124813),(1151,52437513),(1152,9859944751049745),(1153,14183637786253),(1154,66646544),(1155,34156364312),(1156,34156363800),(1157,34156363806),(1163,14171131634191),(1179,8776878597959816),(1189,43321389),(1190,32140284616),(1191,2021521471534288399),(1194,8597929985124405),(1195,32274501292),(1199,52500105),(1202,61992),(1203,127016),(1204,12849174750972420),(1205,2111524679241976341),(1206,16524545479213),(1209,17488065916944),(1216,2180036442655526246924),(1218,16934844335798),(1229,37557385),(1234,8777844836616836),(1235,17144223976068),(1236,32939009701),(1237,2217886914535896995994),(1238,4367980190405057186),(1240,4403688673844193292),(1241,4406369501080095),(1245,33214027453),(1249,17143961078456),(1258,2236405857767107429538),(1259,3357090276619872792),(1260,4602449121966916770),(1262,43330093),(1264,60395175),(1265,4330926565714339917),(1266,17136699139222),(1271,25413634697),(1272,2183829940423897622),(1273,17552509595286),(1274,32530851477),(1275,8600954972960825),(1282,1921853942472090087977),(1283,1750638641696484369),(1284,3392558803611570697),(1285,33341616724),(1286,31777376),(1295,8951003642339855),(1301,1145719658164695091721),(1302,12944408669872),(1303,2217922836815307953806),(1304,33484288183),(1306,4258024827678390317),(1307,586691203354214036417553),(1309,185157),(1312,1130697148568806995342474),(1313,32928516740),(1328,8742592419305644),(1353,14388847512708),(1356,16797136956100),(1357,31730014915),(1362,1700313221869791634477),(1368,1626381703966952278029),(1379,59853357),(1382,1967092831809968650),(1396,970258182476773200905),(1397,11440149518095364),(1398,28368791186),(1400,54085263),(1410,2310120247737564354731),(1412,8811376984816277),(1413,17143957401784),(1414,2356363878522562372770),(1415,2165675699793579535),(1419,34120433192),(1422,156459),(1423,31452124805),(1424,1736990112672211292710),(1425,14041888381492),(1426,4602520035490623650),(1427,3429363253232350346),(1428,4602448570858699938),(1430,31729223835),(1432,25549696675),(1433,8951423499806783),(1434,17144096606425),(1435,62212749),(1437,4439755275993715350),(1438,8495820101751472),(1439,64309805),(1440,8317624584854180),(1441,17144228195000),(1442,2093088959878151705),(1443,55650955),(1445,32928516757),(1446,55650951),(1447,4401504215877573157),(1448,6626779440683053),(1449,64309909),(1451,8316453904472613),(1452,34140123706),(1453,32932979365),(1454,8633253144384677),(1456,17483233017940),(1458,185097),(1459,271296174662301883736263684),(1460,6556816810206744),(1461,4257600674257446925),(1463,4602343361617167522),(1466,1145719587597311039528),(1467,62212653),(1473,17143947155621),(1474,8777707397670546),(1476,2165675699789123078),(1479,1705439627506012945386500),(1480,2021313873752902159),(1487,39654020),(1489,43323949),(1490,20217633197577),(1491,51726893),(1500,31316056621),(1506,61164077),(1518,4758338403678032390),(1519,16039071025805),(1522,16039741299332),(1524,16383205777034),(1534,16593392080073),(1536,8458008239550985),(1538,34275421351),(1547,17488064594484),(1551,9857678891561489),(1553,9858297366852113),(1604,3393193098364350517),(1660,17488096063585),(1661,8178122433302569),(1663,43848324),(1666,8989294401258658),(1668,33736451730),(1669,8777913827689634),(1670,4023836817830732329),(1680,8318861532272685),(1682,60378757),(1689,4023838196001434132),(1690,8811378329097403),(1692,7858783025449001),(1703,4330711334426779663),(1707,31320526470),(1711,8178122433841193),(1717,7859057904404525),(1725,4259256831234300429),(1728,8949629135909912),(1730,8318861535430701),(1748,181017),(1757,33476151444),(1767,14311925762056),(1771,62215845),(1806,26881102468),(1809,15695473642133),(1813,8988601558593709),(1832,3753621256284446765),(1854,4185967232828887085),(1881,2180108500249846241806),(1887,2254760801407108962349),(1933,31326309001),(1937,66942642),(1940,4257672983957496877),(1953,4258096021861596205),(1955,33484286660),(2006,4185967233640484909),(2084,10280714513697284),(2085,32528492181),(2086,32931145362),(2089,8989020060222626),(2090,147225),(2093,8495681052187332),(2094,34288008379),(2095,16383207117454),(2096,27836912270),(2097,213845),(2098,13353362459780),(2099,8425243860378778),(2100,14041895736457),(2101,16524812852395),(2102,4439755275991616150),(2103,4511425704489997978),(2104,17074673212009),(2107,16868545252552),(2108,16861283309733),(2110,23381421615641),(2111,27295045803),(2113,60378767),(2114,203557),(2116,51730597),(2117,45173380),(2118,185125),(2121,199467),(2123,203589),(2125,199463),(2126,32805065364),(2127,62759567),(2129,17074705257188),(2131,101029),(2132,61167781),(2133,15212555105970),(2134,20493313791498),(2136,16731107346604),(2137,27432946341),(2138,59857061),(2139,30646815364),(2140,16524813650120),(2141,17205419931314),(2142,34291154103),(2143,66972859),(2144,16593392079502),(2146,34291184318),(2147,2021310365301481487),(2148,20287290890280),(2150,8354875116201114),(2151,17143962128088),(2152,33484271767),(2154,19662099985433),(2155,16524007542949),(2157,8988607469425328),(2159,14536653850295825),(2160,5916926727877330952),(2161,2143214869714853450252),(2162,8670227180917398),(2163,17075643205832),(2164,37032582),(2165,8777846453809353),(2166,1034820835041950834692),(2168,8495681052187276),(2169,32529540747),(2170,24202299088921),(2171,33738008716),(2173,16868546303148),(2176,7754883076790411),(2178,14321487286926),(2180,2309849960703174187652),(2182,2092913038017704470),(2183,1425851497592925201),(2184,15143429023884),(2185,34290105531),(2186,4602061611485199522),(2187,45173385),(2188,34290362002),(2192,3429363253768696981),(2193,15695473642125),(2194,19670831480345),(2197,16383207119502),(2198,38401764895),(2199,4331774299940685964),(2201,28507736741),(2202,34291184366),(2208,4403866597176980628),(2209,33753787108),(2212,15147331820165),(2213,1750639122602799633),(2221,2180253250130732677176),(2224,30646815373),(2226,8493750992066186),(2229,4259644135578884772),(2230,2198916836179791387780),(2232,17471556075572),(2233,4367979984651125922),(2235,8742383976032916),(2237,16509483401268),(2238,33350345965),(2239,33350343347),(2241,15147331832453),(2243,8495682662785167),(2244,2227092236094366900367),(2245,8988400770710690),(2247,27425327757),(2248,16265799710),(2250,62216357),(2251,1644936749329871821354),(2252,3212766672973224491),(2254,32126884011),(2255,2254760378779105778212),(2256,8471211572),(2257,45173389),(2259,12425587352410120),(2260,3393190481241602060),(2261,31854774916),(2262,33348770537),(2263,3392910653373043239),(2266,2217922979065431166094),(2267,4602167302579916976),(2268,2253679091003568709677),(2269,4259644135578883748),(2271,14112771093652),(2273,17144229513944),(2276,16592452820682),(2279,5282166917628467244),(2280,31856088719),(2281,10280714513697289),(2284,62738063),(2288,66605072),(2289,29941047823),(2291,32126883471),(2292,32139230891),(2293,16509752636016),(2294,20218434833926),(2295,34140093992),(2296,20218434833935),(2297,6489131755068493864),(2298,6489096157701104168),(2299,10351222039006729),(2300,62738054),(2301,62738057),(2302,20218437193225),(2305,17488065916968),(2306,34156378152),(2307,17059508699176),(2308,61165190),(2309,47795849),(2311,60378761),(2312,4023837646518253609),(2313,6561189349643294764),(2314,34154281584),(2315,47795855),(2318,62745767),(2320,32125832838),(2321,31317905061),(2323,30646815369),(2324,31317904009),(2325,19662107328025),(2326,7859057902819373),(2327,61172903),(2328,31322895015),(2329,31317904013),(2330,25009673869),(2331,27425577607),(2332,32123213450),(2333,31049471626),(2334,4259256815799261733),(2336,17488096063600),(2337,14169105244687),(2338,32123213455),(2340,8988952148429004),(2341,4257884074858010149),(2342,4257884090161715749),(2343,4185333083704415268),(2345,896327230841352891409),(2346,2254040225876890908720),(2348,2179892115261703333900),(2350,2180108711771348426797),(2351,8457045773939757),(2352,7507624615810182),(2353,73349),(2354,8600133716494996),(2356,8460632373433486),(2357,33350313637),(2358,26887393924),(2359,17548748615856),(2361,17548747828912),(2362,16586944639149),(2363,3609436509848482313),(2365,66968763),(2366,19662099984910),(2369,16383071558791),(2370,10106235355671569),(2371,17479736786463),(2372,3357090281319328821),(2373,64309892),(2374,14041903602308),(2376,12798625085976),(2377,32529540757),(2378,2355930438593145549965),(2380,34288008375),(2381,2179927578348851841556),(2383,14042574690948),(2384,37556868),(2385,65137387),(2388,16524543891627),(2389,17549017314986),(2390,8949636786060831),(2391,32274487485),(2392,12524015615519),(2393,12942929381004),(2394,4257600133638937105),(2395,2254760801819425822765),(2396,15284770008231),(2397,37558918),(2398,31854774933),(2399,17074703671945),(2400,59853461),(2401,37558921),(2403,33349030563),(2404,33349030595),(2405,1737314688848327893034),(2408,64309901),(2414,1921998830070982023740),(2418,2309849960703166056493),(2420,17555574014030),(2422,1750639125022396953),(2428,12873806716553),(2429,32946903764),(2431,27681373711),(2432,7473132532173328),(2433,14595405158981),(2435,24460148247),(2439,8318657665518220),(2441,16317309628629),(2442,30917873295),(2443,25550747299),(2445,45173397),(2446,188199),(2448,16383072345223),(2451,17486988755480),(2452,34154267160),(2458,66634292),(2460,34154267188),(2462,55405747),(2464,31317904021),(2465,28501166741),(2470,6626779844909188),(2471,32946890917)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28770,get4 s28770 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28770 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x54ec0d654e56ab5d697421a6977d56acbe656a49572d78955489d22603891cd54ec0da56b47371cd89b954bcd0a40c952d451d4e61a694fd2dbcb6e674953a6574e27389a1592dbd6ae5b18b6e5aa4f7b289a161366cb5e3664eab4518eaa0ec8f791dcc7720e856db7449eaa0f19f715b3dd125afdeaa0fea03d5abcb722de99594fec8de86650270f790254fdd3fa50c8b7a4fd53fb2dc8b764fe56931319ced59cded674e83c67e6565f1879459595dbe67f987027f8563b05da5d158ddbe60659d852f1cb3e0298ac20c2a63a2f156332329fe158ac0da0379345085c6320854e232b08bc9264c9a22644a034cba2d9221c05e22145cb34485c924bc4ca388454b24b8549250c79e280441f1078941589c42e8ca502b01790293cbc02a3cb562302397c9520cbde2f58be60118a592fac06a5c7421735f8215254c9522fa49932649481388c34638848d72aa88d5530ca6e5c8548f2a694c1307c7f643e4253094877625649e7279948d1a4c68e1a4947923bc8ee30753c74f187f93f0cfc203e560f217a5d9581e19a2ea55f73198c7224055eb3438d064d653c381b9eca0cd9f31322c93e32293c1576cd6683b8d6d0bec2fa0e8418702b818556fc41e15055ab30a8dc5114c45251084594cac4524ca42ff2e282fd306caba30645fb1a485f9243d67624355878dd844155dda0a89a556f8039f1a149a02d55adf3630b9f39558c32a7b2553b2dd87f954ccb9a2c38c854f1d3c62dd99b954be386924422b1628229521e4d22294d7326b89b217c475f1d78d714eacb8e4ea547b20b804551cd47251e9ece0ff9ca551ec3f60fe9d3151cdd467ba83f281f546b04f85dd430e306430a5169324a175a88a15519c07e33454430228b61505c37217454070cd9f19500c3d6705530377a9fda1399fb52c4cb127e093020f19eb94d7d35e50083da0f79d3d500e3727fd535f7b69e960f99cb14ccddbe1429e950e2c38a4d783c24cc535f4d79ec942cd4024ff83e242c540313184ce8cf53ff7249e7a0fb9ea145ee3328cb515f45791794fcc0a62af96cd4e5c3c20f68502776537b6f39f9a8fe9efd4dadb4a74ea3fa72f535f0e283b67a253337e383b27f9532f1a3869220780454cac7fa4c7d46a4c7932a0ed83ea79b532b7a483d2793531f51a96ae0fda4b9439d0e61fe49cf3548b251b0c9ce1b052df006a515453cc7e2b18c8543be50e52250e7439914e4b783ba43b52df4539f960f99ce1453c3ea0fb83be73351474519dbd3d5d14e3d552d301fa355434dfb67a683e28054f573d59e7d2e2d0d22e251a301fa4525218d61462c3ee7d25183133916945edde277683ee71a516b7d89cea0fb9fb1459c3be753515f45783ba0f59df1457dc6e0ef9c7d0bbc2ee289a525437e35643547173fa871685b50d743790d5403d00e54c49238548d123588d6e83c89224f2456b344a1a215a45572d08c4e1554b8b2e2915e0fe9561457dc8e0f29cc1453e49a453515b72c83ba79d514f79583be7ae51473aa83be77350130f8886a94d901144fc3e274284c674751276a983ee6a051232b28b25447cdb226e487721d911e77a84de7ed511f13d84c6779487779f887676f511313d9a25428c9e279f50270fb9eb93faca22289a1e60e94fc72aaa2c13e3e1a24f241f712c81f6290803a0e94f7b0f29df13d5e4967d34eab7789dda0f89db93a9c7fa11b925d397cdfa0714e3b28d8e5d36bc5ea68485f5362c0929498a260bd440780b9ec236284fa13da05a1019e15362e02e7b084c6807421b086a179360cde255a4d6b37b956934ece821694cab5578c475568dfa5594c33600933d27ec9fa57e8de257f478b1e2900257a478b400878a57b42bb0ae954130ac9ae370882d307c6ce23c4b8b4349e927d783c673f47cb29d8a021f28b892d9c3a20a8839e09489b92c4d3020f583fa7954af32bc8b127f184c67a54b1313e84ce79e4afb73b84ce7404af37f69e7e1389fb52adc972342a1d52a0c92a8339a15280ca76019869d061c132061494f27d89f22fd494722c8d5d249cdf65bf46d70b186d632a491325b893d1d4c9721d445d30ef81a2174963a11f48c3505894e2518952508478b37c95e5184cdfa18446178d0861652645634db953e15f96e1087c78a5ed421b3618d8e348821a33f8ada0c7802e087856122edc363679c2d1e2cdfa27b475f3618d8a3f1a2291b2cdf64c7461718c96e1184cdf660745ff37da2f5135d6a613544131049bb5170c96e17045fb1a380462528be620b45c31708cda35742f315d82f1172c5a213c946114ac49a15d821218ca25a39a867e19d8e5a3b59fbe807853214a833e23f8ee9170ca922a3953116bccfe61e45973d5952114dd82237f9829147c0aa5c444f32a38d6d104c4127cd44d78538aaa2f6448b11384575a887f9110c45251a87f910fdbe60d39fe9104c36678f430723095d90bcc49a80342eb29e92d22e142bb55a863e51141cf3048b361e78b85064cd9e2e041570d08455) (ReplayFast.packedGroup 6 0x39830270840eb240812a4cd40a302880e903be11a0b740a703b8901028cede0168c7a2409622110812a028933670840a30eb8301016c05a028869a1e19e827fb9ff27f98c0e2cd80a60eb88836be9afe1f0c4421a3c68e24046a305a87f91a6c0a21a89eca06e86991a8c902016816a1fe83e26ca84426c2868f04a85bf27785ed0b8c8828959a9d028c90201687c202887867a09fee7fc8b3630282e202943a71a394790deca222a383a67fda0ba36793050b8c3ae6be9afe0b840a729ea39e16f40a301689021f080a202942e3110890204a85ed029c7fa6c28442240812a0299a9617b40a71fe9b0a110890204a83e26ca85ed028d682016c05a02887fa31e844224080a67a09ff27fb8a7a7faa51a021808e77b9fe21c18c063dd86a24fd40a71fe8442240954e0299ece0b89d620de8e867b142e37b49ece298a51a0239ec61c1a3ea3dca1368fe82e1029c7fa24084420f8a07e0299dae0de8e86819437b1c196c9029ca6e0f8a51a021808e789a0661c1a3ea2fa80a60b8d0160df40a301683ae0288c7a03acede55740a32409e827fb9ff27fa903e29e945616f8d9e3a39ff63d38c061be870640e9fe1027c90203b8441016c442240812a02780a20b887fa6c2805a6be89cd016c90202780a20b887fa0298ede553a3fa3a78e1e0dea0727b481ba01680ea1be87025efa0650dee3fa84d8eb21fe83e27b281ba12142e30298c7e24084420de83ae0b89fe67a09fee7fc8c0e01685be2cd8a7a5158ac239e8e8a3a38d9e3d18f1a3878e167fd902a45f9fe25ef8f4a1be9dee03a97ba21b88429658bc23548dda67342e30298ede0b8a08a81d9ed606e805a16f8e8a3c68e1e40a80ea81a86fa5ef42e38fe8e9684d8e7e3ac847e06e9eca16fa071028c90202784420b89fe67a09fee7fc9f0e02883ae4059d863a188867f857831e39fe1028c05a7f985be3a28f1a387902a7f897be1be849e76180a206980e90b8c90202784420b887fa0df901616d86993a1c08e94642e33b789020278c7e0b885b6479469b3b78c7e47945b706e81a276942e3240809e11083ae3b780ee78f9f3a7cc805a29e81ba87640ef04a8381027c09e03b82e26be9afe3a1844103bc09e58880ee3b785b61a6554f82283e27b545b73b7962203b844204aa51a00585b63ccc7ee06040f336e80f1304c27e09689b91eac2c61d88db11a6c7aa76b869a82247ab1fe83e27b59d621a6e3fa06887a916dc7fa11085b682297822cc83a116dc3e27b5859f2cd97810b8c0a658883ae03b9e827fc805a3cc8e7a84da3d903bc3ae0b88c3a03b42e38229ed28fe805a3eb8f3103bc3ae03b9ed6864a3f903bc3ae016853e3cc409f02780ee1fe82e27fb9ff2302859e57042e33b780ee1fe837e02795c20b89ed2167cb7a57e437f1a69e3d03bc09e0eb8c120df83ae5888ad21679e827fb9ff203b8c0a5158d9e16d9ff5167cede0eb91e6068859e7584c1312798627c38c3a7ce437f7c39f3a7cf8c120df40ef588859e76180a25889fe203b86fa22b459f3b7984a617859d461c26e75641ef08981ed3b7cc3a309a089027c09e1fe8ede7b4954e2de95653b7c09e1fe9b0a30084421a68ede0b8c7fa1109016220962246182e15dec7ee227518704a8d26917a46291a853a85d4edf6be8e8704a89cf09f85ed0b8c05a1fe81a20f8a03e8198a861218eba84282e213d826e789488376183e276b469b7c383e27ce409f30096220eb98620df809e475869a7a081a2758469b0168f323a38e161a681a27f89fee7fc8a86909469b7689d8676c9dae2a191850dfdf0e78f9f3a75a85be0df9779167dda2761830314f82dd027c09e7a09d6206891cd027c3ae3008442016809e1678a5e2a3a3a60c08e8e3859822064459f917854e2b4831e03280ce04a88820eb8c02167a3c2068a3c66be967624f8d5a2c9459f6959a520c09676273409f588984a2a182de3a38e160278a8e0c0985e064dfee7fc9ff62cd81910c0ddae6168d9e76d409f2b4831e027962261282de39f8eb603280ce917986a0b78e863b7851603b86fa1a68b26344830260a92326bf9afa244430334a81a28f180da7f29afa167893e09b8d4e14b40ef0b78e8a387805a0c0983203b586b11e9d85618c3ae1279f0e78f9f3a14f85bd617c1a260a585b76c945676b584b016a0667f89da229e982160cdfca089826e77b582b2a1805a8765823068a1d9100c40212458071ce87dd600cb5a47ec40a47e4e272b4a41d054c746042411b0468e2605457db1d197d95fdc32a0f88a7a45f8f823e2a136842a3da0008a555fcc72e85957db31696c50c2ca6e2af84763dc8f7684d8e7e0c2800282456cb0178a6a0c096ca8fa57cb3a38f4e3014ccb1e38cc95f0e31222b57838fea63a388577b068847d301cc068f9576b352a0d95d0caa210ba44d5c8c40292255d701995d61a7414f01983ee1e7814e250571f01f9c395b1cac686b4fb31c08fb1574ca621e795d15abca925ef9c460a5416f0eb816d)) (q (ReplayFast.packedGroup 6 0x1ac00a02b9fe631f805a01a83ae24080767fb9ff23028b367a08a7a0ab9afa6bf80020289f0e8d78ac27fa9e3645c973e7f88aca1a180721e382ea2e18f823e28a1a84b86a61a78cb61bea0ee7fd40af016800a00080a27c3a35e0549fe9028ca86016c0020029e8202882d20eb805a1e19ff21109be60cc9f0e0d99fea0d79fca9189fde36e8ad21279fee3028a7a24080ae1ee87a67f883a67fc9fde36e9afa7fb9afe04a826e3049dee36c85e61ea9fba2a3837a0749ff603581f1028c05a1a88901016c00a7fc84427a080026f983327c383667fa835e7f2a4627f78dba7fb8c0a240805a0b483ae6bf8ad2152849e9189afa7fba51a02880ae00580de6ab854e94c96765f5405b00284427a080020cc9f0e0d99fea0d79fca2409fee7fc8c0a918849e7f78dba01680af7619ff231f9fe606987f64be824a4b1405b09b9dee7fca4627f78dba2b49fee30296227f8805a0298d524779ff636799ed029cb2a11286fa4b59ff5016dfee7fc8c0a29e9afa6bf825a09b827e77b805a0649ff63e2a10a0e1405b2b4854a12782c62a38d522c9873e1c79676860854e011813e327400b000805a0eb9b0a00280a602b837e0ca9a961f040af2a18009029c90203483ae39e8441002c0a6016954e1108002001809e38783560da9eaa9189e8636e9b0a0eb846a3b789026a589de096800a4be8c7e1e989de04a825a304800a36c91ca04b92ed029c05a553844200080060278e1e0d5836a7aaa4627a18dba2b49ed211a8902028c3ae94680160c9a5324b08b7a4c1405b24087fa05a8ede000890201680a67b480ae78fa35e7b39e367b1a586758815231f80a27b240af2a18059029cede00089020d6832a9618a8675a9f367ce9e367cb815231f9f32028c1aa1e392b5016c0020169ed60d59c31016c002001809e2b4849e6868ede240805a31f80a26a59ed27b29b9a758836a2219eaa7b1854a2a497be5da8b1d028c49e0d583526da9c2670181aa1fda4627078dba284869a120409f0279b9a0dc9ecd027c35a0d59c29016c0020019a1a3b7890201680a20279a967b49b9a7588b360dc836a0689ece7aa96222b4854a45ba4627b19ec229d8dba1208eb23ad8f463da8a122e087ee367890e7b68d4a112409f0008006240835a0d583520279c29028c05a00080063b7890211082c631e96220289ed26e69ec67588b360da8a760689eaa9189ec236e84823ac8eb63d18f6a2848b821fb8d9e0119eda2a38d521d78bcd028c90231e800200183560d4809f701a4627078dba917a53214e9bfa27384de5c0405b000809e001d0460d5832a6ed400301680026f980060eb888201ac90201da51a1104007000805a6f989021fe800631f9fe605a9fee7fc8c0a7a0890201a9fea78d9fe21e395c101adfee7fc8c0a29e8aba0299fe201a8f7621f8c067fd86fa40e406b7fb9ff23028a7a39f8f6a295819201a8f4a77b4007240805a0009be601d9fee7fc8c0a2cd9e82028800676180ae31e9fea03980b67c390fa0c287ee1be88a1039ca7a54980fe7f886fa5f282dd02bd6220399fe23039f0d028ca7a1e187ba2e188ea7f8400701680026f980ae24080767fb9ff27a08a7a5499fe20b78e8e3d39c3a1be87463019fe9000c442000800603a9a9602840eb001844200083e26ca80a36c283ae1a3400b82ea529001c9021a88003016844224080020eb8e79000c0a231f8ede016890211080027b49b9a01d9ed62cd9eca04a933675881aa1fd8c1e4b19e3e82fa4d9000c0a231f8ede00180ea000a07611d9db1000c0a200180ea2408ede2a1800281c9f3a76b8ac206a8dbd000cb36002830278d8bea14f8a56000806a05e847e3ae8eb23a68f468f68bca1fd9d690c0cb360c09f2e3079da1002ca7a7cc9da602a853e0b78a56817806a78d80092a1d09e240447706a91e505ec1aa461400b81b9f3278797123d28d3281e40070288ede0169c2670b9c320029b6a06a87f611f8eba3aca10a38d8a56000800605e400b0168ede0289c2670b9c32002809e6ed42db48e886e5e340a71bf8cc9002ca7a2cd82ae2b097f614f878e29582da7088002002806a8f69b7a3a58f4a3da8f4270d8cb22e040a324080a2110812a02983ae6c284766a585bd11ddb0a0eb8902110812a0f89b2a16f40ef2a180721a7947611d40a724086a2028cede0168902028a08a7b5954e70c80760299db203b8c7a8208e867cf81563a58e7e2f04e8702d952681a82de39f8eb63b040ef588830281a40a7240805a0289c3211080765539ed63b780a67cf9c3a1be87461cca08281a80ee11d40a3016844224080a239ec7fa9468076387db9a0f89c2d028cede01689020eb81620289b9a3879d6267f929e78f4e1f028805a6e680eb03a84411a6cf023af40a30eb8ede0168902028869a385cc7a5574bc3295806a2738bc21cc88ad2facaba2b09f35273c26e6de469b588869a2738bea76ba066303e3e23eb82dd2fad62214f8a562f0c26e45d49cf0c09f2d1a6d622) (ReplayFast.packedGroup 6 0x7fc8c0a3789436162a67107cd9666749432037886e39280d68d3414b26b82be2a58256682a1662b39fe205288ae207414b2269fe6214878e65640ff018802600080fe7fa9fee7fc8c0a0b8a0e293d9ff605296a6945808a1e9414b7f2868234f92f218b996267398f221b942e54589c6398a1e903fc0620099fee7fc8c0a00080fe73d80de658995a37d9965037c79e1e59fe25fc9fe5018c00231e87ee31e80620008c7e0099fee7fc8b3630297f27f880de2a58d5296094427fd9dee73d8d9e11240df31e8b1631f97f27f88afe7fb82be7f28682227810a6f9944273d83861e7871e7c3834641f91d657293b207c40630008c7a1fb800231e8c7e0099fee01880de2a5a58277b872e3829fe25109cf61e797562328ce67fd40df2a5a5827fca1667f8944273d87a61e7810a19a836e6f99fde36e962a64740630099fca0008c7e31e9fee01886fa224872e1d19fe26f9805e0379cf61e789420628f1e7618e32065811605240df03f8c79018cc7a2a59fee7fc8c0a2c9810a28e8ad26f980627c3836e0d180dd018cc7a2a582be1d78db631f9ff22c9a1ce2278ace2b4853e56a9f0e7d4971e6f983462f140270098002277885e018a14e060965a1fb8296024a5825a988165a6a25e25c8d5e24d8a05018c85e0188ede1ee418302280c705aa11502fc13206080be03140632178026000888621f87ee35889de3b786be5a9810a0a589b20189659221cede0d4487f3b7816a0b7887e0d443a725283a5220d9ba6698de266f41934be81924bd47671d9a26921fcfc6358485f0098c7a1fb800120fd23e4908df648d47ef2d8a14e85480923c5476727789ae98742df2a5816a8b040a337a9529009c00202880261d982dd1f0e42a5e8476701f8c7a0e18ede1d990221eea14e042a54203e897200b80ba5c2874e521866a35c87ad1eec2e233f85a51e9e1ee19a8dcd1d9c07e0d4847f9458d610dfd69a03e42df0098c7a02880023b782de1af85a2853912a1d5837e11f879a90b88291afc0d235895fa57996a6378a1ee89a95fd0b7c2e20b78cfe0c9a42e0c286a340095e51a7e26a3428d861a7447f0df87ee11f469f35b8d6225ba69d174c91a247859f2b996dd15ecf4a357437f859883e228a06e8179d2e81c81ca1c1837d009c0022da8025073c1ce0898481073de2671e879e78640f325b89da4304027000a14e0008a96073a58200986fa0288ede17480f219a857a3548d5a1688b1623c91a627b92564bd8eda48c457b0008a960288ede0af857a2c791e62b4814d15ecc7e224836e011875d03ccede0c981ae1279d3a74d9cbe2cda3fa2b0866a3a880f274941cf000a14e00986fa0288ede00085d21a7859e0da91e62c58179009c0022a580a23b782be85986be960857a3548d5a16888f22d8801600680266ab81ce1a1814e1d991e5073c3263cc81cd15ec0022a5a16602883860af8b2a2c9a1ce31f8a3a2b38ad215e889e14f86a20539b4a70b9c221e792b24ae8dea4b0414f0cf9cbe7ce9f2e053879e038919915ee1663b7977a073444b1e780662328579073c44a6d29c2e70c837a7089bb62cd8a763888f9a07346bf000a1662a580a23b786be1a787ba31f87a622747bb2c891e62b485491e9c00202883861a0869e0af8afe1c7854a3f887674eca3c11c7c49e917831e19180ce1eb882d1afe1662a58b262b4869e1a9c17a152c54a701833a6ed454b0da85491a8d1ea47c8dea478469f0c9869b9318b611a3df427cb88ca775468770888ba98045d36d29c2e70c837a70889422cd879e29d8f11167dd1280f814e80c454b7c6a2b60cf91d514fc75e37195aa2128955120db4a70b879e708447f85988ae11f92b64a892e22179d2e81c879e817447f11284776d281b6072444b06b9d3a74d859e72f43270c99b4a0669b690e1c45a439437f06b814d0decf5e6d2436f48292e64bf432706881ae71840a30c980a20008c7a3b7808a0d4807294585a2042a14e0aa8a290d4d79e1d9978d0c9c0a22da800102bc25604240a302b800202880fe0c2c30270a83426ed43030dc833e7cd40bf02f81810bac66a47742e39208f0e8f599ed0b7d2f64b88df64bc40df07c80de58042af6de88ba70d9c2223295dd08bc0da56d41f3074953a03681e337895b9074d33a378934505ed1b2478858647a400f6f39c326ed847a3ae8eb23a6a12600340df03780da6538dea64e40df4c8858650940af02b80020228ede037a51603f8c7a04f817a48e419337892e105ecede06888ba5e8413f6da837276a40ff510800103addae7689d5a76d9d923678a7d039dd9e0689c1d037c08a04880c2037825a09b818227c80c20bd8e56287a62a152853a07840df2d880d30349c2a0daa039034c3720db9c0502bc002028cede5108e1501ce5a2358406b0488381016d446473955a55486be555400b7e49c2a81f85d276a400324080020029e82016806a0289f0e8d79fea0549fe631f9fee7fc8c0a05a87fa9619d8689582e21fd998608b94f5))) (q (q (ReplayFast.packedGroup 6 0x7f98b5a09482fa2ff9cf61b781b206780de6f9a5f276143a76be9afe11089020b78b5a323816a47d8be636383a5152c34e6f944b30699d85049c9de2f58252049839e3638b6511ed90e6458df664644770af82c6110435b3a08b5a0ea801a2d842df1108b5a56142ab3358e11080c1f211d4063018832a0d09ecd018de3e0d69f35002c00200282aa0b783862d6890201882023a0839e0ea87ae3cb8f2696042df05a8166323a116110406311e89020e1835201882de2b18a96835888a2c6447b05a8c8e11e844111fc07e2da847d0d5df321e39f2d0aac00a0aa835612c8386110857e0b7808a152868219389ee48e9382557978e40d975d15fc08a34290324d3454b168a5168539e8e28a44b3000800a0aa83562d68d0a3a095868f383aa1eb801a94591b62d8a14e0bd8d5e44a8a1e246945d0d5c00a0d5800112ac3ae0e743570d5847b01b80620d443570d48c3a31280627b4a0720549c2e0d587890dec1aa75a832a75842ab00280020aa820308083850aac00a0aa80010b7cc3a312a0710aac2aa41c84490aac442080ca722b180621f0406f2a5a145018cc3a310a07d002c002018800a2778202342806e240838685387e626b8e721eb420327782aa24083868788b5a2ff8a1e0bea5823cb82020ea42ab277816a05987fa323931e85ba1122878a2282d8bfd03cd246039d2423789235002c062000800a24083862d680e62f78e822fe839e8f3802a006831e05381060c980f28db414f9458ab503ccbe63168b16053a16603c854a48c91d24768836475414f2f980460af8b0a1d78bde6828d520b7961a00e839244b40e7000800a0e18b5a24080620538c86039813f2248bfe026c9720aa809a04f40e73218386300889e8c38be20de85a290e810a0c980e68f0437b042837a0c9896a8f041cf073a2b5053c00a24080622c58b6a03c8b0a0008ac60e1869a0de86c60c9a3c21528d5205386850decb5a90e9156168945a0ea413f25c90f601f82a9039c30204f837a6eda18e70a400b01880020028bd63a0958603994428db40e79688ab5002c06200080e602284b20008062039808a002889225c82aa0c2cbfe0228479002cc5a5f080e68598c0203c8252022826e04282f62aa8d62168a43a0c2800a8f0413709b827e22c8bda3258c11039c0e63218b0a3bc914e1108b5a04a82c68dda2ca8f4824e0588efe296876222f84aa917827e042813600980068f044ab1918f9612a93c914fda9a6c99aba5309a55039c44214f889225c8f923168b5a2ffa13e2878a363f5a19e33b89da09b866a2f68732027a3c20ae80e514fcc5a1108b5a22797c227c880a8dd814a168810a027a3c20ae866a039414b093868209f814912ccb62321447b28882f50aae51686742531058c8d052c5e2177911624a8d6d018c00201889de47d89f62f98bd62f7804601b89020e182be03a889604982a20e8a33a1f98aae09441272f98046049866a0af875e3c987ae050c65216941272f589f627786829378dc21eb83aa40187e63c9801a22d86d103ac2be2778c861f787e22a589ae26c87760a586720b7406f05a87fa32381824c7406300091f6018806e0e180ea2a58aae2aaa36e0aa812619a85a61948d222fe8dca5a3a1ed049cbe6937a4e60628bfa38b91b60c986a503acbe60118bd60afa0a685f8bfa00682f501bc062022a11647d8002018a31e1128a262978a962ab8aaa049815a0eb8c860228be601189f60af8c0209b866a8db85a60628e0a1be8d223e58dca269806e1c8874224f406f03a853a01b40eb03a814a32e9f9e8239c36505a085049c0022f58be627d8c021a0a4de939827e09b8dc290e84b2062812605080e9112c08a0bd43a709f81250b7cbe60118bde2f5a0a61b5875d0abc02a0e841a32f980462f789f65209a0a1d788be51a9005049c12630441436ad9b226c38142587400b00282ae0689dae75c9db629883be2ce8d9e5ba406f0c282ae11e8eba3a6a12e0b782b2818a08601b9e210b7df367d09dd62999f2d07cc1ba06b9d2d052c1a22739c226fe88ba29f9c3503fcac62a58b25037e3ce2d687ae208406300084422408b5a04a91f627d8be6323a2d61e0a17e363824e24a9149009c5b670981aa6da40030378062009800203f9ff205291de0b7866a1a7414b7fb8c0a27e814a19a81f236e9fdd052c9fa7f2814a1fb9fe90b7c2de1d940ff037806200980027fb9ff230282e233f89ee1a880fe0e99fea8389ff65a9a51605987a50e9ca960b782eb96087a503fdfca160857e50b40df000802601880de03f41f350d99ee4be8d9e0359ff64089be5037dfee7fc8c0a03781f216889ee0ba8c0a27e866a7f7819236e996a50d903667541f37fa9fca052869e27e414b0dd834a6f99f0e01f99fd037dff23028a960378d52356a5827fd8fa68539dee367963266e40df7fc8c0a7f280de89a89ae0e98149037dff23029afa6bf89fa06481f23679ff63538d42112995a50780de15f80d673d89ee6f9808a3f0444b) (ReplayFast.packedGroup 6 0x29b9ed1101c40681f46bf6e69c2e0f29bcd1a9c69e7a784ca772469f13184f677f4413104813d037c0de81c469b1a69ece6e683767aa469b1a6835e0d89c291a6e03a0d99c051a1df867b083ca81544130d283367aa40730008072123a152104442b57395ca37695c5104c00201c8412123842a000867e47d86732ee8d61178c31a0c58a1e005a16d10ac66e10a457f1e49d3510acdce98da1ed104c072026c00210aa34501cc00201c848e026413304c8411152c986255a269026c09a0c28c760a885e2152901611d91f61688f92442882e227454b1fe904e1fe835a51c854a19b857d152d62e36e83365ec979a1529ed1178c30a19b844116dd05633b458376b9c620fe9d6115fdec2815853f0fe9d2511dc3160c6802a91d444382e890a373435b0d69f39029c0a67ce44077b383ca7e443a781f9ed25309f3904cc3a60cd834e6e6407304c8002110847601c811719b91dd01ce46e8748071031e5fe524407302680c61fe845e11d8c0215f866e01c86fa14f867e25c90a642e8d6249b8f3a3f5808e2a98d1a24aa2121d881160e9813e0d2834e70141178f7840654f407319f8d6240e826e6dd811681f9ed270b9f3a01ca06515fe46e0c5831e1688a1e28d8fd659a8d61045c1165aa854a9819761152cb7a3789765074c1d24d04477026a46e03191f611da1d215245633398ab1152e46e33f831642990ba93d8cfe19b867e09b8dd28c5891e24d875a2a9852e32896e2158956d11dc09a31d889e19b8249117ddae112dd620f29d71110c48e000440b227810202e8c290e9dece70a83327cd435722d89110b7c79a0c68d1e56a417f00889f694c8dd2247a57104fdf3678f83627c64133000809a31d812a102a53e007807602382a291a8132093a46e95d817e246893604f8d6e199964d05fc82e1fc889d04fc91a24d8d6e35785a28264133000840a91aa4f647d409b026830a31c848e1fe82a204c882604f9dae822a07274d9ed206787f647682d2493413f12382a231c813220987fa30082de04fa45e33f91f62c28b160d5413f0b7817e04f435b72f83fa78f435712886ce052813d04cc2a204c97d10c2c45e46b42df7b283fa74b425372f819e75a417f052879678d9d3a7269b4a7189cbe2cd8251052e5ba1e5878e74a409b31c8c02026a08a81c9ed20529f962cf848e91ba4127ce817e76b87f6441a1d270b417f12380c5052c09a7b48c7281ca08a300812a102a53e91b807670b84a247e9f3a2cc817e0cc8c1e76b409b31c809a052848e1fe80de0b7866e37342df1fe81a25ef81161e3973a5d6887a48a414b0268c72300812a102a53e91b807602384a247ea46a0a88b3293d817e05281a32c591f5053df326ed81a675a414b209814e068814a7b1a06a7089da2094c33230741a36c79b1a304414f7cc9bb67cb83561c0990e6468de2647409b31c809a2c58b0e2c0814e4cb9a0a47d414f12390a5026cc7202689b626596ae26b848e1fe80c620980de045814b1e3813f5d4922a2159759045dec60f29f89037df8e0f29ec9031e46e95d40a778f83ca7bf409b2d791f901cc706530406f4f19755002c1165754003000800a01b80a67fb80720318d0a3a080de7fa8c2e04f9cf60e1a3ce2fe9d86006934a25c809904fcd0a022a1164d2816a25c857e0429fe648e9be621c80d630c40df0318002002806e029835a16040c701b8072000800a0299fee0319fea30b87c1031c0022b18a721604073000800a01b80a67fb80de7fa80723a0814a73d83868f38bfa761801a053809901cc06e0378c860029fea00080a67fb807273d83862d6a13e761813e026e14e0429fe20609be501cc08a0318c8601c809a224830901cdfee7fa8a623218c025f0807234a85a290e810a7c3854a04941830458196574414b022814e060a36d049dd861479f0d037c002002806e02994422c5a14e7f88c5a7f99cf61f78b6a1a69be676181a63ec40a70b78e8202984427fb8a722b18ada7fa9f0e30ba35e27e40a72408442323816a05882de093812a7fb9afe3a080a67fa8c86264814a168a43a7c3a35e0ae866a7f740a73a08c5a2c580a67f997625d68de2647887a4b040a72c28c5a2c59fe61b3978101bc00a00080de0299fee049806e7faa0e27fda4d679192de2fea5a20e1412741c82e230ba1467fa40ff0cc9be5029de8224084427fb82de32383ae03f9e4685f865290e8ad6345878a7c3a0960cc833677b9be67fa80a64509fe103fca720b88ac630b9fe903ad63673d40df000800a0e99fee0379fea03a83869689ff634c8d9e5ea40eb000800a03791f62f59fee7fa8a6232183a66be9afe094a13e73d9d8604580ea03f889604940ff0029fee7fa8a6211d80028db86fa5669fe22aba26627681a103adcf604581966f9810a1cc86fa7f891b61e783a20eb95d5037c00200283a62a58c5a03780ea112838503acbe60629d867f99fee0949cf603a87960679229037c00a0008c5a0e980fe2a58ac60db80de160d4420e140df)) (q (ReplayFast.packedGroup 6 0x26830a14985e23a08e2e33f8ada03d46d735b86ab25c8109149c00201c81161aa86a214986c61b4c67e1a646c78fd8cfe9054527045809a0c28e26904a45e14986af00a86522fe46ab01c82e1199cd0a19942db277a14e897411707282da02680720008116178868734286665a9867e3f48d6225c96c5199e1ee19b8dc90b6c09a0b6800201c867e199955d19ccac6068457b40c857a44a41170008116072466704f815e042874660145e301c87c1129d80293d84a5172ce5e5098dde50a43830e099f26778dde67643833798dfe37c99e1026c002026816a01c8491056c38205645bb99c980d158db2e3029b35153da066808c11056e07e302a081026c09a056416780f8c2e80e415b01c81660568ada00085ba22989f222b86de124a43a0c78162032854e40c8d1217288c6518454f2b6831e032803690e80728fd82c21588ada0c780ca00ba43a38e90723cf8b1e1a6853a15386e633a8a4615fc2064aa43833058c2e822415b15f800216e807222989f205982c2124815a05883825218692268831240ca5723e58d12322457f01c816615f8ada8fd85ba22989f222b86de0b0a43a0c7803603285e240c85a23448fb687289fa6a59a020d79b0d178c0ca00d82c201c82e2158cd221da93e61b9872a1cf856116ec16601c85ba16ac0a602a849e16a83c916ec072059857e8fd85ba8eca43a16a83ca168869a27e45bb01c816615f82e216acada8eca43a0c7864e34880ce37289ae2d4a369160db7633b457f15f8002045c07204587c115fc166427852701c80020b886a233f817e91786661a6416701c81660b6852622b874615f813e311457f19f8001149c00219f8c460e98c367b49f3a0cba03d0b6c166000807255782da22b874606842db00080720b6867e0e942db0b6975d0e9d40a80d41670d683a60598c45147c66e477847735a9559117dbce6ed9c1e16e9bf90e9c072557815e04c8d520e943cb2b18bf62fb90722d5a20a85c416705980010e9d7a248e938203588b90e3df7280f83ca7aa435b07283130c487fe5e4431337f94190acd23e37f9235072c0720d441a319f813d059c67e057c15e5909f19057c15e0cc94127aa415f6e6832e701411f0478c0a7b49f3a0cc9c2d047df3e7b5833270c40ab02aa07230ba06d02acc3630fa07d029c0a681d8c0a81c40a73088c368224073000807227780a602a811e123a44619fa11217887e61f789b231882965a98d621b5411f02a807227780a6000830a12384761fe82a240b9a421f887e60478c72225809647d85a2358411f27782963cb89aa17b40ab02a807227780a68788c02000848e19fa11206287de31c8896042814a07240ab01c89de029a1e230080020c2848e1fe82a2062835a1f885823188c7222580aa51c86c604791f64b3a4f61b48399047cd2a5c4810a04c40a701c816a1478896029815e047a4668448c768fd8755057c0a601c851e05a8c8e91a847693d8f9247d411f02982c201c851e225953605a87fa05780de1bf8c762b6a3f690ea3b21d586723e4845e1ab81a61da836d029c07205a81668458072147889605a815e029a47291a8c7693d81a1029c07214786fa000816a1fe81661e18c021bf82b2950845e047851e01c8002277816a1fe86fe059889654d82b295083120e386aa1ab845e830840602986fa300866e0e994c2031875e3678a523379ed90e3c8961f589ae19b8dca2478f9d0c4c00201c816605a87fa14786fe0aca5421e186fa300845e47d811f3e484060298abe1b18d2a2bb8f763da8f72849a13602a866e0e994c20c48686796857e1498b3a0478d9e7a7838e7b685aa38342b301c816a1fe80a61bf84062af86c614786fa0578c0219c81322bd8f7284d82b11bfc072147889605a87fa000815e2778b1631786fe19c873a1f589ae19b8dce47d46ff01c851e0008c5e2608b162c3889605a87fa03795361bf91f619b875d1bfd5e211781a63f946d733f91f515fded27968b3a2df41e356b81e256d451f01c816605aa11601c810a05a87fa057814a19c4413147857d04fc13e104a03a0cb9ecd19cda0668085be1af447b7b583ca7e6442b7099b4a0679b69072dbb670b9c2a7089b6a7018a7634f961d052d1fe489919101cc00201c8c62317842a12387fa844a346052a06e81c9d2e81783d67e3972288b9da606081c9052c48e3188c5e8d1867e844814a88ba1121d5847a14786d511ec67211e46d7818857f1c29c21052c14a819814a15f451f1bf870270a442b0008072123851e0c28b5a0e8802a8fc851e12387fa0c28b5a0e8a33a317835a1b4842a3a092cd10ac48e1fe830a922858202a8c5e51c86c63188c028f0842a34a971110ac42a1b5814674b46d346d8131147c48e91ba3f212387fa31898023178c021b4871e2f992064b2851d1c7c7fa037a3c21b58d2a1fea46e95d851f02984061b1851e11746d710a886e57ba40e57c46d31fe9802101867e104425309486d20679daa0cd9d611b4dc9a0cd9d311b1ca62) (ReplayFast.packedGroup 6 0x73d9cbe0ca9c9907cc12a834409702581f200180710adda966be83de68f409707c8006000800e319809610881bb013a3c1025c09607c80060038002319932e2bf8a8a2d382c61c6a3c2013839e1ec876206e41f30008a8a0038b4e31a840e2ea40970258041013c04e0ad9fe607c9c250adc1b206d9be5025c00231a8006047404f73d81f26d240230de837d003c096000800e5d0830d003c002025800e0ad804e2a8802227da26a26589b658184465898caa0ba80f50adc04e0ad83820b3c0fe01c41bb1f1825a153836a06e9b1a6c78e4d0adc3a601380721f0811a17284720359be5046c35a37b82b5013c00e00080962a882be013a26a2658b4636185fa29693b20c0404f013838203f8009013c002025800e59b8aa20b38c6a31982028f080f69608d52356a32a334a14e0eb804e23c923292a845e1a3833e6f39c327089b9e1e481190c0c5d2135a19d03fc0fe0c09f0d0e9c002025842e854430f59b830d0dfdff23059fe90decc26310a0810c0c0fe0c0400f00380ad0dadafe6be8e4d0c0c3026ed400f000809610a8382003836a320807e2a882be85b8b9e2e4837a70e83ca86d80450dec6921d7a0a60df8dc61c884090dacaa20af8c66914932e2e4a0a63718d868b98109003c3a610a838236d8c0211d843e100837a0da81ae6f383ba003436b0e08c0210a8db600080960e9847610f837a1208c820da87fa17e83c910fc43e20f448303a883d11dc3a60e080020258c66080883d117dc7a74a88ca74f436b1218eba3a6936a0ee937903dc0f66ed9f1a0da9f0d10ac3a60e0809610a811e0db830e10fc0fe8719bb606b9f0d10ac00202583820e98c660db8b6a080c2026f99cf606c9fe5100dd3a72f9cce2f19b490dec37a7c343cb2a882be2e78b92829837e371880e68286e222743a7000966e0254383000962602542b30ac92390dfe0a6167437b7d49ff22f19be50d9c3663088c4a7fc43677f98c2681d435b4c18dfa0ad43531f0835237b8f850d4d79a37e97b1025c0960028cfe93d833b551954255994463ab953d0c9d58a513959e3ab95790c4ca9a4e142e37b39d320f19f910abdec27e183c674940970b8848a0018076018a4220ab80025cf80960c481ce0459ab60ca9a950c4c062001a42296385d695f833a2b380ca43a9a526be9b3220a922d025c2e2122800601880765cfa4220ab80020c483260ce81ce309a58602587c10cec5d62ca874a2b242e3068867e0b842e701e837d0b8c2e60ab815e0c9866e05491de0b883a636e8c225e943277cf9ed60cba0410c4dab66a5832e6c342e706882ae0008a8a963a592010866e8c542e380b9f2a0cb9ec10add2ee4b88dde4ba42af0ab806200182b60b6cb1604242b70ab848a001a58600082ae12280060188c6647d80765cf80ca4cb8a8a20f837a0088062001a4227c39e827fc9d8603387f645c912219aa18242f875d0abc00231a81a1073c062001a4226be9f0e7a0811603340cb7f995627cc40630189f0e8d79fe9001c0ca0019f0d034c0d27fa9fca0dd9be5027c09e7a09be60d99fe9059c0260599be5056c15a10a41cb2878a220ab831d03ac32603a416712c9fe5056c15a74b8196769415b06c81a671840b302c8fbd055e192055411f902a40637d8dda57c41173528d5a5cf872604240ff10f83420cf9c2903dc0f60cf833a70140f76f983467f240cf0cb832a7f240cb00180fe7a040af0c4835102ad1b62fe40a701f8d0a1aa9349026e16a8458a2258f40971a4a26a43380ad01cc47627e40430e082e1002d55a3609565000c00a0d680f60268072000830a0108ada90e85aa0c7894e1688d1203380ca029897202540a70ad82e624f400300280720008116267804301c800a03d85aa0d6809a0568562127a41291780ca34480421cb967626389a21f99485010c8aa99088ad002c04201c800210080420d6809a01c80020298686000809a0108072029867e03d847612483ae04780aa55a816684f80960d286fa853a07e74c9daa8188a761e78009047c002026804201c80a641c867e2fd80f685c811e5f6872e222a58217281ce5d88dde5d9411f41c81ca0f240a7010835a03d809a01c8002029867e025811e25c86665a98fd1047c0f605680a601c809a0d6804202587461cb8b0625c86fa00084920eb84762a582be0478d6634190f22cc85ca0b680d612088ba70b9c221f29b490b6d2423779245047c15a02980961d1872e12484765a99b76172866e4d481ce5ae855a11780d63c59229025c2da22b4043026830a0b1835a03d8072000811e1478e8234286661eb8bfa01085c202a866e46d8dca15e89961f9867e358964a02545c33a08bfa0108d0a0b1866e09d9652170968d147c11e026830a03d80720008a7219c8475047c35a03d800214780f6029815a054811d045c11614941cb93182f5045cada90e86ae0c740f7045809a00080f607285e21498e82199a43a36296a6168864e3e342b70ad8d61086c64e086452719b817d03dc116)))) (q (q (q (ReplayFast.packedGroup 6 0xc869200180020d4a26a00a8caa008806248e403300182c20008ada90e831e00d80328d680ca31582b2124843a02940cb8d680ca03d8c52059817a0278aa220040f70ac80621e240330018ada0c7803690e80022d082c203d8c5600c856503dc00690e800203d8c4e314816601f85a2034a3c103dc0062b6831e00da43a0008b420b08bf200ccbee00c8ffd033c24e17d40cb2d08bee0db8c5205940a703a849219f878a10b8699018c0ea59b809d013c5a21a6807100cc5a20c4402b0b08ad22a282562c8402728c8bb5003dd720f19d61001c02600380062f9818a00380020018c4e3158032018802600a8f062f98c5230091ce55695522159fe6769a06e0e281567cc4033000966e00ac02600380062f98002315804e029848a0618002003800631580a61228c4e0188c5200a8031029c006009800e2f9818a000800e00180263158c5200a82be4078aa22d0a0a62f7876a85f813100cc02600380062f991da47880023148c4e31580328ce8e8205e403330083ae2e7883a00c404f000800e0018c5631380fe314804e473407f168a4e500cdfe6769a06e8639f31001c002001803210e849100cc0060038002124842e00c878a8d681a100cc002001849210b800e2d08032029867e01f800e000929a2b18566830876e2e88026342866e37289961f6868a0709651029c0ca2e940330008006124842e009800e54b803219f807f04f8ca900ccac64a6888a159400700989f6003800202980ce01f811a03d87ce040856e1688006874807602080320b58115001c11a001885a0598126041875627b933e57995fa56c8212272940d049cb422b1929a2fc881a1d441032d0831205a8ba903dc00200380a601f811a009848a04080f5046e35a04180621a841033a080a903dc006013885901fc0ce029802600380022a8966e03d807e8d6810604086a101fe5823a085a20bda14e01f863a080811903dc00259b80a603d807e11fa54204940f703d82022164133488921e46e921a3ab9241049c02a0ac40cf029800e00080ce414810606740a702980ad033cb422a88ba5029c026000800e2d08e8203381261ed87c604c8bf222a8a1e25c90f604080a646d8bfa28541331f18812830810a03f80ea216412754b8001046d232488921e46492421449219033c0020038b422a28ac62fc881203384bd03bceae4f440bb0468191014da6a582402700080ee2a88052000800e00980ba15582cd03bc0ba009800e000855603b41070418c4a30f9fe9041dfe6310a06d03bc06201c40cf8308ba502ec02600080ba58981a201c40bb0008556003402b00a819a0334027000800e315802603b80ba2e68c52313901a040a3c24cd804d040c06201480fd03bc0020038c4e315966e05440bb00080262e6800e3138c5602e84460bd807e03f80ea8f040bb00380023138c56054404742390963789081009c00200992d2003800231587fa01196a20c08025011c0020038b423158c4e314802601880461f3811e020c10a874897202e874d011cbb62a68a9e28980760478d621fa85a2146810600b9e8e12d857d009c0028ca80020038c5631380fe31481ba00380023138c5603f87fa31480461f3875602080021f387860038c4e31580fe3148c028f080260539e827fa965603b9fe1011c00e0008c4e31580fe04787fa3148b422ed8a9e1fa8046020e48a7d6838a10481e1011c00e0008c4e31580fe0478b422ed83121688a5e34a87fa3148c028f0813200981267d6402b06a9c61003c002003804693d8b2e020800e01180022d3a4f60e78102106802a008819f018955d00ac0821a4810200380022d3804693d839e10682c602ba26a09583aa32a802a0068106001410300380022d38046020a4f60e7841a2e68102152819e4cb8c6601890864248df64224103000800e2d3804693d82c6020839e2e686920ea801a00aa0a63718d86106843633f81020188339040c6924eca2e6040800603a8179067cb4e0b1a0a62128b2d033dd860679fe5020c046000800e2d3840e93d839d011c002003804628380820338062011807106adcf606a9d2d033c00e000840e0118b4e0108baa032c67e0c44047000800e6eb80ce00080ca2e787fa0208c821f182b6916888e01187be1e888960188b960038b4e0b1811e8f09a1604280ea0e7824e2568ae624680bd033c00e00080ca2e7830203340cb02080ca054c06200241332d38bb62a68a2609b827e09192aa14640cb000800e2d3840e2eda3a231b808203287ea04280cf00380028e88c6e0208b4e04ca3c247e8159032c11e04c93c207c82520db408300380826eb8001025cdde6064083000800e02582da0c38f060cf80720ba815201c80420d980ca06481b603381ce45c8d5201e808227fa4aa220433f000800e0b68a8a954430f0b680022a28432003419b06d819a76942db02580020c3800e1088c6631a82da0cf40cf7c380ce7a0433f047836e0ba80ca06781b63249d850c3c002025800e0c0d1b608e42eb) (ReplayFast.packedGroup 6 0x4381b262d409f00282564f54093024809e18a800a168856e02a958257b934247b95925699452084824218c8faa89689520798e6a06395de3968f5244c8e4a56d8e0657240ab16883260008dfa568860655f409303b809e168971602492f654699d250c90360439965024c00a02780ee15b85a25c582f619f866a024950e50998164ba863214a847203586ea6fa84ae38399ae84e8109024c00a02780ee16897160bd867e19a862a37b81c60c091c652c817a11c80d640d849a32891de86294ee6f789b602a80910c0c5a28968e6a396984649793063288529071d3224e991aa07186325b484723289fbd0bdd3da536928e63a82eb40d82db04398b903bc00a02785a218a800208782da03b972a18194aa603925640d810e5f842db0008dfa0b682df18196f10b6cdfa5c9421f27b821e37ea511029c2da029860616e40a702998e10b6cdde37e981a18198ed03bd31a03b939d0b5c60649442cf4db86064dc4163058820e52f42535f18eda634409f027856e0949522676943a58092fe0acc20e06c810e65b4253027862a00280020948dfa63986066044253607860663c41871819261027c2520279796169858606142ab4e6822a4f3425315b809e38697961658dfe0548cbe5a299b9027c00a027862a000860617f409f094809e63a425737d93cd094cdf63ee422f08492ea51b98e9085c2164f3422b1818001085d4264c593b64d99421080d70e18c948907fc6325c541ef892820e94241e33408215070e2e260441a34e68eae4c541570c6a45e95c8a1e3438945049cc663db402f049941d002c66a00b89da26f800a187856e85584960558e82168937e522820e5e581620688d0218f85323b4a0c65bca0fa5df41a366c981a331a219058d7b63a49865055c5a619491f501ad81266a8e92676402f19a802e194806900bc00a55681561698e8219f800a093861e522979600ba2420e481e6083a62e15b979a35e893a48d970e5bc863e3b68d0208a977e394a4c20638ece3bda4fa14c89ea05c81761258bbe5db8d72941402f88881621698e82093861e0688dae00b831687480023688da65e692365c396f2035863e6df9bba6fa9c3e71085020d08cd23549edd068c5a6108841607885f226981c20688d564aa96f1078c1c20c6831628d8a09070c002369979a9589f467fe832a7b841b70688f6e6af973e3ef80f9055c00a4df40cb08b91ed024c16a8dfa69a024844d002c00a16880ca19480a1032c0ca055800a168856e04b8652083836e04781b2161996d032c00a16881b603280a106dc15600285a215b812e032820e3788df60db811e06c9971055c00a168920e032c652002c56e00280ca05594c6564820e04b984e49c81b327181b5055c0ca0028d3a524812e03cd56603c90365d840cb4e2800b1698e82070800a272856e032820e04b8de2055959606d9851032cde2532400b1698e8200285a63a081c237889ca078817a06c91ca1238dd62e7a29639b80c9078cde23a0812e073d76640d9245070c5a63a081bb378938d06dc86e92941b353c903647241ab1238041067c19e61d41a782a983d068e4163e840d30348f65067d87e3769879053c9da1929e46889a23207f814d066c6ca4c8419712d8d75064cde2537402b00a97e9061d062417817a34b859505fc48e939417b056952a37b9519059e6723a08151056cdfa378951d028cffa37d80a1034c9ee37e80d1055d272378927504cd6b204c98fd054c61214d414f2478d168bb413f38f982d04ccde2640412730085c9046c7761dc411713a869d041cd060aa410311990b103fc5a224840f70d393f103ac9322a040e35a79159034cdfe62340cb53a884653e40c320c885621e877a64b40b70f79c69029cdfa37898f9013c04e4a9409f37f98f501fccc24f840638ce8441015c05607b404f03891ed00dd0de412402b3ab9851008db465009bc9001c00673681a6717400706581b275e4003001803600a80220008036001804e3158c6e123a1062878a322b88bb633c8189013c0620018022127a3b290b8cfe0138041018c036589800100dc0060088002018946600d406300180228eca42e33f806a018868101ac5a247d406300180228ec80c2904a42e33f85460348009016c9c65834037324806a122402b000974202d86c600c8042123802a12880f900ac0b6904a3f64278029008c006008a41e2b6a41633f91f600ce41e2b780b6904a41616886d500ac67e1fe82e259c96da34f866e0ab8dba5eb4023001800200c802200a8552149811e0db804231b86d259b815900ac022000802a00d80ea059966e319809e4b34037008883d00ac0ae008c0320018002008802a1498c6a31b80f2056966e1b48009009ca1e009402b008803200185260d4402300c869200182c2000802200a817e4ec862e00d806201f90fe0b7896e016403700c8022001800200a82c21a493b2320883201f90fe25c896e473921e4909236464814a48c89d23f2402b03c816631980620024023)) (q (ReplayFast.packedGroup 6 0x36896221397fe079896e6dd8d6e1a5a1c1058d7c662880da2588ee9053c48e04f862a277816a2e7838611887ae987410f0b5928103ac0ea0d440f3029862a000805a03c848e04fa52103cc0a600b80eb0288059029c62a000800a0168de2029848e939813e5cd86065c040a703c805a03a820e3788dfa18a800236a80a260980a604b996a21b86b201c40f3378862a002805a03c848e939938d03cc05a37e80a299340eb01680a202e40d318a805a00280ae123a4e647d40a30028219024c05a18a800a34a8092034950e165817e02840d302485865e5409318a800237d805a34a817203480925ac40d337c8df618a805a5e3800a05f406b21b887a538405b01a971601a805a5c340ab3688001016cde201a805a5c6406b02a806a5e5409f02794a501ac62a002806a03aa4ea03480aa0168656093862a002848e0008da636890c65bc893a15d8eda5df89da25b81063f5935a6c5a0523368e2a2968c7a0e5845103ac05a0d440d34df80ab03480aa52440d337880ea03480aa016806a18a800a52d94de3b6860654082f225b918d034cde203a821209389ca02a805a01a800a03c848e472906641a94b615d8eda503950253a89da3ce8b161ad95ea03440f302a805a05640eb37880aa016932502ac05a18a800a02a865693a8351029c0a600040ab02a805a04b80f204b8d8237881cd034c0ea31e40ab4e281ba016c06a3a0862a00080d2016817661e405b18a806a3a080d202a8002053857604392ea543805a57b414f03496f1043ce82181972502ac0aa4ed40d318a8002002806a3428e82034810e5c5821e3ce96e2272895e18194ba499a4ee60d820e3ba9b523df410f4ef93ae4e440d301a80d205392425bf8e8215d97325248632915805a043818e3d48e4a572414f034862a000800a01a8d0a2728dfa0538162061861606494aa3ce949e21ea5da5124193061a45639a818e3968f526118e4a0439571061ce825b941633a08dfa272821234289f615d8eda181940e058810625b930a35b972a3428e823ce910e39141633428e826358f3a627414f0028e824868d0a3b6860648c8ff23fb88ce4a140d318a806a4e280023a082cd02ad3ce068942501ad1f602a97aa02a806a053862a064800102ad1f618a800a02a816261e8002034848e937817760e86065ed416302a862a0028002058950e37c9506123a4de5348606529416302a806a0538f6102acdf6161949101fe4565c9406b230862a00280aa0008042123868218b909a484819e084816215d921601a8cfa01f96c1058c1c2605407f084900a25e807d02ac0aa18a818605d80025bc8216163816261e820a63a41631818252058418700081865ea81935be86065cb41871618df68c8819a53194fe08489c201f4177604987605d99d902ac0aa02b4153054905900ac02a46e41775428eae639417319481aa04fc00a59740ab18780a903bc2025c940ab0029c55025c096603402b18f921d002c02a18a800a559954608a953d027c22a534409318181c100ac56e002809e168802a4909492016e60e016824207f938a035a1aa39a8e5a3b5823623f895e6058f2a61e405b4f698ea0ba984100ac09e024862a002805a02a802a03b81e218a85a200280ee06d81c6272848e18a816a2e7846285387de0008832181a29652640ef06494d100ac5a2123862a002856e03b8d7e04f80d6083817200aa55a000a4561818e6a39d97de5ed981a3968fda0618d0244c89ea5fb97ce2ef81b105cc66a168848e18a800a2e7810e39ba55a04280023699c3d04fc1720aa40ef18a800a15b80ee04f81765c941b32c59679061c20e210a1be8878e5223e823505dc20e06c8de262f413f123800a15b8dd62e7810e39b98c21b698a103bdb020aa40ab19a85a218a800a03b91de2f9818619a91de2ef856e02a813e05d82de000417708382a606c975104fc2ce00040ab4dc972608382a606c98ad016c62a002817602785a2024862a002856e04f866a168848e18a800a34280ee86289a6016800202a82d5016c05a4a041b74c98de24c5418706181b607181e308a94a5071c002181949a40d94a106dd4d252e903653341874c3822a4c44177470822a46f402b05c820e06c8de200a98bd05cdb02378855d04fc13e4bb92524a081e249a413f04f8de2061800104fcde24a440ab34285a201680021819219016d24a465927e499805a3b6927a48c8b1625c86ba4d281b5027c56e02780aa54892fe50e82b267640ab0278092300800a524858663a92ea50981ee0a6822e678963a16b409f024862a027800218180aa05c862a000860604f981105ccdf68b840ab18a80021818daa19a80ee02a94ae604925a123856e4e8820e06ca4a6503913a44d883264595321d740ab18a80021818df6529860619a8c020909252071829a02a817205d963a18c824a33f9855071c00a94840ef19a848e18a800a05a82222e7a566116875e1eb8f2502ac20e480a0aa0a7409f002856e027972637d94d64a2820e) (ReplayFast.packedGroup 6 0x6a5425f6be83c269f42570218262393a21106ee44206e418f026808904fc4de06383fa04f42534839211092c00a93d8bd60e8424300287fa06188d108fc60a000423724ea31508bc93a1ea422b24e93a9089c93a685422324e875d087c93a25f421724ea0c9084c93a296404b24e8049082c3fe7ae9e4a0d19ba5080c3f60809c160cb9bc5080c35e0cc9f2507fc1fe0fd9b560d79d1d07fdb3e721834672541f707d9eea0f09fa907dc3f60f49e6907bc34a72141e70d8833672e41e3078836250141e378f834a7aa41cf0ed9b8d045c1168cf41c77b69ef60fa9e95070d3327a041bb6ab8c79049e32a04941b70fd83fe72541b32a6915106bd07a4fea5f502dc0b6776417305c9a25068c9d618ea2fa23d406b188806905cc3ba6a040974449a1d01ac0ae0028f7a068a5f625b806e41e83122ea8b4a2d181724ab806a38181ae3838d12576406b25b800a01b89d601a80961fe961200b80720b4858a6a441af00280ae0c481723de81a297d896e01b89d601a8baa2d380961fe810e1f3867a06ad17a21d904a13184ca06441a300280ae0c48baa2d28b4605c809601b8d62068862206a81ae854898906bc0ae068800a0c48baa2d28b4601b89de5848266445892a35941ab27783061cd41a32459615067c272262419b68b9a7a0f79ac5064ddba0ee9c6505cc93a4ab8baa2928b4255d416b79c83f2739416743581520ef83d62be41534629cc503cc0f2435410f290858295140ff05c80fe80584e681440ff05c84fe132a02903cc0f2133a00a75383ba7ec40f37f09d0a0ee9f6d01bc66203c800a1fe8166010819a01b810e18880fd01bc16600b800a0668b6e03c81925a58042054a1121fe85761889b7605a817a01b8fa9066c16600b819a03c800a06496963f1816601086761988152844a55e1fe81ea1889b7603f8bb202e97560519d1e1329d09066c00a03c819219d96963f1816601091a219ea55e6e19df271f81ae02e419300280f2059804219d970505cde2e78084ce783416703c828202b8676198800a8628d862359705054c0f2957800a5bd964619d8096059817205491a2198867a09c9ffa03f9fd66fd9df2328822608f9fc105cc00a1fe846e05c40f309e80f200287fa19e96f695781925f7a56a494419319ea55e00287fa03c96f637e97e695a925d063d3fe7f083de74241733a98dfa494416702581663a09059043c9ee2dd8b72613402f994802d03cc62209e800a1fe80f204381f605c82d240b8071061d6d692c41776bd9a39045c1160fea00a0f7811505ce55e03c810e05c800a07d85a219e800a07d8fea40ba0fe1fe90a209c825e23484fe8cf8c9a33b8d9a05d905505fd61205dd1266894173002810e03c81f640b8041043e55e00281721fe40f3957800a1fe80f2043817319e8b89043c676043406f00287fa4fd81ea01b410f03ca55e00287fa19e9e523d584ca043416b92f98b22dc98b903cc676957800a1fe80f219e816903cc67a957827200287fa21d817205d886a0fb817e1329a8e03c9c9505fda8603c9c9105dc00a1fe9dce69683ee03ca4b105cda926a284ca697415b00287fa4ff815a234416b05a828605c81760fe969273c41777f084c67f541730f7913d05ad01221d416326e9116415892a22c84f2339415b13289e1053da7e4329a2104fc3e273b411775383e274041032628af20a18102434902674884e272540f383f812a09a829244740eb0388eca7a5405b01686a5036c2c60afa566115404742a8116036800a1fe804641b867603c404704580ea036800a1fe865a04f814e045804619290423ab9075053ca4a0b182be0b08a2e0b282d215c9a723d5904a5529a8e2ed849a17190b504fca522928a3e28b90d9045ca522928a3e28b90da42b80da045865a08690c637890e1045d0ae0368676598410f0a18ea903cc2be0b082ca0b485727ab896678e40eb19e80db00287fa42a82c60b280da17a8002183860244640db42a866e0b182be00287fa4c78a2e2928bb6000860e1809162446812e417409799c8096605408b8caa1160228385034c3f279a40a71808001028c3d2757409f7229cca0d89cdd024d566162938901fc4f67a5406b844900d016d91204584ee1309dc100ac02a491400b016862a024807e027952254391c600093222578d1200294b2028817a3e4814e53994ee01a80da3928f5a3c88e5a3ba89061c4870e2ba9686451409f01f805a18a800a02980d293a864602740d3002805a18a80a6123a4e601f8002378813e537860652d40a701f805a029950637780a254440a7016807e028815901fc092016862a00283ae000807e03a8c02123a4e604f97aa3e4814e02992ea38099e2509993a3f780d208380da2588eee39a861a3968ee9029d38a08392425ec80a6034e24a5cc40a72578e6a0638e5a3d48e4a5f98d96646407f18a800a016800236880d234480a603c820e03a848e3e4a4ea04f862e01f8e6639aa0c63c88e5a043814e05886065f797ce1b08866))) (q (q (ReplayFast.packedGroup 6 0x69849609c83c9019c05609c80760019c8e00281a600a9c66038805f13f86764124057002839618881a600180760f183b2015802a3b9850e740405768c8032069828e099a526866917a10a84e2740403306681720f183b268d402b002839697d89da10a83422a6862201b81a600180762f686764dd81aa3ce84ba00786cd001c67a001402711083f2757400701d800a19f866e000800600982923008c5631a802a08f82ae05a80d20a6838a36e8aba00c85b22cf864208c81d900cc09e72284ea29b842100acc6e31a8c020af8aa25d0974e0c382a6088875687b801693180ce0c7802a0179cb500ac03243b85b200a855a0b08d6204c40330529b4d00ac63616c9735001c00619f804601d8002002866e0a48c5631a8c6e3f3802a08891f500ac3ce0fc8aa22a78216798816a0349ca20198409001c66e0028a9a001824e33d8281001c00a19b8a9a0ce823601d80020f3867e0a78c6a31b80325d0974e0c382a60b080260a08756005801a9318b4a0c786ee15680561bd80ee00a863603080066f54033002829e0f383f219b867e1159e5e03482ea8f78362078810a1038032860842675740570799dde7dd9bd27da892e3908055017dcde6d09cd6001805d08dc23629282810e2c516148831a7219cbe0f09cb50abc2ae73483c2727437319f867612241ff082867e07f433f6a49a8e26e424768c83da68841ff07f842e0fc82172938d3634f9eed082c43a00241d711781d607acd76086416b05a83ce0f09cad03dc38a30f9f5901dc0f619f826e3c18075073c00a168824501dc1ce01d800a46d816d073c00a03d966e09e80126b5820a0df81ce0e5821a07a92aa12e84b619485a209441eb0e580462a6a2fa97d8d560a089da8a48215073c00a09e800209f825a6b58012866833e8a082822a29f5a086939618381ea07381c20dc95dd0cfc25a09f800a09e80126b5a19a0cf41cf0739b9107ad39607a81c20ed9db903dd66e03d846709e846309b845d03dc26e2a6800a0a08b460a483968be8cee22c80f6276896e8a4a2463ce8932972445f14b8219095c00a086852e35d828a0958ca64fa445b08693ea35d436311683620f08455116c45a0f3823e0dd9b3d116c4560dd9b8d112e486522435b2d3839e0d6423f08f9d110e0dee275083f281541ef80f83d674441e77ca83ce7c041e307881e60fc83ce115834a78c41e708f81e607b40a3759844a0fd80a1037c0de0e083d20fd9e650e0dfa60f09ee50b8db8e0f49ba5028c0a2759400f003844106dc1b65b340d30b880d20f38381115de5673283f27dc44537eba08a0f09ef1113db2a69183f26a8444750f9495110dc5e71683c2718429b002829a34f82e10a6c00a0ba82990e0c3c272942eb00283f20f3a49d018c3820188dca0ba892a3fd443f0a885de04e440775f83d20fd9e7507dc1f6101442f10b9d4a34d9d1910bcd324d8432b10b832910ed35e34c9cf910dc60e08644332a8828110bd47234f81b706d9d1e0fc9eb90cad4728d48d3e5af429b34f9ca60f09cdd08fdcca0f09c9507fd3ee80e8d32811413b0a8832a04e8299057c1fe05740d30349cdd082c03a007816d080d296563801e3be41ff07f8202082408b0228489086d6f299a821a3a096e65bf81a608f441b0dfa1d1043c96e23b40f7288810d017c05e03d411b0468009015c4ca015439f3298419044c39e04443430d0800910ac33e0024427279923d105c4166d844233b885990e3c38e1089e560fd9f81108c3c20f49eb9106c5e636643eb1069a7e6a883ea6a5441b10683da0fd9b05106db2a0f89af9105c3da6d64413105841a1049b91106c3e20fa9b99105dbf66e983da70b421f1db8b9608744130fd9be5085c216866419f0678d75103d336062877e5fe92bd102c79230644033268bd90fedf7e81383d674643cb45e80ea13984e276f43af0699e7a45e850e0a19de5069d6f218881a6086c9265be41a799a96e651f921a086936e25781a654f421b1688219069c6165b881a691543ab45aa00a0f59d010d5c2260d540f729a870603d43a75bb80090e8e6260a042570eb8255063c3ae06341270eb81250e7c3ae1c5439b0eb902d0e5c3ae3b1408b0eb80890e4c3ae440400b00287f9009c3ae00940630eb806100dc3ae00d409b0eb8099072c3ae07243830eb84410dfc3ae91b40530eb805107cc3ae07c411b0eb81190dec3ae3de436b0eb85bd08bc3ae08b423b0eb82390bec3ae0be43670eb8fe90d7c3ae9a042ef0eb82ed0d6c3ae2d943530eb88d10d1c3ae4d543430eb948d0cfc3ae197433b0eb8bad0ccc3ae333432f0eb8db10cac3ae24242a30eb82a10c9c3ae87d43170eba0dd0c3c3ae95e43030eb85410bdc3ae94642f30eb8c8d0bac3ae91c42df0eb9695091c3ae09142d70eba0fd0b3c3ae12842c30eba0f10acc3ae34942ab10987f90a9c3ae85b429f0eb84910a6c3ae0e642930eb88610a0c3ae2ed426b0eb83a1097c3ae17b423f002823e1fe4013004825e0ed83b2) (ReplayFast.packedGroup 6 0xac44e0fd83fe688402300581e9006c01600a83ea6c2801a04a827e097401b0088046006402300580864ca401b00580224ca8c72317800202d8da2006816e00e801600f80a299080c500fd7d21db818900ec016008932a31c8c5e00080b6368801a012867e075401b0058066037801a00e803e0488a0202887f65dd4023005804e07d802200080b634c8da2580808a42780960fd83360f09f05025c016580800203283d20259e49032d60278c8097005932a0d2809502dc016101408b005808a4ca81f60dd809719f838d021c08601dc67e117404f025802b19f8465008c016008802a032932a6c283ea0348c8604a8afe2c2804e02d822e7a3826201d40d3005846200a40cb19f805d02dcb162c2804e35688f2023810d020c99a26a824e04e402b00a805f0178d61008c0160208902008802b0058029020c08219f8021020c016020932a025c2f231e408301396227a3406b0058001013c05e19f977209b8b16086806a005932a03f81f210480164678cc601f82d2070846a013919101fc0ca4d0406b005932a04a8115017c016017977201a8e120418d12020406b005805e5dc845e02181d6081405f01780165e295f5017c05e0058b0a31783862408b5a0be405f017866e31f405f0118b162bf8b0a088806a0c6978a005805e0ae810a057406b0058d125e2830a11781d615a8e120b38205005c06a0e9800a19d867a01a807e0a1867a01a967e0d78096069801618882ed01fc27a03b407b01e810a03e82e65cf80d2239406b19d800a025867a09e82fe001806a2e38b9609c809619e904a0bf81a606a80b603a807e03c84fe06440b78bf80b64544097002867a025862256f40b7011810625b80b5025c27a05286220b5809619d8d6205981a60388101025c67604f967e18882d609e81a63cd8e0e0d98c9a07782420e68d9a16d817613d9126025413f59f827a069827204f414b09e814a188a54612a414b09c81a619d80ee0528169059c35e03b41532a68b4e07e414f07f8009051c22a00141332e58221045db0a0fa836902ac18a031978604581320ed80a904cdd8e76288ca755411775d9d822329d51044c12a88040ff95b81c60fd83e27fd40ef59f81a603f811259f81a643580ee457407f01f84fe13e9dbd01fc07e77d40f304c814503bc4fe03b401703c8166005814e13383ee0ea41131738111038c3060698116052a526329961203884fa05d414b05290a213f835103bd16a0ea80ee459414b143818503fc0fe05283ee054930104fc13e21d414b0528805056c12a0b5832e304413f056813e090416b09e8115054c15213f84ca7f1415377d84ce779414f43580f22be83be4608151052c14a74384ca748414b13f84e674140ef06983ba0fb80ed051c50e3b941330f783b21439c6903bdfb203b827277840ef5d39fa213f84e67e09f6e5d19bda5e282027ea851614e8a667c18f0a2af834e84da3ed038c286053817d034c0463358cda0d586f208440c30309b9a6ea84da6e540c30309c021419bf9030c4d21389c3502dcfd608440ab76d9da22329d59019c45201983d20fd9e71027c05a086408b1af82e20fd83c26f64083075819608640770a2833101bc41a1f38081019c47a114405f0e0805e0ff83f6727405f14f9ec1008cc72358401f2768391005cb120fe90d6005801e00893de0179cca0f49d11017c3d60ff9f71007c0160078b1201780660f59efa5638a1e841818275b406772e958e4a58a1e692405f0058976007d0d62c4805e0f583fe7de801e7dc405f4358b127459cca00783d207b40174358b127e09d1e0f3a03e4f7802200596b681440170f3a03e007a04a0698cae4ee958e4a59e0e03f8a1e0058a660808f0a145a1365d2831e7c9405b016991100dc0360ad83e60fc9a7d015c0e64c1402b19f8901007d74e0aa4007002829200a8006017800a0c0862208e801a315a4f62d3801e27683a22458055007c05e00280060c0862208e803a006801e2d382822a68206117405f19f802b00a8676001802a188800a2d382820d98aa2107819e069403709182b500ac02a0018b4e00283960a08aa22a680361a040572d382822a88a9a11781d6086820635d88b60d64037116845d00cc302002402b001800a0c08032002807600780062d382822a6935e2a280aa00a4033000800a00780760018b4e0a08a9a00c82760e58292092935e00d821a136850672481ce47d4037001800a0a4824a01d801e2d382822a68a8a0e5803200283f20f9935e09d820a368821a1369e7a073836e051996d00cc076002801e0018b4e00082822a6935e00c83e60fc81c20864033000800a164850a086402b46d81ca3db9565007c0062d38432002400701d8006007808a002401f00296ee00281a6001807600a80ea007827200c850e02d4033069800a0179db900ac00a001807600c839610a802a09981ad007c00a01983ba015839618881a6001807603a806e0eba52612e9dbe00784fe19d803501bc006002807601983ba)) (q (ReplayFast.packedGroup 5 0x93806200189de0198046007800a0039e46010802200d8032325866e03f40372e58ce2008400f0b2800e00280021768006277804600d91f5003c0460008062007800a01f804e26b8d8e36480420db814631ba392026818a0034063007804609b80628bf8109018c01e027405b09b80020938062007810a3c1803d013c66e0334047000804e011829e00240470118002013c052007800a01385da027802209b803202f404f014801e002801201d807e02580060c487b21f381360404047000801e002804e02280060c48b8e31a8046086822635b896e454805a5a3826a044408b000800a0138e8200fc06a0868002093801e002860e024803e03c82a204a827e0ac816291e833d00fc21a00284ee13a826e09f808a027803e696839e0c54093002809203b401f002832200740b7676812e548409b031844a3788445017c12e05e404f3588c6a017401f013801e002404f013800202d809a00240b7044866e033a68602d411319b8bd1005c01605340ab00580a9043c01604540c300580c1027c016027410b005845d041c0160fa40f700580f5040c01609540ff005a17503ec0160ca40f3005838d03bc01606d40eb005815d038c01610440130058011033c01603340df00581c1036c01695540d3005935d032c0164aa40bf005890102dc01687b40a7005a62d016c01601640a3005a459025c0166b5408b0059a65021c0166c240830059e8501fc01612240770059329019c0160a5406300585f5014c0161a0404f005818e0024003005800a013800201497c61829815014c60e18098e9013c04e002821a1838069013c016013800a4e980a64f6404f5bf8016000800a180804e083928e0b6800a180928e271886e1ac95a5013d4da005800a02994b1009d4520359321003c016110800e0f38016009404b005848a1f1932900fc4ee13a9dce0f49db900ecc12179815900dc016363806100cc0162a682de09b848a91680362d3828200c803a046803e177801606ca5f6325a17500fc0160b7826e1228b4e2a689de0a0403b00582de09b8302122403300582de09b848a00c80160b7826e1228b4e0c98a9a0a0803a225888e1e888de00088da00da45a03685de0868052183a286089862601e80be05580c6049807e105403b2d38a9a0a0826a23888de044402b00596020028436000401b005801a2408076005801a0c2803a690800200a827604e402b005802900ec01600689020c282a2690808219f8276000802217989ba) (ReplayFast.packedGroup 4 0x1a867e00280be000824e00189de01980320348da20048b4e028807a086850600895ee04b9451009c01e003806a19f800a02f80020938006277806600c80d236880120b1801619a8132015402311a9b92035802604b9425005c012003867e007802202f8b4e001800a01a80a2000824e277806600c837a03492da368801602d85a23a0807a086a09600b80ba01c80d60304023000800e00a801e003867e002803609b80023a08086041821a02e807200882d211a80e2037a1d23518d5602c4037000800e19f8012007800a00187b21f180ae1688e822d3826e05492da086807201b80ca67da67a00e402b0508041008c072035802d004c01e008802a003867e0dc80061ec87d20028096004804a0968c12000834636380f6017978d00ac01e0088006003800a2e38002277824e19f866a0dc804a0298bd2033806a1f3826e0878d922e5821a10081a218380a9008c00e007867e01d400f003800201191f619280d9003c00e007800a008803600a812a12982b2016402b007800e008800a0a78036007800e0008022011800a00fa0ba194824a6028c5e46d80ea03e802900fc01e003800a00f801900dc01e003866e008c00a014810602180be09f843d003c002))))) (q (ReplayFast.packedGroup 2 0x7800e01a866a19f800a009800607c801a0df82f60208cae023802a1688d526dd821a06e8c861838f6e20c966607481be57b402b00280e2000824a09480d6047402700480223c18012008812a007800e19f810e0024023007800e005866a19f80120b180be001813247d8026007800e) (ReplayFast.packedGroup 1 0x28012000801601a802204a824a00180e610d9305001c0160048002008812a092826e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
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
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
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
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z711:=zu 13 1 [15,5,29] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z713:=zu 13 1 [15,29,45] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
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
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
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
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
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
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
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
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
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
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2449:=zu 47 0 [45,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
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
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3059:=zu 59 0 [58,63,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3587:=zb 27 5 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3599:=zb 29 1 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3602:=zb 29 3 (by decide)
  have Z3606:=zb 30 0 (by decide)
  have Z3612:=zb 30 5 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3691:=zb 39 2 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3741:=zb 44 5 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3764:=zb 47 5 (by decide)
  have Z3765:=zb 48 0 (by decide)
  have Z3767:=zb 48 1 (by decide)
  have Z3793:=zb 51 0 (by decide)
  have Z3794:=zb 51 1 (by decide)
  have Z3799:=zb 51 4 (by decide)
  have Z3800:=zb 51 5 (by decide)
  have Z3810:=zb 53 0 (by decide)
  have Z3811:=zb 53 1 (by decide)
  have Z3813:=zb 53 2 (by decide)
  have Z3816:=zb 53 4 (by decide)
  have Z3817:=zb 53 5 (by decide)
  have Z3818:=zb 54 0 (by decide)
  have Z3820:=zb 54 1 (by decide)
  have Z3823:=m.conC 3 (by decide)
  have Z3825:=zb 54 5 (by decide)
  have Z3830:=m.conC 9 (by decide)
  have Z3845:=zb 57 2 (by decide)
  have Z3847:=zb 57 3 (by decide)
  have Z3848:=zb 57 4 (by decide)
  have Z3854:=m.conC 2 (by decide)
  have Z3861:=m.conC 8 (by decide)
  have Z3866:=m.conC 0 (by decide)
  have Z3868:=m.conC 1 (by decide)
  have Z3874:=zb 61 1 (by decide)
  have Z3875:=m.conC 7 (by decide)
  have Z3880:=zb 62 0 (by decide)
  have Z3881:=m.conC 6 (by decide)
  have Z3885:=zb 62 4 (by decide)
  have Z3886:=zb 62 5 (by decide)
  have Z3888:=zb 63 1 (by decide)
  have Z3988:=zp true [7,19] [32] 0 1 (by decide)
  have Z3994:=zp true [7,22] [16] 1 0 (by decide)
  have Z3996:=zp true [7,22] [32] 0 1 (by decide)
  have Z4006:=zp true [7,28] [16] 1 0 (by decide)
  have Z4008:=zp true [7,28] [32] 0 1 (by decide)
  have Z4040:=zp true [7,59] [32] 0 1 (by decide)
  have Z4042:=zp true [7,61] [16] 1 0 (by decide)
  have Z4044:=zp true [7,61] [32] 0 1 (by decide)
  intro h16 h23 h64 h78 h80 h84 h87 h90 h96 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u79 := (R u96 (R u80 (R u78 (zu 15 1 [14,13,31] (by decide)) 78) 80) 96)
  have u76 := (R u96 (R u80 (R u78 (zu 15 1 [13,11,31] (by decide)) 78) 80) 96)
  have u72 := (R u96 (R u80 (R u78 (zu 15 1 [13,7,31] (by decide)) 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 (zu 15 1 [13,31,47] (by decide)) 78) 80) 96)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28770 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zp true [7,62] [16] 1 0 (by decide)) u72 72),(zp false [23,51,54] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1122,(R (zp true [11,38,59] [] 0 0 (by decide)) u76 76),Z1122,Z1122⟩,⟨Z2020,(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),Z2020,Z2020⟩,⟨Z2840,(zp false [3,24,57] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(zp true [26,55] [32] 0 1 (by decide)),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1324,(R (zp true [14,41,62] [] 0 0 (by decide)) u79 79),Z1324,Z1324⟩,⟨bk43.1.2.2.2.1.1,(zp true [28,59,62] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk43.2.2.2.2.2.1,(zp false [5,23,57] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [7,21,28] [] 0 0 (by decide)) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1524,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u84 84) u126 126),Z1524,Z1524⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,29] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R u64 (R Z3290 u32 32) 64),(zp false [9,24,53] [] 0 0 (by decide)),(R u64 (R Z3290 u32 32) 64),(R u64 (R Z3290 u32 32) 64)⟩⟩,⟨⟨(R Z957 u23 23),(R (zp true [7,59,62] [] 0 0 (by decide)) u72 72),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1850,(R (R (R (zp true [22,25,62] [] 0 0 (by decide)) u23 23) u87 87) u90 90),Z1850,Z1850⟩,⟨Z2660,(zp false [23,51] [46] 0 1 (by decide)),Z2660,Z2660⟩,⟨Z3613,(zp false [18,20,30] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (R (zp true [14,19] [16] 1 0 (by decide)) u79 79) u84 84),(zp false [27,29,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1139,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u76 76) u126 126),Z1139,Z1139⟩,⟨Z2053,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),Z2053,Z2053⟩,⟨(R u64 Z2858 64),(zp false [3,30,57] [] 0 0 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z247,(zp true [38,59] [16] 1 0 (by decide)),Z247,Z247⟩,⟨Z1390,(R (R (R (zp true [19,22,26] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Z1390,Z1390⟩,⟨Z2242,(zp true [35,55,62] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3080,(zp false [5,30,53] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u23 23) u72 72) u87 87) u126 126),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R Z1594 u23 23) u32 32),(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),(R (R Z1594 u23 23) u32 32),(R (R Z1594 u23 23) u32 32)⟩,⟨bk113.1.2.1.1.1,(zp false [5,29] [46] 0 1 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3412,(zp false [17,18,39] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨Z996,(R (R (R (zp true [11,19,61] [] 0 0 (by decide)) u76 76) u84 84) u126 126),Z996,Z996⟩,⟨Z1881,(R (R (R (zp true [22,35,47] [] 0 0 (by decide)) u23 23) u87 87) u112 112),Z1881,Z1881⟩,⟨bk113.2.2.1.2.1,(zp false [3,5,20] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3719,(zp false [18,29,57] [] 0 0 (by decide)),Z3719,Z3719⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zp true [19,47] [16] 1 0 (by decide)) u84 84) u112 112),(zp false [29,51,54] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R (R Z1225 u23 23) u32 32),(R (R (R (zp true [14,22,26] [] 0 0 (by decide)) u23 23) u79 79) u87 87),(R (R Z1225 u23 23) u32 32),(R (R Z1225 u23 23) u32 32)⟩,⟨Z2069,(zp true [26,55,59] [] 0 0 (by decide)),Z2069,Z2069⟩,⟨(R Z2891 u128 128),(zp false [5,9,57] [] 0 0 (by decide)),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(zp true [59,62] [32] 0 1 (by decide)),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1422,(R (R (R (zp true [19,25,61] [] 0 0 (by decide)) u84 84) u90 90) u126 126),Z1422,Z1422⟩,⟨bk45.1.2.1.2.1,(zp true [38,41,62] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [6,20,57] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R (zp true [7,28,47] [] 0 0 (by decide)) u72 72) u112 112),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R (R u96 Z1673 96) u128 128),(R (zp true [21,28,47] [] 0 0 (by decide)) u112 112),(R (R u96 Z1673 96) u128 128),(R (R u96 Z1673 96) u128 128)⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,23] [46] 0 1 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3491,(zp false [17,23,29] [] 0 0 (by decide)),Z3491,Z3491⟩⟩,⟨⟨(R Z1064 u23 23),(R (R (R (zp true [11,22,55] [] 0 0 (by decide)) u23 23) u76 76) u87 87),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1939,(R (R (zp true [22,41,55] [] 0 0 (by decide)) u23 23) u87 87),Z1939,Z1939⟩,⟨Z2756,(zp false [3,9,39] [] 0 0 (by decide)),Z2756,Z2756⟩,⟨Z3810,(zp false [20,27,53] [] 0 0 (by decide)),Z3810,Z3810⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (zp true [22,38] [32] 0 1 (by decide)) u23 23) u87 87),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1308,(R (zp true [14,26,55] [] 0 0 (by decide)) u79 79),Z1308,Z1308⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [28,38,47] [] 0 0 (by decide)) u112 112),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2962,(zp false [5,20,23] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R Z379 u16 16),(R (R (zp true [7,14,28] [] 0 0 (by decide)) u72 72) u79 79),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1493,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),Z1493,Z1493⟩,⟨bk45.2.2.1.1.2.1,(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3252,(zp false [9,17,24] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,37,62] [] 0 0 (by decide)) u72 72),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1775,(zp true [21,41,62] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk49.2.1.1.1.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3553,(zp false [17,29,30] [] 0 0 (by decide)),Z3553,Z3553⟩⟩,⟨⟨Z1100,(R (zp true [11,26,62] [] 0 0 (by decide)) u76 76),Z1100,Z1100⟩,⟨Z1984,(R (zp true [25,28,37] [] 0 0 (by decide)) u90 90),Z1984,Z1984⟩,⟨Z2808,(zp false [3,18,51] [] 0 0 (by decide)),Z2808,Z2808⟩,⟨Z3868,(zp false [23,24,53] [] 0 0 (by decide)),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (zp true [11,21] [32] 0 1 (by decide)) u76 76),(zp false [24,27,39] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z1126,(R (zp true [11,41,55] [] 0 0 (by decide)) u76 76),Z1126,Z1126⟩,⟨Z2032,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u112 112),Z2032,Z2032⟩,⟨Z2844,(zp false [3,27,51] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨Z194,(zp true [28,37] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1330,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u79 79) u112 112),Z1330,Z1330⟩,⟨bk107.1.2.2.2.2.1,(zp true [35,37,55] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk107.2.2.2.1.2.1,(zp false [5,27,29] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u72 72) u126 126),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R (R Z1540 u14 14) u32 32),(R (R (zp true [21,22,26] [] 0 0 (by decide)) u23 23) u87 87),(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,39] [46] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3326,(zp false [9,27,57] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨(R Z962 u23 23),(R (R (zp true [11,14,28] [] 0 0 (by decide)) u76 76) u79 79),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1862,(R (R (zp true [22,26,55] [] 0 0 (by decide)) u23 23) u87 87),Z1862,Z1862⟩,⟨Z2668,(zp false [27,51] [40] 1 0 (by decide)),Z2668,Z2668⟩,⟨Z3635,(zp false [18,23,39] [] 0 0 (by decide)),Z3635,Z3635⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (R (zp true [14,47] [32] 0 1 (by decide)) u79 79) u112 112),(zp false [27,53,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z1143,(R (R (R (zp true [14,19,61] [] 0 0 (by decide)) u79 79) u84 84) u126 126),Z1143,Z1143⟩,⟨Z2057,(zp true [26,37,62] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2869,(zp false [3,39,54] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R Z272 u14 14),(zp true [41,62] [16] 1 0 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1397,(R (R (R (zp true [19,22,38] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Z1397,Z1397⟩,⟨bk43.2.1.2.1.1,(zp true [37,38,55] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3093,(zp false [6,9,20] [] 0 0 (by decide)),Z3093,Z3093⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (R (zp true [7,25,47] [] 0 0 (by decide)) u72 72) u90 90) u112 112),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1611,(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),Z1611,Z1611⟩,⟨bk113.1.2.1.1.2.1,(zp false [6,29] [40] 1 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3432,(zp false [17,20,24] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨Z1000,(R (zp true [11,21,35] [] 0 0 (by decide)) u76 76),Z1000,Z1000⟩,⟨Z1885,(R (R (zp true [22,37,38] [] 0 0 (by decide)) u23 23) u87 87),Z1885,Z1885⟩,⟨bk113.2.2.2.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3758,(zp false [20,23,29] [] 0 0 (by decide)),Z3758,Z3758⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (zp true [19,61] [32] 0 1 (by decide)) u84 84) u126 126),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R (R (zp true [14,22,61] [] 0 0 (by decide)) u23 23) u79 79) u87 87) u126 126),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z2081,(zp true [26,59,62] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨bk49.2.2.2.1.1,(zp false [5,17,24] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R (R (R (zp true [7,11,22] [] 0 0 (by decide)) u23 23) u72 72) u76 76) u87 87),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1433,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u84 84) u126 126),Z1433,Z1433⟩,⟨bk109.1.2.2.2.1,(R (zp true [38,55,61] [] 0 0 (by decide)) u126 126),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [6,24,29] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z717 78),(R (zp true [7,28,62] [] 0 0 (by decide)) u72 72),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [21,35,37] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,27] [46] 0 1 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3498,(zp false [17,23,53] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨Z1076,(R (R (zp true [11,25,26] [] 0 0 (by decide)) u76 76) u90 90),Z1076,Z1076⟩,⟨Z1956,(R (R (R (zp true [22,47,59] [] 0 0 (by decide)) u23 23) u87 87) u112 112),Z1956,Z1956⟩,⟨Z2764,(zp false [3,17,23] [] 0 0 (by decide)),Z2764,Z2764⟩,⟨Z3817,(zp false [20,29,51] [] 0 0 (by decide)),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z141,(R (R (zp true [22,55] [32] 0 1 (by decide)) u23 23) u87 87),Z141,Z141⟩,⟨Z1312,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u79 79) u112 112),Z1312,Z1312⟩,⟨Z2178,(R (zp true [28,41,47] [] 0 0 (by decide)) u112 112),Z2178,Z2178⟩,⟨Z2972,(zp false [5,20,30] [] 0 0 (by decide)),Z2972,Z2972⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [7,19,35] [] 0 0 (by decide)) u72 72) u84 84),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1498,(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),Z1498,Z1498⟩,⟨bk45.2.1.2.2.2.1,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u112 112) u126 126),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R Z3262 u128 128),(zp false [9,17,57] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z894,(R (zp true [7,38,62] [] 0 0 (by decide)) u72 72),Z894,Z894⟩,⟨Z1781,(R (zp true [21,47,62] [] 0 0 (by decide)) u112 112),Z1781,Z1781⟩,⟨bk113.2.1.2.1.1,(zp false [20,29] [40] 1 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3574,(zp false [17,29,53] [] 0 0 (by decide)),Z3574,Z3574⟩⟩,⟨⟨Z1104,(R (zp true [11,28,55] [] 0 0 (by decide)) u76 76),Z1104,Z1104⟩,⟨Z1989,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),Z1989,Z1989⟩,⟨(R Z2812 u23 23),(zp false [3,20,30] [] 0 0 (by decide)),(R Z2812 u23 23),(R Z2812 u23 23)⟩,⟨Z3881,(zp false [23,27,51] [] 0 0 (by decide)),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),(zp false [24,29,57] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1131,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u76 76) u112 112),Z1131,Z1131⟩,⟨Z2044,(R (R (zp true [25,55,61] [] 0 0 (by decide)) u90 90) u126 126),Z2044,Z2044⟩,⟨(R u64 Z2848 64),(zp false [3,29,33] [] 0 0 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [28,62] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1365,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u79 79) u126 126),Z1365,Z1365⟩,⟨bk107.1.2.2.2.1.1,(zp true [35,38,55] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [5,27,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R (R (zp true [7,22,28] [] 0 0 (by decide)) u23 23) u72 72) u87 87),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u96 (R u78 Z1548 78) 96),(R (R (zp true [21,22,41] [] 0 0 (by decide)) u23 23) u87 87),(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,17] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3359,(zp false [9,29,51] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨(R Z986 u84 84),(R (R (R (zp true [11,14,61] [] 0 0 (by decide)) u76 76) u79 79) u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1870,(R (R (zp true [22,28,38] [] 0 0 (by decide)) u23 23) u87 87),Z1870,Z1870⟩,⟨(R Z2677 u84 84),(zp false [29,51] [40] 1 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3654,(zp false [18,27,51] [] 0 0 (by decide)),Z3654,Z3654⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (R (zp true [14,61] [32] 0 1 (by decide)) u79 79) u126 126),(zp false [29,33,51] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1147,(R (zp true [14,21,35] [] 0 0 (by decide)) u79 79),Z1147,Z1147⟩,⟨Z2061,(zp true [26,38,62] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2876,(zp false [5,6,29] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨(R u78 Z290 78),(R (R (zp true [47,61] [16] 1 0 (by decide)) u112 112) u126 126),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1409,(R (R (R (zp true [19,22,59] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Z1409,Z1409⟩,⟨bk43.2.1.1.2.2.1,(zp true [37,55,59] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R Z3100 u128 128),(zp false [6,17,29] [] 0 0 (by decide)),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u78 Z702 78),(R (R (zp true [7,25,62] [] 0 0 (by decide)) u72 72) u90 90),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u96 (R u80 Z1654 80) 96),(zp true [21,26,41] [] 0 0 (by decide)),(R u96 (R u80 Z1654 80) 96),(R u96 (R u80 Z1654 80) 96)⟩,⟨bk49.1.2.1.2.2.2,(zp false [9,20] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3460,(zp false [17,20,33] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨Z1004,(R (zp true [11,21,55] [] 0 0 (by decide)) u76 76),Z1004,Z1004⟩,⟨Z1889,(R (R (R (zp true [22,37,61] [] 0 0 (by decide)) u23 23) u87 87) u126 126),Z1889,Z1889⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,6,23] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3763,(zp false [20,23,57] [] 0 0 (by decide)),Z3763,Z3763⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1278,(R (R (zp true [14,25,37] [] 0 0 (by decide)) u79 79) u90 90),Z1278,Z1278⟩,⟨(R Z2098 u72 72),(R (zp true [28,35,47] [] 0 0 (by decide)) u112 112),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨bk113.2.2.2.2.1.2,(zp false [5,17,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z359,(R (R (R (zp true [7,11,47] [] 0 0 (by decide)) u72 72) u76 76) u112 112),Z359,Z359⟩,⟨(R u96 Z1446 96),(R (zp true [19,28,55] [] 0 0 (by decide)) u84 84),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨bk109.1.2.1.2.2.2,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u64 Z3171 64),(zp false [6,29,33] [] 0 0 (by decide)),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [7,35,55] [] 0 0 (by decide)) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1755,(zp true [21,35,55] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,53] [40] 1 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3506,(zp false [17,24,53] [] 0 0 (by decide)),Z3506,Z3506⟩⟩,⟨⟨(R Z1091 u87 87),(R (R (zp true [11,25,59] [] 0 0 (by decide)) u76 76) u90 90),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1972,(R (R (R (zp true [22,55,61] [] 0 0 (by decide)) u23 23) u87 87) u126 126),Z1972,Z1972⟩,⟨Z2779,(zp false [3,17,51] [] 0 0 (by decide)),Z2779,Z2779⟩,⟨Z3825,(zp false [20,33,53] [] 0 0 (by decide)),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z161,(R (R (zp true [22,62] [16] 1 0 (by decide)) u23 23) u87 87),Z161,Z161⟩,⟨Z1316,(R (zp true [14,35,37] [] 0 0 (by decide)) u79 79),Z1316,Z1316⟩,⟨Z2201,(R (zp true [28,47,55] [] 0 0 (by decide)) u112 112),Z2201,Z2201⟩,⟨(R (R Z2994 u90 90) u126 126),(zp false [5,20,53] [] 0 0 (by decide)),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨Z455,(R (R (R (zp true [7,19,47] [] 0 0 (by decide)) u72 72) u84 84) u112 112),Z455,Z455⟩,⟨Z1507,(R (zp true [19,41,62] [] 0 0 (by decide)) u84 84),Z1507,Z1507⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp true [47,61,62] [] 0 0 (by decide)) u112 112) u126 126),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R u64 Z3267 64),(zp false [9,20,53] [] 0 0 (by decide)),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z907,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u72 72) u112 112),Z907,Z907⟩,⟨bk107.1.1.2.2.1.2,(R (R (R (zp true [22,25,26] [] 0 0 (by decide)) u23 23) u87 87) u90 90),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.1.1.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3587,(zp false [17,30,53] [] 0 0 (by decide)),Z3587,Z3587⟩⟩,⟨⟨Z1108,(R (zp true [11,35,38] [] 0 0 (by decide)) u76 76),Z1108,Z1108⟩,⟨Z1993,(R (zp true [25,37,55] [] 0 0 (by decide)) u90 90),Z1993,Z1993⟩,⟨Z2819,(zp false [3,23,27] [] 0 0 (by decide)),Z2819,Z2819⟩,⟨(R (R Z3988 u72 72) u84 84),(zp false [23,29,33] [] 0 0 (by decide)),(R (R Z3988 u72 72) u84 84),(R (R Z3988 u72 72) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (R (zp true [11,61] [16] 1 0 (by decide)) u76 76) u126 126),(zp false [27,29,33] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1135,(R (R (zp true [11,55,61] [] 0 0 (by decide)) u76 76) u126 126),Z1135,Z1135⟩,⟨Z2049,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),Z2049,Z2049⟩,⟨Z2853,(zp false [3,29,54] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [35,62] [16] 1 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1383,(R (R (zp true [19,21,25] [] 0 0 (by decide)) u84 84) u90 90),Z1383,Z1383⟩,⟨bk107.2.1.1.2.1.1,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u64 Z3063 64),(zp false [5,29,51] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R (zp true [7,22,41] [] 0 0 (by decide)) u23 23) u72 72) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1584,(R (R (R (zp true [21,22,61] [] 0 0 (by decide)) u23 23) u87 87) u126 126),Z1584,Z1584⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,23] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3380,(zp false [17,18,20] [] 0 0 (by decide)),Z3380,Z3380⟩⟩,⟨⟨Z992,(R (R (zp true [11,19,37] [] 0 0 (by decide)) u76 76) u84 84),Z992,Z992⟩,⟨Z1876,(R (R (R (zp true [22,28,61] [] 0 0 (by decide)) u23 23) u87 87) u126 126),Z1876,Z1876⟩,⟨Z2681,(zp false [29,54] [40] 1 0 (by decide)),Z2681,Z2681⟩,⟨Z3691,(zp false [18,29,39] [] 0 0 (by decide)),Z3691,Z3691⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (R (zp true [19,22] [32] 0 1 (by decide)) u23 23) u84 84) u87 87),(zp false [29,39,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1220,(R (zp true [14,21,55] [] 0 0 (by decide)) u79 79),Z1220,Z1220⟩,⟨Z2065,(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),Z2065,Z2065⟩,⟨Z2885,(zp false [5,9,24] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨Z300,(zp true [55,62] [32] 0 1 (by decide)),Z300,Z300⟩,⟨Z1415,(R (R (zp true [19,25,37] [] 0 0 (by decide)) u84 84) u90 90),Z1415,Z1415⟩,⟨bk107.2.1.1.2.2.2,(zp true [37,59,62] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R Z3104 u128 128),(zp false [6,20,29] [] 0 0 (by decide)),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R (zp true [7,26,61] [] 0 0 (by decide)) u72 72) u126 126),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u96 Z1662 96),(zp true [21,26,62] [] 0 0 (by decide)),(R u96 Z1662 96),(R u96 Z1662 96)⟩,⟨bk49.1.2.2.2.1,(zp false [17,18] [46] 0 1 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3465,(zp false [17,20,54] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨Z1008,(R (R (R (zp true [11,22,28] [] 0 0 (by decide)) u23 23) u76 76) u87 87),Z1008,Z1008⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [22,38,59] [] 0 0 (by decide)) u23 23) u87 87),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2749,(zp false [3,6,51] [] 0 0 (by decide)),Z2749,Z2749⟩,⟨Z3793,(zp false [20,27,29] [] 0 0 (by decide)),Z3793,Z3793⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zp true [22,26] [32] 0 1 (by decide)) u23 23) u87 87),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R Z1302 u90 90),(R (R (R (zp true [14,25,61] [] 0 0 (by decide)) u79 79) u90 90) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [28,37,55] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2953,(zp false [5,17,57] [] 0 0 (by decide)),Z2953,Z2953⟩⟩,⟨⟨Z366,(R (R (R (zp true [7,14,19] [] 0 0 (by decide)) u72 72) u79 79) u84 84),Z366,Z366⟩,⟨Z1468,(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),Z1468,Z1468⟩,⟨bk109.1.2.1.1.2,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3183,(zp false [6,29,54] [] 0 0 (by decide)),Z3183,Z3183⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [7,37,47] [] 0 0 (by decide)) u72 72) u112 112),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1770,(R (zp true [21,38,47] [] 0 0 (by decide)) u112 112),Z1770,Z1770⟩,⟨Z2574,(zp false [18,27] [46] 0 1 (by decide)),Z2574,Z2574⟩,⟨Z3545,(zp false [17,27,39] [] 0 0 (by decide)),Z3545,Z3545⟩⟩,⟨⟨Z1096,(R (zp true [11,26,35] [] 0 0 (by decide)) u76 76),Z1096,Z1096⟩,⟨Z1979,(R (R (R (zp true [22,61,62] [] 0 0 (by decide)) u23 23) u87 87) u126 126),Z1979,Z1979⟩,⟨(R Z2784 u126 126),(zp false [3,18,27] [] 0 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩,⟨Z3848,(zp false [20,53,57] [] 0 0 (by decide)),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z166,(R (R (zp true [25,61] [32] 0 1 (by decide)) u90 90) u126 126),Z166,Z166⟩,⟨Z1320,(R (zp true [14,37,62] [] 0 0 (by decide)) u79 79),Z1320,Z1320⟩,⟨Z2205,(zp true [28,55,59] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨(R (R Z2998 u90 90) u126 126),(zp false [5,23,27] [] 0 0 (by decide)),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨Z483,(R (R (zp true [7,19,62] [] 0 0 (by decide)) u72 72) u84 84),Z483,Z483⟩,⟨Z1515,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u84 84) u112 112),Z1515,Z1515⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R u64 Z3275 64),(zp false [9,23,53] [] 0 0 (by decide)),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R Z932 u84 84),(R (zp true [7,55,59] [] 0 0 (by decide)) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨bk107.1.2.1.1.1,(R (R (R (R (zp true [22,25,47] [] 0 0 (by decide)) u23 23) u87 87) u90 90) u112 112),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2650,(zp false [20,57] [40] 1 0 (by decide)),Z2650,Z2650⟩,⟨Z3601,(zp false [17,53,54] [] 0 0 (by decide)),Z3601,Z3601⟩⟩,⟨⟨Z1112,(R (R (zp true [11,37,47] [] 0 0 (by decide)) u76 76) u112 112),Z1112,Z1112⟩,⟨Z1997,(R (zp true [25,38,59] [] 0 0 (by decide)) u90 90),Z1997,Z1997⟩,⟨(R Z2836 u87 87),(zp false [3,23,51] [] 0 0 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩,⟨(R Z4008 u72 72),(zp false [23,29,54] [] 0 0 (by decide)),(R Z4008 u72 72),(R Z4008 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R (zp true [7,62] [32] 0 1 (by decide)) u72 72),(zp false [23,53,54] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z1123,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u76 76) u126 126),Z1123,Z1123⟩,⟨Z2021,(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),Z2021,Z2021⟩,⟨Z2841,(zp false [3,27,29] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(zp true [26,59] [32] 0 1 (by decide)),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1325,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u79 79) u112 112),Z1325,Z1325⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [5,24,27] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (zp true [7,21,35] [] 0 0 (by decide)) u72 72),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1526,(R (zp true [19,59,62] [] 0 0 (by decide)) u84 84),Z1526,Z1526⟩,⟨bk49.1.1.1.2.1,(zp false [3,29] [46] 0 1 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3318,(zp false [9,24,57] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨(R Z958 u23 23),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u72 72) u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1853,(R (R (zp true [22,26,28] [] 0 0 (by decide)) u23 23) u87 87),Z1853,Z1853⟩,⟨Z2662,(zp false [23,53] [40] 1 0 (by decide)),Z2662,Z2662⟩,⟨Z3620,(zp false [18,20,53] [] 0 0 (by decide)),Z3620,Z3620⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [14,21] [16] 1 0 (by decide)) u79 79),(zp false [27,29,57] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1140,(R (R (R (R (zp true [14,19,22] [] 0 0 (by decide)) u23 23) u79 79) u84 84) u87 87),Z1140,Z1140⟩,⟨Z2054,(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),Z2054,Z2054⟩,⟨Z2859,(zp false [3,33,39] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨Z263,(R (zp true [38,61] [16] 1 0 (by decide)) u126 126),Z263,Z263⟩,⟨Z1391,(R (R (R (zp true [19,22,28] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Z1391,Z1391⟩,⟨bk43.2.1.2.1.2.2,(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3082,(zp false [5,51,53] [] 0 0 (by decide)),Z3082,Z3082⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R (zp true [7,22,62] [] 0 0 (by decide)) u23 23) u72 72) u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u96 Z1599 96),(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,53] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3415,(zp false [17,18,51] [] 0 0 (by decide)),Z3415,Z3415⟩⟩,⟨⟨Z997,(R (R (zp true [11,19,62] [] 0 0 (by decide)) u76 76) u84 84),Z997,Z997⟩,⟨Z1882,(R (R (zp true [22,35,55] [] 0 0 (by decide)) u23 23) u87 87),Z1882,Z1882⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,5,27] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3735,(zp false [18,30,53] [] 0 0 (by decide)),Z3735,Z3735⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (R (zp true [19,47] [32] 0 1 (by decide)) u84 84) u112 112),(zp false [29,51,57] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨(R (R Z1226 u23 23) u32 32),(R (R (R (zp true [14,22,28] [] 0 0 (by decide)) u23 23) u79 79) u87 87),(R (R Z1226 u23 23) u32 32),(R (R Z1226 u23 23) u32 32)⟩,⟨Z2072,(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),Z2072,Z2072⟩,⟨(R Z2892 u128 128),(zp false [5,17,18] [] 0 0 (by decide)),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1423,(R (R (zp true [19,25,62] [] 0 0 (by decide)) u84 84) u90 90),Z1423,Z1423⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(zp false [6,23,29] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z714 78),(R (zp true [7,28,55] [] 0 0 (by decide)) u72 72),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [21,28,55] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,24] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3493,(zp false [17,23,30] [] 0 0 (by decide)),Z3493,Z3493⟩⟩,⟨⟨(R Z1065 u23 23),(R (R (R (zp true [11,22,59] [] 0 0 (by decide)) u23 23) u76 76) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1943,(R (R (R (zp true [22,41,61] [] 0 0 (by decide)) u23 23) u87 87) u126 126),Z1943,Z1943⟩,⟨Z2757,(zp false [3,9,53] [] 0 0 (by decide)),Z2757,Z2757⟩,⟨Z3811,(zp false [20,29,30] [] 0 0 (by decide)),Z3811,Z3811⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (R (zp true [22,47] [16] 1 0 (by decide)) u23 23) u87 87) u112 112),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1309,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u79 79) u126 126),Z1309,Z1309⟩,⟨Z2155,(zp true [28,38,55] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z2965,(zp false [5,20,24] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z406,(R (R (R (zp true [7,14,61] [] 0 0 (by decide)) u72 72) u79 79) u126 126),Z406,Z406⟩,⟨Z1495,(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),Z1495,Z1495⟩,⟨bk45.2.2.1.1.1,(zp true [41,59,62] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R Z3258 u128 128),(zp false [9,17,27] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,38,55] [] 0 0 (by decide)) u72 72),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1778,(R (zp true [21,47,55] [] 0 0 (by decide)) u112 112),Z1778,Z1778⟩,⟨bk113.2.1.2.1.2.2,(zp false [20,23] [46] 0 1 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3557,(zp false [17,29,33] [] 0 0 (by decide)),Z3557,Z3557⟩⟩,⟨⟨Z1101,(R (zp true [11,28,35] [] 0 0 (by decide)) u76 76),Z1101,Z1101⟩,⟨Z1985,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u90 90) u112 112),Z1985,Z1985⟩,⟨(R Z2809 u23 23),(zp false [3,18,53] [] 0 0 (by decide)),(R Z2809 u23 23),(R Z2809 u23 23)⟩,⟨Z3874,(zp false [23,24,57] [] 0 0 (by decide)),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R (R (zp true [11,22] [32] 0 1 (by decide)) u23 23) u76 76) u87 87),(zp false [24,27,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1127,(R (zp true [11,41,59] [] 0 0 (by decide)) u76 76),Z1127,Z1127⟩,⟨Z2038,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u112 112) u126 126),Z2038,Z2038⟩,⟨(R u64 Z2845 64),(zp false [3,27,53] [] 0 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [28,47] [32] 0 1 (by decide)) u112 112),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1360,(R (zp true [14,55,59] [] 0 0 (by decide)) u79 79),Z1360,Z1360⟩,⟨bk107.1.2.2.2.2.2,(zp true [35,37,59] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk107.2.2.2.1.1,(zp false [5,27,33] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,21,62] [] 0 0 (by decide)) u72 72),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1541 u32 32),(R (R (zp true [21,22,28] [] 0 0 (by decide)) u23 23) u87 87),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,39] [46] 0 1 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3328,(zp false [9,29,30] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R (R (zp true [11,14,47] [] 0 0 (by decide)) u76 76) u79 79) u112 112),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1863,(R (R (R (zp true [22,26,61] [] 0 0 (by decide)) u23 23) u87 87) u126 126),Z1863,Z1863⟩,⟨Z2671,(zp false [27,53] [46] 0 1 (by decide)),Z2671,Z2671⟩,⟨Z3637,(zp false [18,23,51] [] 0 0 (by decide)),Z3637,Z3637⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (zp true [14,55] [32] 0 1 (by decide)) u79 79),(zp false [29,30,53] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1144,(R (R (R (zp true [14,21,22] [] 0 0 (by decide)) u23 23) u79 79) u87 87),Z1144,Z1144⟩,⟨Z2058,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),Z2058,Z2058⟩,⟨Z2870,(zp false [3,39,57] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨(R Z273 u14 14),(zp true [41,62] [32] 0 1 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1400,(R (R (R (zp true [19,22,41] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Z1400,Z1400⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [37,38,61] [] 0 0 (by decide)) u126 126),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3094,(zp false [6,9,23] [] 0 0 (by decide)),Z3094,Z3094⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R (zp true [7,25,55] [] 0 0 (by decide)) u72 72) u90 90),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R (R Z1624 u79 79) u87 87),(R (zp true [21,25,59] [] 0 0 (by decide)) u90 90),(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,⟨bk113.1.1.1.1.1,(zp false [6,29] [46] 0 1 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3433,(zp false [17,20,27] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨Z1001,(R (zp true [11,21,38] [] 0 0 (by decide)) u76 76),Z1001,Z1001⟩,⟨Z1886,(R (R (zp true [22,37,41] [] 0 0 (by decide)) u23 23) u87 87),Z1886,Z1886⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,5,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3759,(zp false [20,23,39] [] 0 0 (by decide)),Z3759,Z3759⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [19,62] [16] 1 0 (by decide)) u84 84),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1254,(R (R (R (zp true [14,22,62] [] 0 0 (by decide)) u23 23) u79 79) u87 87),Z1254,Z1254⟩,⟨Z2087,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z2087,Z2087⟩,⟨bk113.2.2.2.2.1.1,(zp false [5,17,27] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z354,(R (R (zp true [7,11,28] [] 0 0 (by decide)) u72 72) u76 76),Z354,Z354⟩,⟨(R Z1434 u32 32),(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨bk109.2.1.1.1.1,(zp true [38,55,62] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨bk109.2.2.1.2.1,(zp false [6,27,29] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z722 78),(R (zp true [7,35,37] [] 0 0 (by decide)) u72 72),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1731,(zp true [21,35,38] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,29] [40] 1 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3500,(zp false [17,23,57] [] 0 0 (by decide)),Z3500,Z3500⟩⟩,⟨⟨Z1077,(R (R (zp true [11,25,35] [] 0 0 (by decide)) u76 76) u90 90),Z1077,Z1077⟩,⟨Z1959,(R (R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u23 23) u87 87) u112 112) u126 126),Z1959,Z1959⟩,⟨Z2772,(zp false [3,17,24] [] 0 0 (by decide)),Z2772,Z2772⟩,⟨Z3818,(zp false [20,29,53] [] 0 0 (by decide)),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z158,(R (R (zp true [22,59] [32] 0 1 (by decide)) u23 23) u87 87),Z158,Z158⟩,⟨Z1313,(R (zp true [14,28,59] [] 0 0 (by decide)) u79 79),Z1313,Z1313⟩,⟨Z2195,(zp true [28,41,55] [] 0 0 (by decide)),Z2195,Z2195⟩,⟨Z2975,(zp false [5,20,33] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u72 72) u84 84),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1499,(R (R (zp true [19,38,61] [] 0 0 (by decide)) u84 84) u126 126),Z1499,Z1499⟩,⟨bk109.2.1.2.2.1,(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3263,(zp false [9,18,29] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨Z904,(R (zp true [7,41,59] [] 0 0 (by decide)) u72 72),Z904,Z904⟩,⟨Z1782,(R (zp true [21,55,61] [] 0 0 (by decide)) u126 126),Z1782,Z1782⟩,⟨bk113.2.1.1.2.2.1,(zp false [20,29] [46] 0 1 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3575,(zp false [17,29,54] [] 0 0 (by decide)),Z3575,Z3575⟩⟩,⟨⟨Z1105,(R (zp true [11,28,59] [] 0 0 (by decide)) u76 76),Z1105,Z1105⟩,⟨Z1990,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),Z1990,Z1990⟩,⟨Z2815,(zp false [3,20,39] [] 0 0 (by decide)),Z2815,Z2815⟩,⟨Z3885,(zp false [23,27,53] [] 0 0 (by decide)),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (R (zp true [11,47] [32] 0 1 (by decide)) u76 76) u112 112),(zp false [24,30,39] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1132,(R (R (R (zp true [11,47,61] [] 0 0 (by decide)) u76 76) u112 112) u126 126),Z1132,Z1132⟩,⟨Z2046,(R (zp true [25,55,62] [] 0 0 (by decide)) u90 90),Z2046,Z2046⟩,⟨(R u64 Z2849 64),(zp false [3,29,39] [] 0 0 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1371,(R (zp true [14,59,62] [] 0 0 (by decide)) u79 79),Z1371,Z1371⟩,⟨bk107.1.2.2.1.2.1,(zp true [35,38,59] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3047,(zp false [5,29,30] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨Z579,(R (R (R (zp true [7,22,35] [] 0 0 (by decide)) u23 23) u72 72) u87 87),Z579,Z579⟩,⟨(R u78 Z1553 78),(R (R (R (zp true [21,22,47] [] 0 0 (by decide)) u23 23) u87 87) u112 112),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk113.1.1.1.2.2.2,(zp false [5,17] [46] 0 1 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3372,(zp false [9,29,53] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨(R Z988 u87 87),(R (R (zp true [11,14,62] [] 0 0 (by decide)) u76 76) u79 79),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1873,(R (R (R (zp true [22,28,47] [] 0 0 (by decide)) u23 23) u87 87) u112 112),Z1873,Z1873⟩,⟨(R Z2678 u84 84),(zp false [29,51] [46] 0 1 (by decide)),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3680,(zp false [18,27,53] [] 0 0 (by decide)),Z3680,Z3680⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (zp true [14,62] [16] 1 0 (by decide)) u79 79),(zp false [29,33,53] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z1201,(R (zp true [14,21,38] [] 0 0 (by decide)) u79 79),Z1201,Z1201⟩,⟨Z2062,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z2062,Z2062⟩,⟨Z2878,(zp false [5,9,17] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z291 78),(R (R (zp true [47,61] [32] 0 1 (by decide)) u112 112) u126 126),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1410,(R (R (R (R (zp true [19,22,61] [] 0 0 (by decide)) u23 23) u84 84) u87 87) u126 126),Z1410,Z1410⟩,⟨bk43.2.2.1.1.1,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R Z3101 u128 128),(zp false [6,17,53] [] 0 0 (by decide)),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u78 Z703 78),(R (zp true [7,26,28] [] 0 0 (by decide)) u72 72),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u96 Z1656 96),(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨bk49.1.2.2.1.1,(zp false [9,27] [46] 0 1 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3462,(zp false [17,20,39] [] 0 0 (by decide)),Z3462,Z3462⟩⟩,⟨⟨Z1005,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u76 76) u126 126),Z1005,Z1005⟩,⟨Z1890,(R (R (zp true [22,37,62] [] 0 0 (by decide)) u23 23) u87 87),Z1890,Z1890⟩,⟨Z2731,(zp false [3,6,27] [] 0 0 (by decide)),Z2731,Z2731⟩,⟨Z3764,(zp false [20,24,27] [] 0 0 (by decide)),Z3764,Z3764⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1279,(R (R (R (zp true [14,25,47] [] 0 0 (by decide)) u79 79) u90 90) u112 112),Z1279,Z1279⟩,⟨(R (R Z2099 u72 72) u112 112),(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨bk113.2.2.2.2.2.2,(zp false [5,17,51] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z360,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u72 72) u76 76),Z360,Z360⟩,⟨(R (R (R Z1463 u76 76) u84 84) u90 90),(R (R (zp true [19,28,61] [] 0 0 (by decide)) u84 84) u126 126),(R (R (R Z1463 u76 76) u84 84) u90 90),(R (R (R Z1463 u76 76) u84 84) u90 90)⟩,⟨bk109.1.2.2.1.1,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u64 Z3173 64),(zp false [6,29,39] [] 0 0 (by decide)),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [7,35,61] [] 0 0 (by decide)) u72 72) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1756,(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),Z1756,Z1756⟩,⟨bk113.2.1.1.1.1,(zp false [17,53] [46] 0 1 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3517,(zp false [17,24,57] [] 0 0 (by decide)),Z3517,Z3517⟩⟩,⟨⟨Z1093,(R (R (R (zp true [11,25,61] [] 0 0 (by decide)) u76 76) u90 90) u126 126),Z1093,Z1093⟩,⟨Z1973,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u23 23) u87 87),Z1973,Z1973⟩,⟨(R Z2781 u126 126),(zp false [3,17,53] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨Z3830,(zp false [20,39,53] [] 0 0 (by decide)),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z162,(R (R (zp true [22,62] [32] 0 1 (by decide)) u23 23) u87 87),Z162,Z162⟩,⟨Z1317,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u79 79) u126 126),Z1317,Z1317⟩,⟨Z2202,(R (zp true [28,47,59] [] 0 0 (by decide)) u112 112),Z2202,Z2202⟩,⟨(R (R Z2995 u90 90) u126 126),(zp false [5,20,54] [] 0 0 (by decide)),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨Z459,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u72 72) u84 84),Z459,Z459⟩,⟨Z1510,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u84 84) u112 112),Z1510,Z1510⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp true [55,59,61] [] 0 0 (by decide)) u126 126),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R u64 Z3269 64),(zp false [9,23,24] [] 0 0 (by decide)),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z908,(R (R (zp true [7,47,59] [] 0 0 (by decide)) u72 72) u112 112),Z908,Z908⟩,⟨bk107.1.1.2.2.1.1,(R (R (R (zp true [22,25,28] [] 0 0 (by decide)) u23 23) u87 87) u90 90),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2626,(zp false [20,51] [40] 1 0 (by decide)),Z2626,Z2626⟩,⟨Z3591,(zp false [17,39,53] [] 0 0 (by decide)),Z3591,Z3591⟩⟩,⟨⟨Z1109,(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),Z1109,Z1109⟩,⟨Z1994,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),Z1994,Z1994⟩,⟨Z2821,(zp false [3,23,29] [] 0 0 (by decide)),Z2821,Z2821⟩,⟨(R (R (R Z3994 u23 23) u72 72) u87 87),(zp false [23,29,39] [] 0 0 (by decide)),(R (R (R Z3994 u23 23) u72 72) u87 87),(R (R (R Z3994 u23 23) u72 72) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (R (zp true [11,61] [32] 0 1 (by decide)) u76 76) u126 126),(zp false [27,29,39] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1136,(R (zp true [11,55,62] [] 0 0 (by decide)) u76 76),Z1136,Z1136⟩,⟨Z2050,(zp true [26,28,35] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u64 Z2854 64),(zp false [3,29,57] [] 0 0 (by decide)),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [37,59] [16] 1 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1387,(R (zp true [19,21,28] [] 0 0 (by decide)) u84 84),Z1387,Z1387⟩,⟨bk107.1.2.1.2.2.2,(zp true [35,41,62] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 Z3065 64),(zp false [5,29,53] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R (R (zp true [7,22,47] [] 0 0 (by decide)) u23 23) u72 72) u87 87) u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1585,(R (R (zp true [21,22,62] [] 0 0 (by decide)) u23 23) u87 87),Z1585,Z1585⟩,⟨bk113.1.1.2.2.1,(zp false [5,23] [46] 0 1 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3382,(zp false [17,18,23] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨Z993,(R (R (zp true [11,19,41] [] 0 0 (by decide)) u76 76) u84 84),Z993,Z993⟩,⟨Z1877,(R (R (zp true [22,28,62] [] 0 0 (by decide)) u23 23) u87 87),Z1877,Z1877⟩,⟨bk49.2.2.1.1.2.2,(zp false [29,54] [46] 0 1 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3707,(zp false [18,29,51] [] 0 0 (by decide)),Z3707,Z3707⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (zp true [19,28] [16] 1 0 (by decide)) u84 84),(zp false [29,39,54] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨(R (R Z1222 u23 23) u32 32),(R (R (zp true [14,21,61] [] 0 0 (by decide)) u79 79) u126 126),(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,⟨Z2066,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),Z2066,Z2066⟩,⟨(R Z2887 u128 128),(zp false [5,9,27] [] 0 0 (by decide)),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z309,(R (zp true [59,61] [16] 1 0 (by decide)) u126 126),Z309,Z309⟩,⟨Z1416,(R (R (zp true [19,25,41] [] 0 0 (by decide)) u84 84) u90 90),Z1416,Z1416⟩,⟨bk45.1.2.2.2.1,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3105,(zp false [6,20,33] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (zp true [7,26,62] [] 0 0 (by decide)) u72 72),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u96 (R u80 Z1663 80) 96),(zp true [21,28,35] [] 0 0 (by decide)),(R u96 (R u80 Z1663 80) 96),(R u96 (R u80 Z1663 80) 96)⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3467,(zp false [17,20,57] [] 0 0 (by decide)),Z3467,Z3467⟩⟩,⟨⟨Z1009,(R (R (R (zp true [11,22,35] [] 0 0 (by decide)) u23 23) u76 76) u87 87),Z1009,Z1009⟩,⟨bk109.1.1.2.1.2,(R (R (R (zp true [22,38,61] [] 0 0 (by decide)) u23 23) u87 87) u126 126),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2750,(zp false [3,9,24] [] 0 0 (by decide)),Z2750,Z2750⟩,⟨Z3794,(zp false [20,27,30] [] 0 0 (by decide)),Z3794,Z3794⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [22,28] [16] 1 0 (by decide)) u23 23) u87 87),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1304 u90 90),(R (R (zp true [14,25,62] [] 0 0 (by decide)) u79 79) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [28,37,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2956,(zp false [5,18,20] [] 0 0 (by decide)),Z2956,Z2956⟩⟩,⟨⟨Z369,(R (R (zp true [7,14,21] [] 0 0 (by decide)) u72 72) u79 79),Z369,Z369⟩,⟨Z1471,(R (R (zp true [19,35,61] [] 0 0 (by decide)) u84 84) u126 126),Z1471,Z1471⟩,⟨bk109.2.1.2.1.1,(zp true [41,55,59] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3211,(zp false [6,29,57] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,37,55] [] 0 0 (by decide)) u72 72),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1771,(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),Z1771,Z1771⟩,⟨Z2575,(zp false [18,29] [40] 1 0 (by decide)),Z2575,Z2575⟩,⟨Z3546,(zp false [17,27,51] [] 0 0 (by decide)),Z3546,Z3546⟩⟩,⟨⟨Z1097,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u76 76) u112 112),Z1097,Z1097⟩,⟨Z1981,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u90 90) u112 112),Z1981,Z1981⟩,⟨(R Z2785 u126 126),(zp false [3,18,29] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨Z3854,(zp false [23,24,27] [] 0 0 (by decide)),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z167,(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),Z167,Z167⟩,⟨Z1321,(R (zp true [14,38,55] [] 0 0 (by decide)) u79 79),Z1321,Z1321⟩,⟨Z2206,(R (zp true [28,55,61] [] 0 0 (by decide)) u126 126),Z2206,Z2206⟩,⟨Z2999,(zp false [5,23,29] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R Z484 u14 14),(R (R (R (zp true [7,21,22] [] 0 0 (by decide)) u23 23) u72 72) u87 87),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1516,(R (zp true [19,55,59] [] 0 0 (by decide)) u84 84),Z1516,Z1516⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,17] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R u64 Z3276 64),(zp false [9,23,57] [] 0 0 (by decide)),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R (R (zp true [7,55,61] [] 0 0 (by decide)) u72 72) u126 126),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1833,(R (R (R (zp true [22,25,55] [] 0 0 (by decide)) u23 23) u87 87) u90 90),Z1833,Z1833⟩,⟨Z2651,(zp false [23,27] [46] 0 1 (by decide)),Z2651,Z2651⟩,⟨Z3602,(zp false [17,53,57] [] 0 0 (by decide)),Z3602,Z3602⟩⟩,⟨⟨Z1113,(R (zp true [11,37,55] [] 0 0 (by decide)) u76 76),Z1113,Z1113⟩,⟨Z2006,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u90 90) u126 126),Z2006,Z2006⟩,⟨(R Z2837 u87 87),(zp false [3,23,53] [] 0 0 (by decide)),(R Z2837 u87 87),(R Z2837 u87 87)⟩,⟨(R Z4040 u72 72),(zp false [23,29,57] [] 0 0 (by decide)),(R Z4040 u72 72),(R Z4040 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(R (R (zp true [11,19] [32] 0 1 (by decide)) u76 76) u84 84),(zp false [23,53,57] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨Z1124,(R (zp true [11,38,62] [] 0 0 (by decide)) u76 76),Z1124,Z1124⟩,⟨Z2025,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),Z2025,Z2025⟩,⟨(R u64 Z2842 64),(zp false [3,27,30] [] 0 0 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1326,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u79 79) u112 112),Z1326,Z1326⟩,⟨bk43.2.1.1.2.1.2,(zp true [35,37,38] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk107.2.2.2.2.1.2,(zp false [5,24,53] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z512,(R (zp true [7,21,41] [] 0 0 (by decide)) u72 72),Z512,Z512⟩,⟨Z1528,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u84 84) u126 126),Z1528,Z1528⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,39] [40] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3320,(zp false [9,27,29] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨(R Z959 u23 23),(R (R (zp true [11,14,21] [] 0 0 (by decide)) u76 76) u79 79),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1856,(R (R (zp true [22,26,38] [] 0 0 (by decide)) u23 23) u87 87),Z1856,Z1856⟩,⟨Z2665,(zp false [23,53] [46] 0 1 (by decide)),Z2665,Z2665⟩,⟨Z3632,(zp false [18,23,27] [] 0 0 (by decide)),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zp true [14,21] [32] 0 1 (by decide)) u79 79),(zp false [27,33,53] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1141,(R (R (R (zp true [14,19,25] [] 0 0 (by decide)) u79 79) u84 84) u90 90),Z1141,Z1141⟩,⟨Z2055,(zp true [26,37,55] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨(R u64 Z2860 64),(zp false [3,39,51] [] 0 0 (by decide)),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z269 u14 14),(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1394,(R (R (R (zp true [19,22,35] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Z1394,Z1394⟩,⟨bk43.2.1.2.1.2.1,(zp true [35,59,62] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3087,(zp false [5,51,57] [] 0 0 (by decide)),Z3087,Z3087⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [7,25,28] [] 0 0 (by decide)) u72 72) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u96 Z1602 96),(R (zp true [21,25,38] [] 0 0 (by decide)) u90 90),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,53] [46] 0 1 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3417,(zp false [17,18,53] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨Z998,(R (zp true [11,21,26] [] 0 0 (by decide)) u76 76),Z998,Z998⟩,⟨Z1883,(R (R (R (zp true [22,35,61] [] 0 0 (by decide)) u23 23) u87 87) u126 126),Z1883,Z1883⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,5,29] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3741,(zp false [20,23,24] [] 0 0 (by decide)),Z3741,Z3741⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [19,59] [32] 0 1 (by decide)) u84 84),(zp false [29,53,54] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨(R Z1227 u32 32),(R (R (R (R (zp true [14,22,47] [] 0 0 (by decide)) u23 23) u79 79) u87 87) u112 112),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2076,(zp true [26,55,62] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨Z2893,(zp false [5,17,20] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1427,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u84 84) u112 112),Z1427,Z1427⟩,⟨(R u45 Z2312 45),(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨bk109.2.2.2.2.2.1,(zp false [6,23,33] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u78 Z715 78),(R (zp true [7,28,59] [] 0 0 (by decide)) u72 72),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.2.1.1,(zp false [17,24] [46] 0 1 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3495,(zp false [17,23,39] [] 0 0 (by decide)),Z3495,Z3495⟩⟩,⟨⟨Z1067,(R (R (R (R (zp true [11,22,61] [] 0 0 (by decide)) u23 23) u76 76) u87 87) u126 126),Z1067,Z1067⟩,⟨Z1950,(R (R (zp true [22,41,62] [] 0 0 (by decide)) u23 23) u87 87),Z1950,Z1950⟩,⟨Z2759,(zp false [3,17,18] [] 0 0 (by decide)),Z2759,Z2759⟩,⟨Z3813,(zp false [20,29,33] [] 0 0 (by decide)),Z3813,Z3813⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R (R (zp true [22,47] [32] 0 1 (by decide)) u23 23) u87 87) u112 112),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1310,(R (zp true [14,26,62] [] 0 0 (by decide)) u79 79),Z1310,Z1310⟩,⟨Z2175,(R (zp true [28,38,61] [] 0 0 (by decide)) u126 126),Z2175,Z2175⟩,⟨Z2968,(zp false [5,20,27] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(R (R (zp true [7,14,62] [] 0 0 (by decide)) u72 72) u79 79),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1496,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u84 84) u126 126),Z1496,Z1496⟩,⟨bk45.2.2.1.1.2.2,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨(R Z3260 u128 128),(zp false [9,17,29] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,38,59] [] 0 0 (by decide)) u72 72),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1779,(R (zp true [21,47,59] [] 0 0 (by decide)) u112 112),Z1779,Z1779⟩,⟨bk113.2.1.2.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3569,(zp false [17,29,39] [] 0 0 (by decide)),Z3569,Z3569⟩⟩,⟨⟨Z1102,(R (zp true [11,28,41] [] 0 0 (by decide)) u76 76),Z1102,Z1102⟩,⟨Z1986,(R (zp true [25,28,62] [] 0 0 (by decide)) u90 90),Z1986,Z1986⟩,⟨(R Z2810 u23 23),(zp false [3,20,27] [] 0 0 (by decide)),(R Z2810 u23 23),(R Z2810 u23 23)⟩,⟨Z3875,(zp false [23,27,29] [] 0 0 (by decide)),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zp true [11,28] [16] 1 0 (by decide)) u76 76),(zp false [24,27,57] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1128,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u76 76) u126 126),Z1128,Z1128⟩,⟨Z2041,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u90 90) u112 112),Z2041,Z2041⟩,⟨Z2846,(zp false [3,27,54] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1361,(R (R (zp true [14,55,61] [] 0 0 (by decide)) u79 79) u126 126),Z1361,Z1361⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk107.2.2.1.2.2.2,(zp false [5,27,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (R (R (zp true [7,22,25] [] 0 0 (by decide)) u23 23) u72 72) u87 87) u90 90),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R (R Z1545 u14 14) u32 32),(R (R (zp true [21,22,37] [] 0 0 (by decide)) u23 23) u87 87),(R (R Z1545 u14 14) u32 32),(R (R Z1545 u14 14) u32 32)⟩,⟨(R u49 Z2505 49),(zp false [3,51] [46] 0 1 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3339,(zp false [9,29,33] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R (zp true [11,14,55] [] 0 0 (by decide)) u76 76) u79 79),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1866,(R (R (zp true [22,26,62] [] 0 0 (by decide)) u23 23) u87 87),Z1866,Z1866⟩,⟨Z2675,(zp false [29,39] [40] 1 0 (by decide)),Z2675,Z2675⟩,⟨Z3639,(zp false [18,27,29] [] 0 0 (by decide)),Z3639,Z3639⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [14,59] [32] 0 1 (by decide)) u79 79),(zp false [29,30,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1145,(R (R (zp true [14,21,25] [] 0 0 (by decide)) u79 79) u90 90),Z1145,Z1145⟩,⟨Z2059,(zp true [26,38,55] [] 0 0 (by decide)),Z2059,Z2059⟩,⟨Z2872,(zp false [5,6,17] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R u78 Z281 78),(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1407,(R (R (R (R (zp true [19,22,47] [] 0 0 (by decide)) u23 23) u84 84) u87 87) u112 112),Z1407,Z1407⟩,⟨bk43.2.1.2.2.2.2,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3098,(zp false [6,9,29] [] 0 0 (by decide)),Z3098,Z3098⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R (R (zp true [7,25,59] [] 0 0 (by decide)) u72 72) u90 90),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u96 Z1652 96),(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2521 113),(zp false [9,17] [40] 1 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3434,(zp false [17,20,29] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨Z1002,(R (zp true [11,21,41] [] 0 0 (by decide)) u76 76),Z1002,Z1002⟩,⟨Z1887,(R (R (R (zp true [22,37,47] [] 0 0 (by decide)) u23 23) u87 87) u112 112),Z1887,Z1887⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,6,17] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3760,(zp false [20,23,51] [] 0 0 (by decide)),Z3760,Z3760⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (R (zp true [21,22] [16] 1 0 (by decide)) u23 23) u87 87),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1255,(R (R (zp true [14,25,26] [] 0 0 (by decide)) u79 79) u90 90),Z1255,Z1255⟩,⟨(R Z2096 u112 112),(zp true [28,35,38] [] 0 0 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨bk113.2.2.2.1.2.1,(zp false [5,17,29] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z356,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u72 72) u76 76),Z356,Z356⟩,⟨(R Z1435 u32 32),(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨bk109.1.2.2.1.2,(R (zp true [38,59,61] [] 0 0 (by decide)) u126 126),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R Z3153 u126 126),(zp false [6,27,39] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [7,35,38] [] 0 0 (by decide)) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1742,(zp true [21,35,41] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,29] [46] 0 1 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3501,(zp false [17,24,27] [] 0 0 (by decide)),Z3501,Z3501⟩⟩,⟨⟨(R Z1089 u87 87),(R (R (R (zp true [11,25,47] [] 0 0 (by decide)) u76 76) u90 90) u112 112),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1961,(R (R (R (zp true [22,47,62] [] 0 0 (by decide)) u23 23) u87 87) u112 112),Z1961,Z1961⟩,⟨Z2773,(zp false [3,17,29] [] 0 0 (by decide)),Z2773,Z2773⟩,⟨Z3820,(zp false [20,29,54] [] 0 0 (by decide)),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z159,(R (R (R (zp true [22,61] [16] 1 0 (by decide)) u23 23) u87 87) u126 126),Z159,Z159⟩,⟨Z1314,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u79 79) u126 126),Z1314,Z1314⟩,⟨Z2197,(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),Z2197,Z2197⟩,⟨Z2986,(zp false [5,20,39] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [7,19,38] [] 0 0 (by decide)) u72 72) u84 84),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1503,(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),Z1503,Z1503⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R (zp true [47,59,61] [] 0 0 (by decide)) u112 112) u126 126),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u64 Z3265 64),(zp false [9,20,23] [] 0 0 (by decide)),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z905,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u72 72) u126 126),Z905,Z905⟩,⟨bk43.1.1.2.1.2.2,(zp true [21,55,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3578,(zp false [17,29,57] [] 0 0 (by decide)),Z3578,Z3578⟩⟩,⟨⟨Z1106,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u76 76) u126 126),Z1106,Z1106⟩,⟨Z1991,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),Z1991,Z1991⟩,⟨Z2816,(zp false [3,20,53] [] 0 0 (by decide)),Z2816,Z2816⟩,⟨Z3886,(zp false [23,27,57] [] 0 0 (by decide)),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [11,55] [32] 0 1 (by decide)) u76 76),(zp false [24,53,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1133,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u76 76) u112 112),Z1133,Z1133⟩,⟨Z2047,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u90 90) u126 126),Z2047,Z2047⟩,⟨Z2850,(zp false [3,29,51] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [35,61] [16] 1 0 (by decide)) u126 126),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1381,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u79 79) u126 126),Z1381,Z1381⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3052,(zp false [5,29,33] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R (zp true [7,22,37] [] 0 0 (by decide)) u23 23) u72 72) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u96 (R u78 Z1559 78) 96),(R (R (zp true [21,22,55] [] 0 0 (by decide)) u23 23) u87 87),(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,20] [40] 1 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3375,(zp false [9,29,57] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨Z990,(R (R (R (R (zp true [11,19,22] [] 0 0 (by decide)) u23 23) u76 76) u84 84) u87 87),Z990,Z990⟩,⟨Z1874,(R (R (zp true [22,28,55] [] 0 0 (by decide)) u23 23) u87 87),Z1874,Z1874⟩,⟨(R Z2679 u84 84),(zp false [29,53] [40] 1 0 (by decide)),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3683,(zp false [18,29,30] [] 0 0 (by decide)),Z3683,Z3683⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [14,62] [32] 0 1 (by decide)) u79 79),(zp false [29,33,54] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1213,(R (zp true [14,21,41] [] 0 0 (by decide)) u79 79),Z1213,Z1213⟩,⟨Z2063,(zp true [26,41,55] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨Z2879,(zp false [5,9,20] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z293 78),(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1411,(R (R (R (zp true [19,22,62] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Z1411,Z1411⟩,⟨bk107.2.1.2.1.2.1,(zp true [37,55,62] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3102,(zp false [6,18,29] [] 0 0 (by decide)),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z705 78),(R (R (zp true [7,26,47] [] 0 0 (by decide)) u72 72) u112 112),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u96 (R u80 Z1657 80) 96),(zp true [21,26,55] [] 0 0 (by decide)),(R u96 (R u80 Z1657 80) 96),(R u96 (R u80 Z1657 80) 96)⟩,⟨bk49.1.2.1.2.2.1,(zp false [9,29] [46] 0 1 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3463,(zp false [17,20,51] [] 0 0 (by decide)),Z3463,Z3463⟩⟩,⟨⟨Z1006,(R (zp true [11,21,62] [] 0 0 (by decide)) u76 76),Z1006,Z1006⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [22,38,41] [] 0 0 (by decide)) u23 23) u87 87),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2734,(zp false [3,6,29] [] 0 0 (by decide)),Z2734,Z2734⟩,⟨Z3765,(zp false [20,24,30] [] 0 0 (by decide)),Z3765,Z3765⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (R (R (zp true [22,25] [16] 1 0 (by decide)) u23 23) u87 87) u90 90),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1293,(R (R (zp true [14,25,55] [] 0 0 (by decide)) u79 79) u90 90),Z1293,Z1293⟩,⟨(R (R Z2100 u72 72) u112 112),(zp true [28,35,62] [] 0 0 (by decide)),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2942,(zp false [5,17,53] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z363,(R (R (R (zp true [7,11,61] [] 0 0 (by decide)) u72 72) u76 76) u126 126),Z363,Z363⟩,⟨Z1466,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1466,Z1466⟩,⟨bk109.1.2.1.2.2.1,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u64 Z3174 64),(zp false [6,29,51] [] 0 0 (by decide)),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z750,(R (zp true [7,35,62] [] 0 0 (by decide)) u72 72),Z750,Z750⟩,⟨Z1768,(R (zp true [21,37,47] [] 0 0 (by decide)) u112 112),Z1768,Z1768⟩,⟨bk113.1.2.2.2.2.2,(zp false [18,20] [40] 1 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3519,(zp false [17,27,29] [] 0 0 (by decide)),Z3519,Z3519⟩⟩,⟨⟨(R Z1094 u87 87),(R (R (zp true [11,25,62] [] 0 0 (by decide)) u76 76) u90 90),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1975,(R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u23 23) u87 87) u126 126),Z1975,Z1975⟩,⟨(R Z2782 u126 126),(zp false [3,17,57] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3845,(zp false [20,51,53] [] 0 0 (by decide)),Z3845,Z3845⟩⟩⟩,⟨⟨⟨Z164,(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),Z164,Z164⟩,⟨Z1318,(R (zp true [14,35,62] [] 0 0 (by decide)) u79 79),Z1318,Z1318⟩,⟨Z2203,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z2203,Z2203⟩,⟨(R Z2996 u90 90),(zp false [5,20,57] [] 0 0 (by decide)),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z475,(R (R (zp true [7,19,59] [] 0 0 (by decide)) u72 72) u84 84),Z475,Z475⟩,⟨Z1513,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u84 84) u112 112),Z1513,Z1513⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp true [55,59,62] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R u64 Z3270 64),(zp false [9,23,27] [] 0 0 (by decide)),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R (R (R (zp true [7,47,61] [] 0 0 (by decide)) u72 72) u112 112) u126 126),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨bk107.1.1.2.2.2.2,(R (R (R (zp true [22,25,37] [] 0 0 (by decide)) u23 23) u87 87) u90 90),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2628,(zp false [20,53] [40] 1 0 (by decide)),Z2628,Z2628⟩,⟨Z3598,(zp false [17,51,53] [] 0 0 (by decide)),Z3598,Z3598⟩⟩,⟨⟨Z1110,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u76 76) u126 126),Z1110,Z1110⟩,⟨Z1995,(R (zp true [25,37,62] [] 0 0 (by decide)) u90 90),Z1995,Z1995⟩,⟨Z2830,(zp false [3,23,30] [] 0 0 (by decide)),Z2830,Z2830⟩,⟨(R (R (R Z3996 u23 23) u72 72) u87 87),(zp false [23,29,51] [] 0 0 (by decide)),(R (R (R Z3996 u23 23) u72 72) u87 87),(R (R (R Z3996 u23 23) u72 72) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [11,62] [16] 1 0 (by decide)) u76 76),(zp false [27,29,51] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1137,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u76 76) u126 126),Z1137,Z1137⟩,⟨Z2051,(R (zp true [26,28,47] [] 0 0 (by decide)) u112 112),Z2051,Z2051⟩,⟨(R u64 Z2855 64),(zp false [3,30,39] [] 0 0 (by decide)),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [37,59] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1388,(R (zp true [19,21,55] [] 0 0 (by decide)) u84 84),Z1388,Z1388⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u112 112) u126 126),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3067,(zp false [5,29,54] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R (zp true [7,22,55] [] 0 0 (by decide)) u23 23) u72 72) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1588,(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),Z1588,Z1588⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,27] [46] 0 1 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3392,(zp false [17,18,27] [] 0 0 (by decide)),Z3392,Z3392⟩⟩,⟨⟨Z994,(R (R (R (zp true [11,19,47] [] 0 0 (by decide)) u76 76) u84 84) u112 112),Z994,Z994⟩,⟨Z1879,(R (R (zp true [22,35,37] [] 0 0 (by decide)) u23 23) u87 87),Z1879,Z1879⟩,⟨bk49.2.1.2.2.2.2,(zp false [51,57] [40] 1 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3708,(zp false [18,29,53] [] 0 0 (by decide)),Z3708,Z3708⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),(zp false [29,39,57] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨(R (R Z1223 u23 23) u32 32),(R (zp true [14,21,62] [] 0 0 (by decide)) u79 79),(R (R Z1223 u23 23) u32 32),(R (R Z1223 u23 23) u32 32)⟩,⟨Z2067,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z2067,Z2067⟩,⟨(R Z2888 u128 128),(zp false [5,9,29] [] 0 0 (by decide)),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z323 u23 23),(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1417,(R (R (R (zp true [19,25,47] [] 0 0 (by decide)) u84 84) u90 90) u112 112),Z1417,Z1417⟩,⟨bk45.1.2.2.1.2.2,(zp true [38,41,59] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk45.2.2.2.2.1.1,(zp false [6,20,39] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (zp true [7,28,35] [] 0 0 (by decide)) u72 72),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u96 (R u80 Z1665 80) 96),(zp true [21,28,38] [] 0 0 (by decide)),(R u96 (R u80 Z1665 80) 96),(R u96 (R u80 Z1665 80) 96)⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3488,(zp false [17,23,24] [] 0 0 (by decide)),Z3488,Z3488⟩⟩,⟨⟨Z1042,(R (R (R (zp true [11,22,38] [] 0 0 (by decide)) u23 23) u76 76) u87 87),Z1042,Z1042⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [22,38,62] [] 0 0 (by decide)) u23 23) u87 87),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2754,(zp false [3,9,29] [] 0 0 (by decide)),Z2754,Z2754⟩,⟨Z3799,(zp false [20,27,33] [] 0 0 (by decide)),Z3799,Z3799⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (zp true [22,28] [32] 0 1 (by decide)) u23 23) u87 87),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z1305 u90 90),(R (zp true [14,26,28] [] 0 0 (by decide)) u79 79),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2958,(zp false [5,18,27] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨Z372,(R (R (R (R (zp true [7,14,22] [] 0 0 (by decide)) u23 23) u72 72) u79 79) u87 87),Z372,Z372⟩,⟨Z1477,(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),Z1477,Z1477⟩,⟨(R u109 Z2328 109),(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3220 64),(zp false [9,17,20] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,37,59] [] 0 0 (by decide)) u72 72),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1772,(zp true [21,41,55] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk49.2.1.2.1.2.1,(zp false [18,29] [46] 0 1 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3547,(zp false [17,27,53] [] 0 0 (by decide)),Z3547,Z3547⟩⟩,⟨⟨Z1098,(R (zp true [11,26,55] [] 0 0 (by decide)) u76 76),Z1098,Z1098⟩,⟨Z1982,(R (zp true [25,26,55] [] 0 0 (by decide)) u90 90),Z1982,Z1982⟩,⟨(R Z2786 u126 126),(zp false [3,18,30] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩,⟨Z3861,(zp false [23,24,29] [] 0 0 (by decide)),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1322,(R (zp true [14,38,62] [] 0 0 (by decide)) u79 79),Z1322,Z1322⟩,⟨bk43.1.2.2.2.1.2,(zp true [28,55,62] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk43.2.2.2.2.1.2,(zp false [5,23,51] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z485 u14 14),(R (R (zp true [7,21,25] [] 0 0 (by decide)) u72 72) u90 90),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1517,(R (R (zp true [19,55,61] [] 0 0 (by decide)) u84 84) u126 126),Z1517,Z1517⟩,⟨(R u64 Z2449 64),(zp false [3,20] [40] 1 0 (by decide)),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u64 Z3278 64),(zp false [9,24,27] [] 0 0 (by decide)),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R Z934 u90 90),(R (zp true [7,55,62] [] 0 0 (by decide)) u72 72),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1837,(R (R (R (zp true [22,25,59] [] 0 0 (by decide)) u23 23) u87 87) u90 90),Z1837,Z1837⟩,⟨Z2652,(zp false [23,29] [40] 1 0 (by decide)),Z2652,Z2652⟩,⟨Z3606,(zp false [18,20,27] [] 0 0 (by decide)),Z3606,Z3606⟩⟩,⟨⟨Z1114,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u76 76) u126 126),Z1114,Z1114⟩,⟨Z2008,(R (zp true [25,38,62] [] 0 0 (by decide)) u90 90),Z2008,Z2008⟩,⟨(R Z2838 u87 87),(zp false [3,24,29] [] 0 0 (by decide)),(R Z2838 u87 87),(R Z2838 u87 87)⟩,⟨(R (R Z4042 u72 72) u126 126),(zp false [23,30,53] [] 0 0 (by decide)),(R (R Z4042 u72 72) u126 126),(R (R Z4042 u72 72) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (zp true [11,21] [16] 1 0 (by decide)) u76 76),(zp false [24,27,29] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1125,(R (R (zp true [11,41,47] [] 0 0 (by decide)) u76 76) u112 112),Z1125,Z1125⟩,⟨Z2029,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u90 90) u112 112),Z2029,Z2029⟩,⟨Z2843,(zp false [3,27,39] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(zp true [28,35] [16] 1 0 (by decide)),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1327,(R (R (R (zp true [14,47,61] [] 0 0 (by decide)) u79 79) u112 112) u126 126),Z1327,Z1327⟩,⟨(R u43 Z2225 43),(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk107.2.2.2.1.2.2,(zp false [5,24,57] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u72 72) u112 112),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1537,(R (R (R (zp true [21,22,25] [] 0 0 (by decide)) u23 23) u87 87) u90 90),Z1537,Z1537⟩,⟨bk49.1.1.1.1.1,(zp false [3,39] [40] 1 0 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,⟨Z3322,(zp false [9,27,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z960,(R (R (R (zp true [11,14,25] [] 0 0 (by decide)) u76 76) u79 79) u90 90),Z960,Z960⟩,⟨Z1859,(R (R (R (zp true [22,26,47] [] 0 0 (by decide)) u23 23) u87 87) u112 112),Z1859,Z1859⟩,⟨Z2666,(zp false [27,29] [40] 1 0 (by decide)),Z2666,Z2666⟩,⟨Z3633,(zp false [18,23,29] [] 0 0 (by decide)),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,(R (zp true [14,28] [32] 0 1 (by decide)) u79 79),(zp false [27,51,53] [] 0 0 (by decide)),Z35⟩,⟨Z1142,(R (R (R (zp true [14,19,47] [] 0 0 (by decide)) u79 79) u84 84) u112 112),Z1142,Z1142⟩,⟨Z2056,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z2056,Z2056⟩,⟨Z2867,(zp false [3,39,53] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨Z270,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z270,Z270⟩,⟨Z1395,(R (R (R (zp true [19,22,37] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Z1395,Z1395⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3092,(zp false [5,53,57] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [7,25,38] [] 0 0 (by decide)) u72 72) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u96 Z1605 96),(R (R (zp true [21,25,47] [] 0 0 (by decide)) u90 90) u112 112),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨bk113.1.2.1.1.2.2,(zp false [6,20] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3418,(zp false [17,20,23] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨Z999,(R (zp true [11,21,28] [] 0 0 (by decide)) u76 76),Z999,Z999⟩,⟨Z1884,(R (R (zp true [22,35,62] [] 0 0 (by decide)) u23 23) u87 87),Z1884,Z1884⟩,⟨bk113.2.2.1.1.1,(zp false [3,5,30] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3756,(zp false [20,23,27] [] 0 0 (by decide)),Z3756,Z3756⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (R (zp true [19,61] [16] 1 0 (by decide)) u84 84) u126 126),(zp false [29,53,57] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨(R u96 Z1242 96),(R (R (R (zp true [14,22,59] [] 0 0 (by decide)) u23 23) u79 79) u87 87),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2078,(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),Z2078,Z2078⟩,⟨bk49.2.2.2.1.2.2,(zp false [5,17,23] [] 0 0 (by decide)),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (zp true [7,11,21] [] 0 0 (by decide)) u72 72) u76 76),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1429,(R (zp true [19,26,55] [] 0 0 (by decide)) u84 84),Z1429,Z1429⟩,⟨bk109.1.2.2.2.2.1,(zp true [38,55,59] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨bk109.2.2.2.2.1,(zp false [6,23,57] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R u78 Z716 78),(R (R (zp true [7,28,61] [] 0 0 (by decide)) u72 72) u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [21,28,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,27] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3496,(zp false [17,23,51] [] 0 0 (by decide)),Z3496,Z3496⟩⟩,⟨⟨(R Z1068 u23 23),(R (R (R (zp true [11,22,62] [] 0 0 (by decide)) u23 23) u76 76) u87 87),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1955,(R (R (R (zp true [22,47,55] [] 0 0 (by decide)) u23 23) u87 87) u112 112),Z1955,Z1955⟩,⟨Z2763,(zp false [3,17,20] [] 0 0 (by decide)),Z2763,Z2763⟩,⟨Z3816,(zp false [20,29,39] [] 0 0 (by decide)),Z3816,Z3816⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (R (zp true [22,55] [16] 1 0 (by decide)) u23 23) u87 87),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1311,(R (zp true [14,28,37] [] 0 0 (by decide)) u79 79),Z1311,Z1311⟩,⟨Z2176,(zp true [28,38,62] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z2971,(zp false [5,20,29] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨bk1.2.2.2.2.2.2,(R (R (R (R (zp true [7,19,22] [] 0 0 (by decide)) u23 23) u72 72) u84 84) u87 87),bk1.2.2.2.2.2.2,bk1.2.2.2.2.2.2⟩,⟨Z1497,(R (zp true [19,37,62] [] 0 0 (by decide)) u84 84),Z1497,Z1497⟩,⟨bk45.2.1.2.2.1,(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R Z3261 u128 128),(zp false [9,17,53] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z883,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u72 72) u126 126),Z883,Z883⟩,⟨Z1780,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1780,Z1780⟩,⟨bk113.2.1.2.1.2.1,(zp false [20,27] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3572,(zp false [17,29,51] [] 0 0 (by decide)),Z3572,Z3572⟩⟩,⟨⟨Z1103,(R (R (zp true [11,28,47] [] 0 0 (by decide)) u76 76) u112 112),Z1103,Z1103⟩,⟨Z1988,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u90 90) u112 112),Z1988,Z1988⟩,⟨(R Z2811 u23 23),(zp false [3,20,29] [] 0 0 (by decide)),(R Z2811 u23 23),(R Z2811 u23 23)⟩,⟨Z3880,(zp false [23,27,39] [] 0 0 (by decide)),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zp true [11,28] [32] 0 1 (by decide)) u76 76),(zp false [24,29,30] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1130,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u76 76) u112 112),Z1130,Z1130⟩,⟨Z2043,(R (zp true [25,55,59] [] 0 0 (by decide)) u90 90),Z2043,Z2043⟩,⟨Z2847,(zp false [3,29,30] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1362,(R (zp true [14,55,62] [] 0 0 (by decide)) u79 79),Z1362,Z1362⟩,⟨bk107.2.1.1.1.1,(zp true [35,37,62] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [5,27,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (R (zp true [7,22,26] [] 0 0 (by decide)) u23 23) u72 72) u87 87),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u96 Z1547 96),(R (R (zp true [21,22,38] [] 0 0 (by decide)) u23 23) u87 87),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨bk113.1.1.1.2.1,(zp false [5,9] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3357,(zp false [9,29,39] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R (zp true [11,14,59] [] 0 0 (by decide)) u76 76) u79 79),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1869,(R (R (zp true [22,28,35] [] 0 0 (by decide)) u23 23) u87 87),Z1869,Z1869⟩,⟨(R Z2676 u84 84),(zp false [29,39] [46] 0 1 (by decide)),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3641,(zp false [18,27,39] [] 0 0 (by decide)),Z3641,Z3641⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (R (zp true [14,61] [16] 1 0 (by decide)) u79 79) u126 126),(zp false [29,33,39] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1146,(R (zp true [14,21,26] [] 0 0 (by decide)) u79 79),Z1146,Z1146⟩,⟨Z2060,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),Z2060,Z2060⟩,⟨Z2873,(zp false [5,6,20] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨(R u78 Z282 78),(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1408,(R (R (R (zp true [19,22,55] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Z1408,Z1408⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u112 112) u126 126),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R Z3099 u128 128),(zp false [6,17,20] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R (R (R (zp true [7,25,61] [] 0 0 (by decide)) u72 72) u90 90) u126 126),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u96 Z1653 96),(zp true [21,26,35] [] 0 0 (by decide)),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2522,(zp false [9,17] [46] 0 1 (by decide)),Z2522,Z2522⟩,⟨Z3439,(zp false [17,20,30] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨Z1003,(R (R (zp true [11,21,47] [] 0 0 (by decide)) u76 76) u112 112),Z1003,Z1003⟩,⟨Z1888,(R (R (zp true [22,37,55] [] 0 0 (by decide)) u23 23) u87 87),Z1888,Z1888⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,6,18] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3761,(zp false [20,23,53] [] 0 0 (by decide)),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z88,(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),Z88,Z88⟩,⟨Z1276,(R (R (zp true [14,25,35] [] 0 0 (by decide)) u79 79) u90 90),Z1276,Z1276⟩,⟨(R (R Z2097 u72 72) u112 112),(zp true [28,35,41] [] 0 0 (by decide)),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨bk113.2.2.2.2.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨Z357,(R (R (zp true [7,11,41] [] 0 0 (by decide)) u72 72) u76 76),Z357,Z357⟩,⟨Z1437,(R (R (zp true [19,28,47] [] 0 0 (by decide)) u84 84) u112 112),Z1437,Z1437⟩,⟨bk109.2.1.1.2.1,(zp true [38,59,62] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R u64 Z3169 64),(zp false [6,29,30] [] 0 0 (by decide)),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [7,35,41] [] 0 0 (by decide)) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1754,(R (zp true [21,35,47] [] 0 0 (by decide)) u112 112),Z1754,Z1754⟩,⟨bk113.1.2.2.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3505,(zp false [17,24,29] [] 0 0 (by decide)),Z3505,Z3505⟩⟩,⟨⟨(R Z1090 u87 87),(R (R (zp true [11,25,55] [] 0 0 (by decide)) u76 76) u90 90),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1962,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u23 23) u87 87),Z1962,Z1962⟩,⟨Z2776,(zp false [3,17,39] [] 0 0 (by decide)),Z2776,Z2776⟩,⟨Z3823,(zp false [20,29,57] [] 0 0 (by decide)),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z160,(R (R (R (zp true [22,61] [32] 0 1 (by decide)) u23 23) u87 87) u126 126),Z160,Z160⟩,⟨Z1315,(R (zp true [14,28,62] [] 0 0 (by decide)) u79 79),Z1315,Z1315⟩,⟨Z2200,(zp true [28,41,62] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨(R Z2993 u126 126),(zp false [5,20,51] [] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u72 72) u84 84),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1506,(R (R (zp true [19,41,61] [] 0 0 (by decide)) u84 84) u126 126),Z1506,Z1506⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u64 Z3266 64),(zp false [9,20,30] [] 0 0 (by decide)),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z906,(R (zp true [7,41,62] [] 0 0 (by decide)) u72 72),Z906,Z906⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [21,59,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3585,(zp false [17,30,51] [] 0 0 (by decide)),Z3585,Z3585⟩⟩,⟨⟨Z1107,(R (zp true [11,28,62] [] 0 0 (by decide)) u76 76),Z1107,Z1107⟩,⟨Z1992,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u90 90) u112 112),Z1992,Z1992⟩,⟨Z2818,(zp false [3,23,24] [] 0 0 (by decide)),Z2818,Z2818⟩,⟨Z3888,(zp false [23,29,30] [] 0 0 (by decide)),Z3888,Z3888⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zp true [11,59] [32] 0 1 (by decide)) u76 76),(zp false [27,29,30] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1134,(R (zp true [11,55,59] [] 0 0 (by decide)) u76 76),Z1134,Z1134⟩,⟨Z2048,(R (zp true [25,59,62] [] 0 0 (by decide)) u90 90),Z2048,Z2048⟩,⟨(R u64 Z2851 64),(zp false [3,29,53] [] 0 0 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1382,(R (R (R (zp true [19,21,22] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Z1382,Z1382⟩,⟨bk107.1.2.2.1.1,(zp true [35,38,62] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u64 Z3059 64),(zp false [5,29,39] [] 0 0 (by decide)),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R (zp true [7,22,38] [] 0 0 (by decide)) u23 23) u72 72) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1572,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u23 23) u87 87),Z1572,Z1572⟩,⟨bk113.1.1.1.1.2.1,(zp false [5,20] [46] 0 1 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3378,(zp false [9,53,57] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨Z991,(R (R (R (zp true [11,19,25] [] 0 0 (by decide)) u76 76) u84 84) u90 90),Z991,Z991⟩,⟨Z1875,(R (R (zp true [22,28,59] [] 0 0 (by decide)) u23 23) u87 87),Z1875,Z1875⟩,⟨(R Z2680 u84 84),(zp false [29,53] [46] 0 1 (by decide)),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3684,(zp false [18,29,33] [] 0 0 (by decide)),Z3684,Z3684⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (R (R (zp true [19,22] [16] 1 0 (by decide)) u23 23) u84 84) u87 87),(zp false [29,39,51] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1217,(R (R (zp true [14,21,47] [] 0 0 (by decide)) u79 79) u112 112),Z1217,Z1217⟩,⟨Z2064,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),Z2064,Z2064⟩,⟨Z2882,(zp false [5,9,23] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨(R Z296 u72 72),(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1413,(R (R (zp true [19,25,35] [] 0 0 (by decide)) u84 84) u90 90),Z1413,Z1413⟩,⟨bk107.2.1.2.2.1.1,(R (zp true [37,59,61] [] 0 0 (by decide)) u126 126),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R Z3103 u128 128),(zp false [6,20,27] [] 0 0 (by decide)),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (zp true [7,26,55] [] 0 0 (by decide)) u72 72),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u96 (R u80 Z1659 80) 96),(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),(R u96 (R u80 Z1659 80) 96),(R u96 (R u80 Z1659 80) 96)⟩,⟨bk49.1.2.1.2.1,(zp false [9,39] [46] 0 1 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3464,(zp false [17,20,53] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨Z1007,(R (R (R (R (zp true [11,22,25] [] 0 0 (by decide)) u23 23) u76 76) u87 87) u90 90),Z1007,Z1007⟩,⟨bk109.1.1.2.1.1,(R (R (R (zp true [22,38,47] [] 0 0 (by decide)) u23 23) u87 87) u112 112),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2748,(zp false [3,6,39] [] 0 0 (by decide)),Z2748,Z2748⟩,⟨Z3767,(zp false [20,24,53] [] 0 0 (by decide)),Z3767,Z3767⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (zp true [22,26] [16] 1 0 (by decide)) u23 23) u87 87),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z1301 u90 90),(R (R (zp true [14,25,59] [] 0 0 (by decide)) u79 79) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R (R Z2101 u72 72) u112 112),(zp true [28,37,38] [] 0 0 (by decide)),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z2946,(zp false [5,17,54] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z365,(R (R (zp true [7,11,62] [] 0 0 (by decide)) u72 72) u76 76),Z365,Z365⟩,⟨Z1467,(R (R (zp true [19,35,47] [] 0 0 (by decide)) u84 84) u112 112),Z1467,Z1467⟩,⟨bk109.1.2.1.2.1,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u112 112) u126 126),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3176,(zp false [6,29,53] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,37,38] [] 0 0 (by decide)) u72 72),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1769,(zp true [21,38,41] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.2.1.2.1,(zp false [18,23] [46] 0 1 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3521,(zp false [17,27,30] [] 0 0 (by decide)),Z3521,Z3521⟩⟩,⟨⟨Z1095,(R (zp true [11,26,28] [] 0 0 (by decide)) u76 76),Z1095,Z1095⟩,⟨Z1976,(R (R (zp true [22,59,62] [] 0 0 (by decide)) u23 23) u87 87),Z1976,Z1976⟩,⟨Z2783,(zp false [3,18,23] [] 0 0 (by decide)),Z2783,Z2783⟩,⟨Z3847,(zp false [20,53,54] [] 0 0 (by decide)),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z165,(R (R (zp true [25,47] [32] 0 1 (by decide)) u90 90) u112 112),Z165,Z165⟩,⟨Z1319,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u79 79) u126 126),Z1319,Z1319⟩,⟨Z2204,(R (zp true [28,47,62] [] 0 0 (by decide)) u112 112),Z2204,Z2204⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [5,23,24] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z480 u14 14),(R (R (R (zp true [7,19,61] [] 0 0 (by decide)) u72 72) u84 84) u126 126),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1514,(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u84 84) u112 112) u126 126),Z1514,Z1514⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R u64 Z3272 64),(zp false [9,23,29] [] 0 0 (by decide)),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (R (zp true [7,47,62] [] 0 0 (by decide)) u72 72) u112 112),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨bk107.1.1.2.2.2.1,(R (R (R (zp true [22,25,38] [] 0 0 (by decide)) u23 23) u87 87) u90 90),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2649,(zp false [20,54] [40] 1 0 (by decide)),Z2649,Z2649⟩,⟨Z3599,(zp false [17,51,57] [] 0 0 (by decide)),Z3599,Z3599⟩⟩,⟨⟨Z1111,(R (zp true [11,35,62] [] 0 0 (by decide)) u76 76),Z1111,Z1111⟩,⟨Z1996,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u90 90) u112 112),Z1996,Z1996⟩,⟨(R Z2835 u87 87),(zp false [3,23,39] [] 0 0 (by decide)),(R Z2835 u87 87),(R Z2835 u87 87)⟩,⟨(R Z4006 u72 72),(zp false [23,29,53] [] 0 0 (by decide)),(R Z4006 u72 72),(R Z4006 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [11,62] [32] 0 1 (by decide)) u76 76),(zp false [27,29,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1138,(R (zp true [11,59,62] [] 0 0 (by decide)) u76 76),Z1138,Z1138⟩,⟨Z2052,(zp true [26,28,55] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨(R u64 Z2857 64),(zp false [3,30,53] [] 0 0 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1389,(R (R (R (R (zp true [19,22,25] [] 0 0 (by decide)) u23 23) u84 84) u87 87) u90 90),Z1389,Z1389⟩,⟨(R u107 Z2241 107),(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3070 64),(zp false [5,29,57] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z618,(R (R (R (zp true [7,22,59] [] 0 0 (by decide)) u23 23) u72 72) u87 87),Z618,Z618⟩,⟨Z1591,(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),Z1591,Z1591⟩,⟨bk113.1.1.2.1.1,(zp false [5,29] [40] 1 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3399,(zp false [17,18,29] [] 0 0 (by decide)),Z3399,Z3399⟩⟩,⟨⟨Z995,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u76 76) u84 84),Z995,Z995⟩,⟨Z1880,(R (R (zp true [22,35,38] [] 0 0 (by decide)) u23 23) u87 87),Z1880,Z1880⟩,⟨bk49.2.2.1.2.1,(zp false [3,5,17] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3713,(zp false [18,29,54] [] 0 0 (by decide)),Z3713,Z3713⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [19,37] [32] 0 1 (by decide)) u84 84),(zp false [29,51,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨(R Z1224 u23 23),(R (R (R (R (zp true [14,22,25] [] 0 0 (by decide)) u23 23) u79 79) u87 87) u90 90),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2068,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z2068,Z2068⟩,⟨(R Z2890 u128 128),(zp false [5,9,53] [] 0 0 (by decide)),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(zp true [59,62] [16] 1 0 (by decide)),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1421,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u84 84) u90 90),Z1421,Z1421⟩,⟨bk45.1.2.2.1.1,(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨bk45.2.2.2.1.1,(zp false [6,20,53] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (zp true [7,28,37] [] 0 0 (by decide)) u72 72),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u96 (R u80 Z1668 80) 96),(zp true [21,28,41] [] 0 0 (by decide)),(R u96 (R u80 Z1668 80) 96),(R u96 (R u80 Z1668 80) 96)⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,23] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3489,(zp false [17,23,27] [] 0 0 (by decide)),Z3489,Z3489⟩⟩,⟨⟨(R Z1063 u23 23),(R (R (R (R (zp true [11,22,47] [] 0 0 (by decide)) u23 23) u76 76) u87 87) u112 112),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨bk109.1.1.2.2.2.1,(R (R (R (zp true [22,41,47] [] 0 0 (by decide)) u23 23) u87 87) u112 112),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2755,(zp false [3,9,30] [] 0 0 (by decide)),Z2755,Z2755⟩,⟨Z3800,(zp false [20,27,51] [] 0 0 (by decide)),Z3800,Z3800⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (R (zp true [22,38] [16] 1 0 (by decide)) u23 23) u87 87),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1306,(R (R (zp true [14,26,47] [] 0 0 (by decide)) u79 79) u112 112),Z1306,Z1306⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [28,37,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2959,(zp false [5,18,29] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R Z375 u16 16),(R (R (R (zp true [7,14,25] [] 0 0 (by decide)) u72 72) u79 79) u90 90),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1489,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z1489,Z1489⟩,⟨Z2329,(zp true [41,55,62] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3237,(zp false [9,17,23] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [7,37,61] [] 0 0 (by decide)) u72 72) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1774,(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),Z1774,Z1774⟩,⟨bk49.2.1.1.2.2.2,(zp false [18,51] [46] 0 1 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3551,(zp false [17,27,57] [] 0 0 (by decide)),Z3551,Z3551⟩⟩,⟨⟨Z1099,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u76 76) u126 126),Z1099,Z1099⟩,⟨Z1983,(R (zp true [25,28,35] [] 0 0 (by decide)) u90 90),Z1983,Z1983⟩,⟨Z2787,(zp false [3,18,39] [] 0 0 (by decide)),Z2787,Z2787⟩,⟨Z3866,(zp false [23,24,30] [] 0 0 (by decide)),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(zp true [26,55] [16] 1 0 (by decide)),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1323,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u79 79) u126 126),Z1323,Z1323⟩,⟨bk43.2.1.1.1.1,(R (zp true [28,59,61] [] 0 0 (by decide)) u126 126),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk43.2.2.2.1.2.1,(zp false [5,23,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [7,21,26] [] 0 0 (by decide)) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1519,(R (zp true [19,55,62] [] 0 0 (by decide)) u84 84),Z1519,Z1519⟩,⟨(R Z2457 u16 16),(zp false [3,23] [46] 0 1 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 Z3281 64),(zp false [9,24,29] [] 0 0 (by decide)),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z936,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u72 72) u126 126),Z936,Z936⟩,⟨Z1849,(R (R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u23 23) u87 87) u90 90) u126 126),Z1849,Z1849⟩,⟨Z2659,(zp false [23,29] [46] 0 1 (by decide)),Z2659,Z2659⟩,⟨Z3612,(zp false [18,20,29] [] 0 0 (by decide)),Z3612,Z3612⟩⟩,⟨⟨Z1115,(R (zp true [11,38,55] [] 0 0 (by decide)) u76 76),Z1115,Z1115⟩,⟨Z2018,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u90 90) u112 112),Z2018,Z2018⟩,⟨(R Z2839 u87 87),(zp false [3,24,39] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩,⟨(R (R Z4044 u72 72) u126 126),(zp false [23,51,53] [] 0 0 (by decide)),(R (R Z4044 u72 72) u126 126),(R (R Z4044 u72 72) u126 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
