import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s33569 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457359) (lf 1062977062656868408) (lf 155653)) (node (lf 123708011454617) (lf 8855446040869469945872) (lf 123708011454617) (lf 123708011454617)) (node (lf 99135754527527676485877768) (lf 138552291098702) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 78074720927756) (lf 15638241477) (lf 15638241477))) (node (node (lf 92918464454789) (lf 1008913528579162128) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104984289445) (lf 954862087652933662) (lf 128104984289445) (lf 128104984289445)) (node (lf 53331750412365) (lf 1004399483322499084) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368016167116) (lf 8560226075896518934540) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 44531361898509) (lf 1008913531129298998) (lf 44531361898509) (lf 44531361898509)) (node (lf 16174817457) (lf 138551351377960) (lf 16174817457) (lf 16174817457)) (node (lf 974937) (lf 1062972118612672548) (lf 974937) (lf 974937)) (node (lf 16443662549) (lf 1062942981286101034) (lf 16443662549) (lf 16443662549))) (node (node (lf 1677910035) (lf 1134990678644949008) (lf 1677910035) (lf 1677910035)) (node (lf 12953575607) (lf 900825490804768822) (lf 12953575607) (lf 12953575607)) (node (lf 2056347) (lf 6051162634893771505672) (lf 2056347) (lf 2056347)) (node (lf 9408965512754617893054) (lf 127554355527716) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 900818891721736216) (lf 1351717) (lf 1351717)) (node (lf 5302214667) (lf 1135023667752370248) (lf 5302214667) (lf 5302214667)) (node (lf 16577847527) (lf 1071944681640542220) (lf 16577847527) (lf 16577847527))) (node (node (lf 2885787659) (lf 1008913529116033048) (lf 2885787659) (lf 2885787659)) (node (lf 352293) (lf 1080966175754420254) (lf 352293) (lf 352293)) (node (lf 53331750363153) (lf 1004396184921784334) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718443) (lf 1071944681774759950) (lf 17114718443) (lf 17114718443))) (node (node (lf 88520417992841) (lf 16913031354) (lf 88520417992841) (lf 88520417992841)) (node (lf 102816619585683) (lf 1080963978207559734) (lf 102816619585683) (lf 102816619585683)) (node (lf 1827015) (lf 1044957720505810986) (lf 1827015) (lf 1827015)) (node (lf 2023655) (lf 1062957274937262148) (lf 2023655) (lf 2023655))) (node (node (lf 31337759285257) (lf 918833289694380048) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115691323553) (lf 1135023666544410678) (lf 106115691323553) (lf 106115691323553)) (node (lf 1040479) (lf 738678308946083848) (lf 1040479) (lf 1040479)) (node (lf 3424537) (lf 8707800042780114944038) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 15503532199) (lf 1080966175351767064) (lf 15503532199) (lf 15503532199)) (node (lf 130306155323595) (lf 1144052857642664014) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257865) (lf 8560036924712169029644) (lf 15638257865) (lf 15638257865))) (node (node (lf 5167521805) (lf 1080971123556745246) (lf 5167521805) (lf 5167521805)) (node (lf 16040468651) (lf 8265096195010743402526) (lf 16040468651) (lf 16040468651)) (node (lf 114912724066449) (lf 122606553661476) (lf 114912724066449) (lf 114912724066449)) (node (lf 13577312605488510992464) (lf 855771900063236116) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6493974569610265067656) (lf 954873085252239432) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1499191) (lf 131954281709680) (lf 1499191) (lf 1499191)) (node (lf 1777877) (lf 1071979318672736304) (lf 1777877) (lf 1777877)) (node (lf 8523833451) (lf 7674593222366639472676) (lf 8523833451) (lf 8523833451))) (node (node (lf 1269787) (lf 927843787484020752) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 138552156831820) (lf 117111747322053) (lf 117111747322053)) (node (lf 8302034753247350751392) (lf 747672308692598792) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3211559) (lf 8707718980185845383210) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 8265096191712208519192) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898132620) (lf 950356287525617672) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726059) (lf 7674638245168773726220) (lf 15906726059) (lf 15906726059))) (node (node (lf 113809185431691) (lf 13087752372) (lf 113809185431691) (lf 113809185431691)) (node (lf 855780697633505422) (lf 1144013272673927208) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1745107) (lf 129757338665068) (lf 1745107) (lf 1745107)) (node (lf 8892402629997261095088) (lf 936838893184614436) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5704458261) (lf 1008922877850550356) (lf 5704458261) (lf 5704458261)) (node (lf 105015911211163) (lf 138552693653588) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007643) (lf 1071972723750453328) (lf 1007643) (lf 1007643)) (node (lf 139105000063196) (lf 8707655926492527198244) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 10551960982613777367054) (lf 7822320286348798918672) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5302181895) (lf 918844288031883336) (lf 5302181895) (lf 5302181895)) (node (lf 1990891) (lf 9127264264) (lf 1990891) (lf 1990891)) (node (lf 3195205) (lf 8560172052492199690288) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 114362363281476) (lf 1138821)) (node (lf 1008911880453079192) (lf 6198817661073102192664) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128107132035269) (lf 1144030866470584404) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676901) (lf 8707529812508821061644) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261111941) (lf 1144021517400522768) (lf 110512261111941) (lf 110512261111941)) (node (lf 8560081976655523119240) (lf 864791194616905758) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62127843434569) (lf 950367282910494732) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135037413930598604) (lf 114358605185036) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 26939175837705) (lf 1144021519950659638) (lf 26939175837705) (lf 26939175837705)) (node (lf 132503030800529) (lf 7822320299542938452008) (lf 132503030800529) (lf 132503030800529)) (node (lf 974919) (lf 1004396186532397094) (lf 974919) (lf 974919)) (node (lf 16980549845) (lf 936845490254381104) (lf 16980549845) (lf 16980549845))) (node (node (lf 3691241495) (lf 7822131135164449013776) (lf 3691241495) (lf 3691241495)) (node (lf 17114341567) (lf 1008911881861857334) (lf 17114341567) (lf 17114341567)) (node (lf 794717) (lf 630578718380752904) (lf 794717) (lf 794717)) (node (lf 3326211) (lf 6494019617145101828134) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 138550545940504) (lf 125906229436549) (lf 125906229436549)) (node (lf 15772278987) (lf 8265069198701746569292) (lf 15772278987) (lf 15772278987)) (node (lf 15503777959) (lf 6493992581253686394892) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 878294296917508126) (lf 13624254603) (lf 13624254603)) (node (lf 7315218445) (lf 918839887703670814) (lf 7315218445) (lf 7315218445)) (node (lf 114912858317001) (lf 122605076414478) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718415) (lf 93468018163726) (lf 17114718415) (lf 17114718415))) (node (node (lf 114909770817679) (lf 112163273834572) (lf 114909770817679) (lf 114909770817679)) (node (lf 8929043885775664726162) (lf 112162669756492) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1630359) (lf 14966669354) (lf 1630359) (lf 1630359)) (node (lf 17114783975) (lf 1062963872007028816) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573028832560988168) (lf 1080962876280012816) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115624206496) (lf 1144052856032051254) (lf 106115624206496) (lf 106115624206496)) (node (lf 2089183) (lf 1044923083607834632) (lf 2089183) (lf 2089183)) (node (lf 3440925) (lf 129753513033766) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7231862348606289805445) (lf 3195253) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503646887) (lf 918839887301017624) (lf 15503646887) (lf 15503646887)) (node (lf 130305886871693) (lf 1135039061720694868) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638241481) (lf 765688906225369100) (lf 15638241481) (lf 15638241481))) (node (node (lf 79174300680324) (lf 138551552622622) (lf 79174300680324) (lf 79174300680324)) (node (lf 12819243151) (lf 8855446048566051340318) (lf 12819243151) (lf 12819243151)) (node (lf 132506252353737) (lf 116010289201200) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107241) (lf 10738630676) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7674638256168252850312) (lf 1144024269602144328) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 93696104703966975552176150) (lf 954873084245606472) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272217) (lf 1062965522482430002) (lf 15101272217) (lf 15101272217)) (node (lf 16980598971) (lf 6494019616045590200356) (lf 16980598971) (lf 16980598971))) (node (node (lf 10671579283) (lf 138550948528144) (lf 10671579283) (lf 10671579283)) (node (lf 117111478853765) (lf 138552291049550) (lf 117111478853765) (lf 117111478853765)) (node (lf 843877) (lf 7010528434717234380808) (lf 843877) (lf 843877)) (node (lf 3178801) (lf 8560226092389193351210) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40133852274697) (lf 878288798419763216) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833158153) (lf 1135039057694162968) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929465414) (lf 1062965519663857672) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846250155) (lf 9002803818478277361676) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671497359) (lf 13087801524) (lf 10671497359) (lf 10671497359)) (node (lf 1071961176731336846) (lf 8855256902879259574312) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1744981) (lf 1310803) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 765703206855852070) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108257235091) (lf 1144030866671910996) (lf 117108257235091) (lf 117108257235091)) (node (lf 855786745484361882) (lf 1144037462735044704) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810635) (lf 1062977069569114216) (lf 1810635) (lf 1810635)) (node (lf 69827243728959) (lf 1062939679261130788) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 8191210140627843104918) (lf 7600977371862391160848) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503843527) (lf 1080973874617516104) (lf 15503843527) (lf 15503843527)) (node (lf 1597603) (lf 8560226073697495678984) (lf 1597603) (lf 1597603)) (node (lf 3342661) (lf 8707800048277673082928) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 8707908152260916215888) (lf 1138823)) (node (lf 303139) (lf 7822131139562495524888) (lf 303139) (lf 303139)) (node (lf 8560262142083443769540) (lf 138554572800112) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074085041038983332) (lf 765699906978791436) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110512261243017) (lf 878301993096364056) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 1135007172259135518) (lf 1400875) (lf 1400875)) (node (lf 62127843434513) (lf 1062972117002059788) (lf 62127843434513) (lf 62127843434513)) (node (lf 13503521126143666995278) (lf 9003074034455920082956) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10035389073414974177288) (lf 112163273785420) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1378131176212152338) (lf 1135023665604886568) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 1777875) (lf 1044957720237375526) (lf 1777875) (lf 1777875)) (node (lf 16443416757) (lf 1062947379332612146) (lf 16443416757) (lf 16443416757))) (node (node (lf 12282175639) (lf 864783497095872528) (lf 12282175639) (lf 12282175639)) (node (lf 12819325087) (lf 1135017069474545718) (lf 12819325087) (lf 12819325087)) (node (lf 15101305045) (lf 8707493781512778776584) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 8560081975002093977638) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3228009) (lf 4630683653) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 7379517368183718068248) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928820162629) (lf 1135039061183823948) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282160193960349040680) (lf 7674584201973245181964) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624500363) (lf 107214867251230) (lf 13624500363) (lf 13624500363)) (node (lf 7315267597) (lf 1080969474289303582) (lf 7315267597) (lf 7315267597)) (node (lf 123709085573321) (lf 14966439950) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946257) (lf 107761669537806) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114908697043081) (lf 123158390112352) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322573477) (lf 131953879056496) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288981) (lf 1004407182319927344) (lf 6510288981) (lf 6510288981)) (node (lf 135256306680024) (lf 15570567272) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 88520954912905) (lf 864791193677381648) (lf 88520954912905) (lf 88520954912905)) (node (lf 1614019) (lf 116561118969940) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 6272631650169745866760) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408159) (lf 8560081977201117233194) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 31338833174565) (lf 1080969473886650392) (lf 31338833174565) (lf 31338833174565)) (node (lf 121510062301325) (lf 1144052859924365424) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175145129) (lf 8560054939110678544396) (lf 16175145129) (lf 16175145129))) (node (node (lf 112159649513604) (lf 105564391890984) (lf 112159649513604) (lf 112159649513604)) (node (lf 11476983951) (lf 819754099502661672) (lf 11476983951) (lf 11476983951)) (node (lf 8855446076609906966728) (lf 122608298491966) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192074417) (lf 96766955749396) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 82814444134824463330082835) (lf 1080976073842098252) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1107989974220161174) (lf 954875283268862028) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761931) (lf 1826872) (lf 761931) (lf 761931)) (node (lf 16846315707) (lf 7674611236765148987428) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 927847086018904080) (lf 12550627467) (lf 12550627467)) (node (lf 8412670172896167502018) (lf 138552693702740) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 93467615510536) (lf 1892581) (lf 1892581)) (node (lf 3309875) (lf 127554758180906) (lf 3309875) (lf 3309875)))) (node (node (node (lf 79791760605869319544422404) (lf 107214867136528) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728186064937) (lf 6715371534432717832222) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644899552838074382) (lf 1004380791624548364) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194637) (lf 9395699724) (lf 7584194637) (lf 7584194637))) (node (node (lf 13892706443) (lf 131954483036272) (lf 13892706443) (lf 13892706443)) (node (lf 7583703081) (lf 954865386858905640) (lf 7583703081) (lf 7583703081)) (node (lf 102762974726248130400632852) (lf 1004396186398179364) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 1071947981517602854) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136316053) (lf 138554572562544) (lf 117110136316053) (lf 117110136316053)) (node (lf 1126002723126591642) (lf 105565600006198) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827019) (lf 1099008065611399276) (lf 1827019) (lf 1827019)) (node (lf 14093884496544902398014) (lf 7674728330355460833316) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88521357598865) (lf 1135019265947697168) (lf 88521357598865) (lf 88521357598865)) (node (lf 1646665) (lf 954875284074168396) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 114358336749576) (lf 7047258181) (lf 7047258181)) (node (lf 3457353) (lf 9003074054247129382960) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 129757942218856) (lf 1204363)) (node (lf 1351843) (lf 7822176175558769311768) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443769480) (lf 8265060189303468556360) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040927463) (lf 882793497290637324) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379454317793297612932) (lf 918841536568459288) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1053944578863022218) (lf 918836589168787486) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62128917192781) (lf 116009215311886) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 8781316789903305113614) (lf 16175194343) (lf 16175194343))) (node (node (lf 79724190736521) (lf 123158390063200) (lf 79724190736521) (lf 79724190736521)) (node (lf 100617462112403) (lf 102266796671030) (lf 100617462112403) (lf 100617462112403)) (node (lf 1777815) (lf 1004399485335765034) (lf 1777815) (lf 1777815)) (node (lf 2023543) (lf 130852622024760) (lf 2023543) (lf 2023543))) (node (node (lf 12282224791) (lf 819754097892048912) (lf 12282224791) (lf 12282224791)) (node (lf 17114325175) (lf 8855364996966898057270) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 78074452492296) (lf 16980353237) (lf 16980353237)) (node (lf 3391763) (lf 11140530214) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 1135007171856482328) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344237589254090412032012) (lf 1135023668155023438) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282160193960214593576) (lf 90169349013516) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 106507) (lf 918841536971112478) (lf 106507) (lf 106507)) (node (lf 11068532859376584917004) (lf 1135019266887221278) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 123709085573265) (lf 1062965520469164052) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856716849) (lf 130851414065166) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 97317584773257) (lf 139650862964862) (lf 97317584773257) (lf 97317584773257)) (node (lf 134152566751396) (lf 112163072409676) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510288921) (lf 1044957720908464176) (lf 6510288921) (lf 6510288921)) (node (lf 16510681304) (lf 16375873652) (lf 16510681304) (lf 16510681304))) (node (node (lf 972865490711134356) (lf 1135007171319611408) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 46734412161093) (lf 139650863153278) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890961569) (lf 8560027915313891016712) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522847) (lf 96768432144426) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663433) (lf 1135017067461279768) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306960629901) (lf 122606285029384) (lf 130306960629901) (lf 130306960629901)) (node (lf 1925227) (lf 93467883945996) (lf 1925227) (lf 1925227))) (node (node (lf 43431850270727) (lf 1080971124227833896) (lf 43431850270727) (lf 43431850270727)) (node (lf 16040419471) (lf 927840490559750184) (lf 16040419471) (lf 16040419471)) (node (lf 8855446076609906933904) (lf 122609506451536) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057660081) (lf 130851816718356) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013756563) (lf 1008919579315667022) (lf 12013756563) (lf 12013756563)) (node (lf 31339772715033) (lf 1008919578309034062) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007699) (lf 1098994320709419076) (lf 1007699) (lf 1007699)) (node (lf 139104664527069) (lf 93469494558756) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1302559) (lf 138551351181328) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 1144037463137697888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 8560081958509419560968) (lf 1876131) (lf 1876131)) (node (lf 3178809) (lf 936845484885475376) (lf 3178809) (lf 3178809)))) (node (node (node (lf 92919001325703) (lf 918841536031588368) (lf 92919001325703) (lf 92919001325703)) (node (lf 92919941079177) (lf 1134999475677626398) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125265038) (lf 950349690724188172) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091621) (lf 7674728317161321299980) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7600770206283894702214) (lf 900827140072210486) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12953460905) (lf 927847087629516840) (lf 12953460905) (lf 12953460905)) (node (lf 9003002018649834406036) (lf 1004407181514620964) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 204517015437412) (lf 93469226237994) (lf 204517015437412) (lf 204517015437412))) (node (node (lf 954862087250813074) (lf 837753103238496272) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 106115691405495) (lf 1008908583326974006) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056403) (lf 16376291444) (lf 2056403) (lf 2056403)) (node (lf 1148555360443678942) (lf 8707800041680603316260) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 123705863954577) (lf 8265096187314162008080) (lf 123705863954577) (lf 123705863954577)) (node (lf 57729259970569) (lf 1144026468424073292) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 6051171644292049518604) (lf 7852564549) (lf 7852564549)) (node (lf 3490125) (lf 936853181466918968) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155655) (lf 3539279) (lf 15838576696) (lf 155655)) (node (lf 123708011454609) (lf 9371954874934276915216) (lf 123708011454609) (lf 123708011454609)) (node (lf 99135754527527676485861384) (lf 1144027567935701070) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 720657313635139596) (lf 15638241445) (lf 15638241445))) (node (node (lf 110510650499205) (lf 1080953530431176720) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104447385737) (lf 1008905283181477918) (lf 128104447385737) (lf 128104447385737)) (node (lf 62127843434573) (lf 950357387305697292) (lf 62127843434573) (lf 62127843434573)) (node (lf 1135039063399416036) (lf 8707800028486463782924) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 26939175854089) (lf 1080963973643681827) (lf 26939175854089) (lf 26939175854089)) (node (lf 16174686353) (lf 1144019869743693864) (lf 16174686353) (lf 16174686353)) (node (lf 729111) (lf 1071979317867429924) (lf 729111) (lf 729111)) (node (lf 16443662517) (lf 1098971778305130538) (lf 16443662517) (lf 16443662517))) (node (node (lf 2080579607) (lf 810734804009205776) (lf 2080579607) (lf 2080579607)) (node (lf 106115691372703) (lf 918839889314283574) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956932425629850) (lf 6124949611188743929864) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162371) (lf 8781713118765142343716) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348921001831055364) (lf 927840489486008344) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893214411) (lf 8855446071655795523656) (lf 13893214411) (lf 13893214411)) (node (lf 16040911047) (lf 1098966279404814348) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 1080971123154092056) (lf 9597722763) (lf 9597722763)) (node (lf 2885984269) (lf 138550948642846) (lf 2885984269) (lf 2885984269)) (node (lf 62127843385361) (lf 950356287928270862) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040943823) (lf 10738581518) (lf 16040943823) (lf 16040943823))) (node (node (lf 97316511015049) (lf 139651064479870) (lf 97316511015049) (lf 97316511015049)) (node (lf 133603213631667) (lf 138550680387638) (lf 133603213631667) (lf 133603213631667)) (node (lf 2023647) (lf 1062965521945559082) (lf 2023647) (lf 2023647)) (node (lf 2023607) (lf 1071964474192019524) (lf 2023607) (lf 2023607))) (node (node (lf 10330428896601853558792) (lf 927840488949137424) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115624206496) (lf 8855446061760190873654) (lf 106115624206496) (lf 106115624206496)) (node (lf 778271) (lf 765699906710355976) (lf 778271) (lf 778271)) (node (lf 3473689) (lf 8781587019075087368230) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11074183301) (lf 3506545) (lf 11074183301) (lf 11074183301)) (node (lf 100616656707719) (lf 138550948593688) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912724082829) (lf 8855446078252865290324) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257833) (lf 91268860657676) (lf 15638257833) (lf 15638257833))) (node (node (lf 630797) (lf 138549068587038) (lf 630797) (lf 630797)) (node (lf 12819243175) (lf 8855392005370522796062) (lf 12819243175) (lf 12819243175)) (node (lf 132506252353741) (lf 116009618112550) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510795824) (lf 936836693356052500) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7674566190327676371080) (lf 1008916280780783688) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 34638441930803) (lf 16913006772) (lf 34638441930803) (lf 34638441930803)) (node (lf 14564368537) (lf 1098994319367241776) (lf 14564368537) (lf 14564368537)) (node (lf 17114833147) (lf 8560036937906308562980) (lf 17114833147) (lf 17114833147))) (node (node (lf 253979) (lf 954865385248292880) (lf 253979) (lf 253979)) (node (lf 125907840344261) (lf 954876383183142990) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013431976714764448) (lf 8560036922513145774088) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309863) (lf 7674728333653995716650) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13745036271623) (lf 3506559) (lf 13745036271623) (lf 13745036271623)) (node (lf 31339370061861) (lf 8855392002071987912728) (lf 31339370061861) (lf 31339370061861)) (node (lf 8707854107422429315212) (lf 1004399483054063624) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846282987) (lf 8560081960708442816524) (lf 16846282987) (lf 16846282987))) (node (node (lf 87420906365063) (lf 12886376483) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176731369638) (lf 864791195287994408) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728707) (lf 130856044986478) (lf 1728707) (lf 1728707)) (node (lf 1085498367919390896) (lf 1044925284241702948) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5704425477) (lf 1080980471888609364) (lf 5704425477) (lf 5704425477)) (node (lf 138001528610987) (lf 1144030865665278036) (lf 138001528610987) (lf 138001528610987)) (node (lf 104576584825608356753915930) (lf 1071979320820219984) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1139548161054703836) (lf 96768029491236) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 86441664369572064459407374) (lf 8265042144118633463824) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13893181639) (lf 927851487286640712) (lf 13893181639) (lf 13893181639)) (node (lf 1925315) (lf 7674728314962298044424) (lf 1925315) (lf 1925315)) (node (lf 3227973) (lf 8707746005082144538672) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 8707908145663846449220) (lf 1204357)) (node (lf 1008911880453079184) (lf 837756402310299672) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128106595131529) (lf 1080987068757049440) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 81373255860236) (lf 16443547845) (lf 16443547845))) (node (node (lf 92919001391241) (lf 878288798956634136) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044928033423917192) (lf 7600878300367170224158) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535523123217) (lf 950373879980359692) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135039063399366860) (lf 8707908114877520871436) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 44531361882121) (lf 12886425763) (lf 44531361882121) (lf 44531361882121)) (node (lf 132504104607889) (lf 8265042157312772997160) (lf 132504104607889) (lf 132504104607889)) (node (lf 581655) (lf 950356289538883622) (lf 581655) (lf 581655)) (node (lf 16980549813) (lf 1044931881311469616) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893331) (lf 1134993977179881488) (lf 10268893331) (lf 10268893331)) (node (lf 140200686117023) (lf 1080969475899916342) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241820749) (lf 7231754255613330292744) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 93469628776486) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3162467) (lf 2483101701) (lf 2483101701)) (node (lf 810740302977712260) (lf 1144013271600185368) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13893197963) (lf 8855365009061525962828) (lf 13893197963) (lf 13893197963)) (node (lf 9076870068535266164902) (lf 6567779557548658819084) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403045515) (lf 107214464598046) (lf 10403045515) (lf 10403045515)) (node (lf 401445) (lf 927847086958428190) (lf 401445) (lf 401445)) (node (lf 123709085573325) (lf 1062965520066510862) (lf 123709085573325) (lf 123709085573325)) (node (lf 9372026984762366017742) (lf 7674638246268285353998) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 114910844559503) (lf 113262785462350) (lf 114910844559503) (lf 114910844559503)) (node (lf 8929061900174174208146) (lf 113262181384270) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2023575) (lf 950357389721616432) (lf 2023575) (lf 2023575)) (node (lf 17114783927) (lf 1071971071261786192) (lf 17114783927) (lf 17114783927))) (node (node (lf 10330573028832560971784) (lf 138550545874960) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115624206496) (lf 109964049203272) (lf 106115624206496) (lf 106115624206496)) (node (lf 1826975) (lf 1062937482117349384) (lf 1826975) (lf 1826975)) (node (lf 3473693) (lf 792726996664057898) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1006706695) (lf 3277173) (lf 1006706695) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 927847086555775000) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306155323589) (lf 9372026969911710318676) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638241449) (lf 7010528436916257636364) (lf 15638241449) (lf 15638241449))) (node (node (lf 918813498284261508) (lf 1144021518340046878) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040583345) (lf 9371954882630858309662) (lf 16040583345) (lf 16040583345)) (node (lf 123709085524113) (lf 122607358967856) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192107217) (lf 90169885884436) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7674638256168252833928) (lf 927853686511222860) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 93696104730988573316399126) (lf 1008916279774150728) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777865) (lf 127558314950712) (lf 1777865) (lf 1777865)) (node (lf 17114816755) (lf 6567806592340562624548) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671579275) (lf 1144016569598197776) (lf 10671579275) (lf 10671579275)) (node (lf 125908377247941) (lf 1144027567533047886) (lf 125908377247941) (lf 125908377247941)) (node (lf 942183) (lf 7231889363602151653384) (lf 942183) (lf 942183)) (node (lf 3244337) (lf 8707800044979138199594) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40134926016521) (lf 878294295977984016) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728185999397) (lf 9372026936926361485336) (lf 57728185999397) (lf 57728185999397)) (node (lf 100948774286038799349235726) (lf 1071979315988381704) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15772246187) (lf 96766418878476) (lf 15772246187) (lf 15772246187))) (node (node (lf 113810124972175) (lf 113262785364046) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071961176328683662) (lf 1135007172930224168) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 64327135043605) (lf 1826976) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 91270202982438) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136283283) (lf 1080987068958376032) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126004372998078634) (lf 138554572701808) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056413) (lf 1071984269629177960) (lf 2056413) (lf 2056413)) (node (lf 69827243663423) (lf 11006312484) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 8191210140627843104910) (lf 7822338300747308433424) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13893165191) (lf 138551888445512) (lf 13893165191) (lf 13893165191)) (node (lf 8929278100447367282850) (lf 8707800026287440527368) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375433) (lf 114361021104176) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 127557308317776) (lf 1204359)) (node (lf 319523) (lf 1134993977716752408) (lf 319523) (lf 319523)) (node (lf 7969930299079227113608) (lf 1144046259633373296) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 792721504743063564) (lf 7449944167) (lf 7449944167))) (node (node (lf 6198790635083801870468) (lf 107214867202072) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12550758539) (lf 9371765731446508404766) (lf 12550758539) (lf 12550758539)) (node (lf 53331750395977) (lf 1098994316951322636) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 129751768203276) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10035389090457605750796) (lf 113262785413198) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1378164161762451490) (lf 1135030262674751528) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 1827033) (lf 1062965521677123622) (lf 1827033) (lf 1827033)) (node (lf 139104664461493) (lf 11946688562) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671546515) (lf 7379454313390888255504) (lf 10671546515) (lf 10671546515)) (node (lf 17114325179) (lf 8855355989767643299894) (lf 17114325179) (lf 17114325179)) (node (lf 15101305037) (lf 76974940848136) (lf 15101305037) (lf 15101305037)) (node (lf 3375377) (lf 96768163708966) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630814725) (lf 3309929) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682161262724) (lf 7527091320773662916632) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535388872717) (lf 1144052857508446284) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807456308923179341512744) (lf 8560027917512914272268) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7453250302387237781643) (lf 105564056305694) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 303117) (lf 138551351296030) (lf 303117) (lf 303117)) (node (lf 132505178595529) (lf 116009215361044) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946225) (lf 8707800029585975410702) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 97317584773261) (lf 131954483134576) (lf 97317584773261) (lf 97317584773261)) (node (lf 134702322573461) (lf 16912957620) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973385289) (lf 950367285326413872) (lf 5973385289) (lf 5973385289)) (node (lf 16510779624) (lf 1071986464424575084) (lf 16510779624) (lf 16510779624))) (node (node (lf 119307817394325) (lf 7822239221555506102288) (lf 119307817394325) (lf 119307817394325)) (node (lf 1630403) (lf 123158188736608) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 6493992579054663139336) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440927) (lf 8707655929791062081578) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 22542605918217) (lf 138551351246872) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323533) (lf 950336496316022792) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789159081) (lf 8707628891700623392780) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112159850864772) (lf 107215269986344) (lf 112159850864772) (lf 112159850864772)) (node (lf 16040419495) (lf 102266662354984) (lf 16040419495) (lf 16040419495)) (node (lf 8265082710607389065360) (lf 116011631378500) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132507191877809) (lf 8781532965983954173972) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403094675) (lf 138552156905548) (lf 10403094675) (lf 10403094675)) (node (lf 1107986125593821334) (lf 1080976072835465292) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007709) (lf 1062972120357503038) (lf 1007709) (lf 1007709)) (node (lf 16846250171) (lf 8560054952304818077732) (lf 16846250171) (lf 16846250171))) (node (node (lf 837756402512576650) (lf 954868683783176208) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7822338331541218279556) (lf 1144030866067931220) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 792708304966385672) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 129753781469226) (lf 3359031) (lf 3359031)))) (node (node (node (lf 84122371432583) (lf 105564056190992) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727649128457) (lf 864783498035396638) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092566125297862) (lf 950340894631034892) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091627) (lf 7674701295563557027852) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10671480967) (lf 139651064430718) (lf 10671480967) (lf 10671480967)) (node (lf 7583703057) (lf 138550948724776) (lf 7583703057) (lf 7583703057)) (node (lf 134704470204565) (lf 950356289404665892) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315699) (lf 11141382182) (lf 16846315699) (lf 16846315699))) (node (node (lf 117110136283269) (lf 138554572824688) (lf 117110136283269) (lf 117110136283269)) (node (lf 9224227823600260169882) (lf 900822192269885494) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056415) (lf 15839420524) (lf 2056415) (lf 2056415)) (node (lf 14093884496544365527102) (lf 8560172045895129923620) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 106113677910169) (lf 8265069165716397735952) (lf 106113677910169) (lf 106113677910169)) (node (lf 40136939708425) (lf 1008918479602712652) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 8707908112678497615880) (lf 7047258149) (lf 7047258149)) (node (lf 3375437) (lf 129754184122416) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 130857453863016) (lf 1335435)) (node (lf 1368227) (lf 1134999475274973208) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443753096) (lf 8855355999663247949896) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577798375) (lf 936836692819181580) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379454317793767399558) (lf 927848735823216664) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 401451) (lf 927843788423544862) (lf 401451) (lf 401451)) (node (lf 53331750395921) (lf 122606285078542) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735759) (lf 81373390077966) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88520417992845) (lf 131953878917232) (lf 88520417992845) (lf 88520417992845)) (node (lf 133602945179827) (lf 105565331554358) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728711) (lf 122606955462698) (lf 1728711) (lf 1728711)) (node (lf 8523800631) (lf 1310776) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282159239) (lf 102266662158352) (lf 12282159239) (lf 12282159239)) (node (lf 140200551833759) (lf 1135020368009478198) (lf 140200551833759) (lf 140200551833759)) (node (lf 16980353229) (lf 7674512142180183867400) (lf 16980353229) (lf 16980353229)) (node (lf 3178773) (lf 7674701309857208188966) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3375473) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 105565599760408) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100344827885064449117683724) (lf 8855446074954330406990) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175145191) (lf 6272640659568023879692) (lf 16175145191) (lf 16175145191))) (node (node (lf 1140957189) (lf 927848736225869854) (lf 1140957189) (lf 1140957189)) (node (lf 11879669927) (lf 7822347315643144585246) (lf 11879669927) (lf 11879669927)) (node (lf 132505178595473) (lf 1098994317488193556) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722695761) (lf 747685509006147604) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114909770817673) (lf 139651064529022) (lf 114909770817673) (lf 114909770817673)) (node (lf 134152566751380) (lf 113262584037454) (lf 134152566751380) (lf 134152566751380)) (node (lf 5973286937) (lf 1062965522348212272) (lf 5973286937) (lf 5973286937)) (node (lf 16376463576) (lf 6272640672762163413028) (lf 16376463576) (lf 16376463576))) (node (node (lf 972861642219094152) (lf 9371765723749927010320) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 97926681079912863791333380) (lf 954873084648259656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890896033) (lf 8707601867903835865096) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195173) (lf 1062942977796014122) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128487) (lf 1135019266484568088) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854109071898132676) (lf 1004392885984198664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 6567833600744187363340) (lf 16040960235) (lf 16040960235))) (node (node (lf 43432789811215) (lf 1144021519011135528) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040583335) (lf 954862088324022312) (lf 16040583335) (lf 16040583335)) (node (lf 8855446076609772716176) (lf 127557510103144) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132506789224625) (lf 765702107344224292) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7748434236364146507923) (lf 138552291123278) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405154423445192728) (lf 138552291000398) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 679963) (lf 14161576004) (lf 679963) (lf 679963)) (node (lf 1139548161054703836) (lf 792723698129174564) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10551960965571011592206) (lf 1144019868133081104) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630279) (lf 138554572750960) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 8707655911099364409352) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 1044931877552980016) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110511187370119) (lf 927848735286345744) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447402149) (lf 102266662273054) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092016033906830) (lf 1004392886252634124) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823949) (lf 8560172032700990390284) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1187857) (lf 918841538581725238) (lf 1187857) (lf 1187857)) (node (lf 11879653521) (lf 954868685393788968) (lf 11879653521) (lf 11879653521)) (node (lf 9002984002601856041108) (lf 1004417077119418404) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1675403390463279188) (lf 882798996190953514) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 954862087049461892) (lf 864774701002719248) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575611) (lf 1080966177365033014) (lf 12953575611) (lf 12953575611)) (node (lf 1728667) (lf 5239505895649074839560) (lf 1728667) (lf 1728667)) (node (lf 1148555360443547838) (lf 114360215797796) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 123708011454623) (lf 8855391997673941401616) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729796874249) (lf 954876383585796174) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 6272532573176966791180) (lf 6778560549) (lf 6778560549)) (node (lf 3359055) (lf 13153894456) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 129755123646526) (lf 77978150488493595035746308)) (node (lf 864779649745617040) (lf 1135039057157292048) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 128107132035271) (lf 1080980471687282772) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443613413) (lf 6272559594774731063308) (lf 16443613413) (lf 16443613413))) (node (node (lf 92919001325701) (lf 1080971122617221136) (lf 92919001325701) (lf 92919001325701)) (node (lf 792726454291169416) (lf 1080962877219536926) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535523155985) (lf 116007872430092) (lf 44535523155985) (lf 44535523155985)) (node (lf 1080994218402152652) (lf 8781587004781436207116) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 44531361898505) (lf 1080963973643788342) (lf 44531361898505) (lf 44531361898505)) (node (lf 106114751733905) (lf 7527172394363048755240) (lf 106114751733905) (lf 106114751733905)) (node (lf 680007) (lf 14161313828) (lf 680007) (lf 680007)) (node (lf 139104664576181) (lf 11409817642) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1677910023) (lf 837756401773428752) (lf 1677910023) (lf 1677910023)) (node (lf 140200686117047) (lf 927847088569040950) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321749) (lf 6272523563778688778248) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 129753378816036) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (node (lf 99517145063557) (lf 954862087250280472) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772262603) (lf 1135039060915388488) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 10738565132) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403029131) (lf 138551552573464) (lf 10403029131) (lf 10403029131)) (node (lf 352269) (lf 1144016570537721886) (lf 352269) (lf 352269)) (node (lf 62128917192721) (lf 1004399483456716814) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718439) (lf 8560027918612425900046) (lf 17114718439) (lf 17114718439))) (node (node (lf 114908697059465) (lf 109964049014856) (lf 114908697059465) (lf 114908697059465)) (node (lf 6863008549520194945170) (lf 12886425780) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1826967) (lf 1071979318270083114) (lf 1826967) (lf 1826967)) (node (lf 17114783987) (lf 13154648132) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330573011789929414664) (lf 954862086713409552) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953567408) (lf 9371954895824997842998) (lf 12953567408) (lf 12953567408)) (node (lf 1843423) (lf 792721504474628104) (lf 1843423) (lf 1843423)) (node (lf 3375389) (lf 114360350015526) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3539313) (lf 13221666949) (lf 13221666949)) (node (lf 127005875314855) (lf 1144016570135068696) (lf 127005875314855) (lf 127005875314855)) (node (lf 130305886871749) (lf 1135030265627541588) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108608430249) (lf 6494019602851450667020) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112709673787531) (lf 138549405138974) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879637135) (lf 1135023664933797918) (lf 11879637135) (lf 11879637135)) (node (lf 123709085556881) (lf 122606687879206) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488242360368) (lf 1062937482922655764) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7674638247921714299016) (lf 1080973874818842696) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 31339772796967) (lf 139650863104126) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272265) (lf 14161412144) (lf 15101272265) (lf 15101272265)) (node (lf 16980599027) (lf 8707610890496253411364) (lf 16980599027) (lf 16980599027))) (node (node (lf 221203) (lf 1008908580776837136) (lf 221203) (lf 221203)) (node (lf 112713432342661) (lf 1008919578711687246) (lf 112713432342661) (lf 112713432342661)) (node (lf 1013431976714698912) (lf 91268592222216) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326247) (lf 8560172049193664806954) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13745036271621) (lf 3539327) (lf 13745036271621) (lf 13745036271621)) (node (lf 26940786647049) (lf 1135023664531144728) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898083468) (lf 122604673761288) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943819) (lf 8707655913298387664908) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956871) (lf 12886376611) (lf 9731956871) (lf 9731956871)) (node (lf 1071953479747289230) (lf 7600878305864728363048) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1990867) (lf 130856850292846) (lf 1990867) (lf 1990867)) (node (lf 1085498367650955440) (lf 1062939682751217700) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10182981044251920580612) (lf 138552693514324) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 102816351084699) (lf 1080987067951743072) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827037) (lf 14161674320) (lf 1827037) (lf 1827037)) (node (lf 139104597410012) (lf 936838887815708708) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 105014166282395) (lf 8855337954478412857360) (lf 105014166282395) (lf 105014166282395)) (node (lf 15503794375) (lf 954873085050912840) (lf 15503794375) (lf 15503794375)) (node (lf 1925283) (lf 8707745983091911983112) (lf 1925283) (lf 1925283)) (node (lf 3260741) (lf 107763951239216) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 127556503011396) (lf 1335429)) (node (lf 8265006124671624741008) (lf 864778000074522648) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 128107668971721) (lf 138553499058272) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547813) (lf 738678309214519308) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187435657) (lf 878294296514854936) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044931881915957384) (lf 8264961087021922041886) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 62128917192783) (lf 1004417075508805644) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 127552744914956) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398541) (lf 13087801530) (lf 44533509398541) (lf 44533509398541)) (node (lf 1080969475564830864) (lf 1135017068535021608) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 974871) (lf 1004399485067329574) (lf 974871) (lf 974871)) (node (lf 16443547861) (lf 1062946279820984368) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671562903) (lf 810740301567426576) (lf 10671562903) (lf 10671562903)) (node (lf 12819325111) (lf 138551351492662) (lf 12819325111) (lf 12819325111)) (node (lf 761941) (lf 7674476113383164837896) (lf 761941) (lf 761941)) (node (lf 3211529) (lf 792724797640802342) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682362613922) (lf 837769596450029592) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8634004080183119200394) (lf 1135023668020805708) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908841) (lf 738667308461096972) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 819744752982736926) (lf 11476787339) (lf 11476787339)) (node (lf 401421) (lf 954868684722700318) (lf 401421) (lf 401421)) (node (lf 132505178595533) (lf 1062972117136277518) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 96766553096206) (lf 1974385) (lf 1974385))) (node (node (lf 88520417976457) (lf 116561118781524) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929061901273685835922) (lf 116560716267604) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002143725928598) (lf 116010288349232) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577781943) (lf 13959954512) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954929301) (lf 1144013271063314448) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953452704) (lf 112163072458828) (lf 12953452704) (lf 12953452704)) (node (lf 1843297) (lf 10738532360) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 7231916403891613597738) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3309941) (lf 2617319431) (lf 2617319431)) (node (lf 1384489) (lf 954868684320047128) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 1144052858045317204) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108474212521) (lf 7231889365801174908940) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 918813498284261508) (lf 878301994170105896) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040468623) (lf 1135039058096816158) (lf 16040468623) (lf 16040468623)) (node (lf 132505178546321) (lf 122607493185586) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107185) (lf 6494019607249497178132) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1204243) (lf 954875284275494988) (lf 1204243) (lf 1204243)) (node (lf 855784546461073558) (lf 1080973873812209736) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564270233) (lf 129756532932664) (lf 14564270233) (lf 14564270233)) (node (lf 17114816747) (lf 765702100364902436) (lf 17114816747) (lf 17114816747))) (node (node (lf 12550660251) (lf 900825488254631952) (lf 12550660251) (lf 12550660251)) (node (lf 117111747289221) (lf 1008922877246570580) (lf 117111747289221) (lf 117111747289221)) (node (lf 942115) (lf 7674611221371986198536) (lf 942115) (lf 942115)) (node (lf 3162419) (lf 114360618450986) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40134926082057) (lf 107214464483344) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112224777) (lf 1144052854018785304) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465358) (lf 9127485448) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023324234301610) (lf 97865930522636) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892722831) (lf 116561320247380) (lf 13892722831) (lf 13892722831)) (node (lf 1450033) (lf 9371765736944066543656) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 1004393987374891044) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332147) (lf 1044926383753330726) (lf 16846332147) (lf 16846332147))) (node (node (lf 99516071190661) (lf 138553499082848) (lf 99516071190661) (lf 99516071190661)) (node (lf 1126004372998078618) (lf 1144046258828066928) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810587) (lf 15571083368) (lf 1810587) (lf 1810587)) (node (lf 69826975227967) (lf 7674701308757696561188) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 8191210140627843072142) (lf 8265060158517142978576) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503777927) (lf 1144024269400817736) (lf 15503777927) (lf 15503777927)) (node (lf 7315726437) (lf 8781587002582412951560) (lf 7315726437) (lf 7315726437)) (node (lf 3408201) (lf 8707908134668730171440) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 129756331606096) (lf 1335431)) (node (lf 352291) (lf 810740302104297496) (lf 352291) (lf 352291)) (node (lf 8560226109437932765320) (lf 139654889734270) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274535) (lf 87970325921804) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379382255801213173892) (lf 107215269855256) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15772115115) (lf 105565599809566) (lf 15772115115) (lf 15772115115)) (node (lf 62127843418185) (lf 14161117196) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194347) (lf 130851279847436) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035389090457605750792) (lf 116560716128340) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11289920813158002606098) (lf 1135039058767904808) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1777863) (lf 1071979318001647654) (lf 1777863) (lf 1777863)) (node (lf 139104664330421) (lf 127554087092280) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282159251) (lf 7822176171160722800656) (lf 12282159251) (lf 12282159251)) (node (lf 140200551866527) (lf 1135019268497834038) (lf 140200551866527) (lf 140200551866527)) (node (lf 16980386013) (lf 720654014831771656) (lf 16980386013) (lf 16980386013)) (node (lf 3457297) (lf 936839987327336486) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3342697) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 7822239225953552613400) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 8265096221399022469198) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282128667113555558440) (lf 8707601870102859120652) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1155085) (lf 107215269904414) (lf 1155085) (lf 1155085)) (node (lf 892965) (lf 1144019869072605214) (lf 892965) (lf 892965)) (node (lf 114912858284177) (lf 122606285127700) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856913489) (lf 114358739402766) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114909770817677) (lf 16913006755) (lf 114909770817677) (lf 114909770817677)) (node (lf 134702322458773) (lf 139650460450942) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385241) (lf 950373882396278832) (lf 5973385241) (lf 5973385241)) (node (lf 16510779608) (lf 15839002732) (lf 16510779608) (lf 16510779608))) (node (node (lf 720660063086346376) (lf 8264961079325340647440) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1663171) (lf 131954281758832) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348688) (lf 738665109437841416) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473695) (lf 8781442906086034505770) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 57727112241189) (lf 1144019868669952024) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629957) (lf 1004379691844468744) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638012073) (lf 8781415867995595816972) (lf 15638012073) (lf 15638012073))) (node (node (lf 1171471) (lf 900827139132686376) (lf 1171471) (lf 1171471)) (node (lf 12819193999) (lf 105565197238312) (lf 12819193999) (lf 12819193999)) (node (lf 8855378520966094717072) (lf 122608701145156) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057856721) (lf 107762072190996) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013707411) (lf 1144026468625399884) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220062870) (lf 138552156782668) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761883) (lf 14966833214) (lf 761883) (lf 761883)) (node (lf 9372081034555501134010) (lf 8707628904894762926116) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 172045) (lf 1008911879311720464) (lf 172045) (lf 172045)) (node (lf 8412634141899923931268) (lf 1080987068354396256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 7231916385199915925512) (lf 1990885) (lf 1990885)) (node (lf 3424567) (lf 130853293113386) (lf 3424567) (lf 3424567)))) (node (node (node (lf 92918464454791) (lf 107215269789712) (lf 92918464454791) (lf 92918464454791)) (node (lf 57728185999369) (lf 7379454321087469649950) (lf 57728185999369) (lf 57728185999369)) (node (lf 8191291231262545068174) (lf 116009215295500) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873101) (lf 8707718963693170966540) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13892706439) (lf 107214867447862) (lf 13892706439) (lf 13892706439)) (node (lf 62125695639569) (lf 900825489865244712) (lf 62125695639569) (lf 62125695639569)) (node (lf 9003002018649834406084) (lf 1004399484933111844) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9224480056519836713138) (lf 792727003643379754) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810731505810817156) (lf 139654889758846) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564735) (lf 927843790034157622) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 15839518828) (lf 1826971) (lf 1826971)) (node (lf 14093884494345342271550) (lf 107763145932836) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 123705863954585) (lf 8855364976076177129488) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729796874309) (lf 1080976073640771660) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852630117) (lf 129751499767816) (lf 7852630117) (lf 7852630117)) (node (lf 3391821) (lf 130853695766576) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597579) (lf 3375457) (lf 130857722298476) (lf 1597579)) (node (lf 1400995) (lf 102266662223896) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 8855365006862502707272) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 1044923083876270092) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379454317793767399556) (lf 954852741401444376) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3288686605) (lf 954865386187816990) (lf 3288686605) (lf 3288686605)) (node (lf 62127843418129) (lf 1004392886386851854) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114734831) (lf 792721504877281294) (lf 17114734831) (lf 17114734831))) (node (node (lf 97316511015053) (lf 131954483085424) (lf 97316511015053) (lf 97316511015053)) (node (lf 102816485367955) (lf 954863188640956470) (lf 102816485367955) (lf 102816485367955)) (node (lf 2023635) (lf 1004407181917274154) (lf 2023635) (lf 2023635)) (node (lf 2023667) (lf 1062953976402378814) (lf 2023667) (lf 2023667))) (node (node (lf 6715326495144419672198) (lf 105565197041680) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 17114325151) (lf 8265096208204882935862) (lf 17114325151) (lf 17114325151)) (node (lf 794719) (lf 8781316786604770230280) (lf 794719) (lf 794719)) (node (lf 3375385) (lf 107763280150566) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000375941) (lf 3408241) (lf 10000375941) (lf 10000375941)) (node (lf 12282306727) (lf 900822190256619544) (lf 12282306727) (lf 12282306727)) (node (lf 100344827939109294114947084) (lf 9371954909019137376334) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404873) (lf 6494001588452941152268) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 139277) (lf 954870333990141982) (lf 139277) (lf 139277)) (node (lf 12819243179) (lf 8265069173412979130398) (lf 12819243179) (lf 12819243179)) (node (lf 123709085556937) (lf 14161182740) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695729) (lf 765699907515662356) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114910844559497) (lf 918844288233209928) (lf 114910844559497) (lf 114910844559497)) (node (lf 1098977826827436180) (lf 116561118920788) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101272277) (lf 1062972119417978928) (lf 15101272277) (lf 15101272277)) (node (lf 2056315) (lf 6494001601647080685604) (lf 2056315) (lf 2056315))) (node (node (lf 972865490711134344) (lf 105565599694864) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 97926681115941660810297348) (lf 138551888396360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709622460577) (lf 90169080578056) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326245) (lf 7231979454286396899370) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174537) (lf 7822347312344609701912) (lf 31338833174537) (lf 31338833174537)) (node (lf 8117504253868195217548) (lf 1004393985495842824) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846266603) (lf 792710503989641228) (lf 16846266603) (lf 16846266603))) (node (node (lf 87420906365067) (lf 107214598996022) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040386703) (lf 1008905283852566568) (lf 16040386703) (lf 16040386703)) (node (lf 696403) (lf 127558315409512) (lf 696403) (lf 696403)) (node (lf 1085498367919587536) (lf 792723705108496420) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1220629) (lf 1144027568137027662) (lf 1220629) (lf 1220629)) (node (lf 171527639466008) (lf 1008922876843917396) (lf 171527639466008) (lf 171527639466008)) (node (lf 1007691) (lf 1062965524495695952) (lf 1007691) (lf 1007691)) (node (lf 139105000128748) (lf 7674638258362913259556) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10551960982613777399830) (lf 7527172381168909221904) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5302198343) (lf 1144046259230720112) (lf 5302198343) (lf 5302198343)) (node (lf 1990887) (lf 96766150443016) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 11811618864) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261111943) (lf 954852740864573456) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104984289447) (lf 105565197156382) (lf 128104984289447) (lf 128104984289447)) (node (lf 1712209) (lf 950350790235832332) (lf 1712209) (lf 1712209)) (node (lf 139104396091597) (lf 8707745985290935238668) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9346855575561) (lf 927848737836482614) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686377) (lf 1008911880922333224) (lf 16174686377) (lf 16174686377)) (node (lf 9003002017000365523092) (lf 1044957720103157796) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 204517015322708) (lf 936842191719497770) (lf 204517015322708) (lf 204517015322708))) (node (node (lf 954862087250813060) (lf 7822104113566684741648) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 106115691405471) (lf 138550948839478) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056395) (lf 5460866824533992112136) (lf 2056395) (lf 2056395)) (node (lf 1148555359906676926) (lf 8707908128071660404772) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 106113677861009) (lf 1135023663994273808) (lf 106113677861009) (lf 106113677861009)) (node (lf 99135754527527676485877828) (lf 1008919579114340430) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 6493893502061884063756) (lf 15906709733) (lf 15906709733)) (node (lf 3408207) (lf 1062963868517138488) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 1106053) (lf 3375445) (lf 8707800059272789360708) (lf 1106053)) (node (lf 1008894837821472912) (lf 1144052853481914384) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 119311039013061) (lf 138552693751892) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676933) (lf 6493920523659648335884) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370117) (lf 138551552507920) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044931881915957412) (lf 138550545989662) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 53331750412361) (lf 1004407179904008204) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135039063399416012) (lf 9002947933666353479692) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 44533509398543) (lf 138551552819254) (lf 44533509398543) (lf 44533509398543)) (node (lf 132504104607913) (lf 7600959370658021179432) (lf 132504104607913) (lf 132504104607913)) (node (lf 974931) (lf 14966620196) (lf 974931) (lf 974931)) (node (lf 16980549861) (lf 882802294725836848) (lf 16980549861) (lf 16980549861))) (node (node (lf 3691192343) (lf 864777999537651728) (lf 3691192343) (lf 3691192343)) (node (lf 12953575583) (lf 954868686333313078) (lf 12953575583) (lf 12953575583)) (node (lf 6510321741) (lf 6493884492663606050824) (lf 6510321741) (lf 6510321741)) (node (lf 3293443) (lf 130852890460196) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 125906229469349) (lf 1080962876816883736) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758980235) (lf 1144052857240010824) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 6272631652368769122316) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 1144021517937393688) (lf 11476770955) (lf 11476770955)) (node (lf 892971) (lf 900825489194156062) (lf 892971) (lf 892971)) (node (lf 101553901283135817486237712) (lf 116008006647822) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911055) (lf 90169483231246) (lf 16040911055) (lf 16040911055))) (node (node (lf 97317584773263) (lf 109964250579016) (lf 97317584773263) (lf 97317584773263)) (node (lf 8929061901273753084066) (lf 109963646500936) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2023623) (lf 14161362986) (lf 2023623) (lf 2023623)) (node (lf 16577880247) (lf 1044949473497514064) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573028832560988180) (lf 1008905282241953808) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953567392) (lf 1135039059707428918) (lf 12953567392) (lf 12953567392)) (node (lf 1827023) (lf 87970057486344) (lf 1827023) (lf 1827023)) (node (lf 3391773) (lf 8707908129171172032550) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3178869) (lf 13221798021) (lf 13221798021)) (node (lf 12282290311) (lf 900825488791502872) (lf 12282290311) (lf 12282290311)) (node (lf 112713566560397) (lf 9371954912317672259668) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145189) (lf 6567806579146423091212) (lf 16175145189) (lf 16175145189))) (node (node (lf 112709673787525) (lf 138549068849182) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040468647) (lf 9371900839435329765406) (lf 16040468647) (lf 16040468647)) (node (lf 132505178579089) (lf 122606956314666) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312604388730732592) (lf 1071944682177413140) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7674638256168252850316) (lf 138551888470088) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638441930791) (lf 927851486481334344) (lf 34638441930791) (lf 34638441930791)) (node (lf 1843417) (lf 14966718512) (lf 1843417) (lf 1843417)) (node (lf 16980599019) (lf 91270471270436) (lf 16980599019) (lf 16980599019))) (node (node (lf 221195) (lf 1080966174814896144) (lf 221195) (lf 221195)) (node (lf 125908377215173) (lf 1080977172749746254) (lf 125908377215173) (lf 125908377215173)) (node (lf 1013431976446263456) (lf 6494019600652427411464) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391789) (lf 107763548586026) (lf 3391789) (lf 3391789)))) (node (node (node (lf 22541666230281) (lf 878285499884830736) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727649128485) (lf 9371900836136794882072) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028331806735) (lf 1044957718224109576) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 8781442889593360089100) (lf 16040943787) (lf 16040943787))) (node (node (lf 113809185431687) (lf 12886376515) (lf 113809185431687) (lf 113809185431687)) (node (lf 1071961176731369614) (lf 7822239234749645635624) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1728659) (lf 134155385176180) (lf 1728659) (lf 1728659)) (node (lf 1085497268139327664) (lf 11007164452) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 99516071190675) (lf 138552693776468) (lf 99516071190675) (lf 99516071190675)) (node (lf 138001260109995) (lf 138553498959968) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810643) (lf 14966980688) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 1044925280483213348) (lf 2089087) (lf 2089087))) (node (node (lf 8191075032088930599054) (lf 1135017066924408848) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13490512007) (lf 1008916280579457096) (lf 13490512007) (lf 13490512007)) (node (lf 1990851) (lf 107761266884616) (lf 1990851) (lf 1990851)) (node (lf 3293509) (lf 8560226095687728234544) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 129755526299716) (lf 1597573)) (node (lf 1008911880453030032) (lf 7379409281792660979736) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 128107132035209) (lf 1144037463540351072) (lf 128107132035209) (lf 128107132035209)) (node (lf 15369543845) (lf 747685508469276684) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261177481) (lf 107214464548888) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044931881915941000) (lf 8855256897381701435422) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 53331750412305) (lf 1062965519932293132) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826572574799) (lf 8781713105571002810380) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44533509398537) (lf 109964250529864) (lf 44533509398537) (lf 44533509398537)) (node (lf 1466419) (lf 8855392010868080934952) (lf 1466419) (lf 1466419)) (node (lf 103367511432038938879508502) (lf 122606687027238) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443547829) (lf 11812470832) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893319) (lf 6715371526736136437776) (lf 10268893319) (lf 10268893319)) (node (lf 105015911309471) (lf 8855337975369133785142) (lf 105015911309471) (lf 105015911309471)) (node (lf 761933) (lf 8559919828922833928200) (lf 761933) (lf 761933)) (node (lf 3293449) (lf 7674638259462424887334) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3211625) (lf 4630618117) (lf 4630618117)) (node (lf 1026913085091496068) (lf 864791194214252568) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1679437) (lf 8855446073854818779212) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 7010501415318493364236) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476885643) (lf 878301993499017246) (lf 11476885643) (lf 11476885643)) (node (lf 892977) (lf 1008911880251244574) (lf 892977) (lf 892977)) (node (lf 114912858316945) (lf 1071979316391034894) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856946281) (lf 7674728318260832927758) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 97316510998665) (lf 116561320345684) (lf 97316510998665) (lf 97316510998665)) (node (lf 99517816152213) (lf 123157786034272) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 122607358115888) (lf 1777753) (lf 1777753)) (node (lf 16577896681) (lf 1062977066146562152) (lf 16577896681) (lf 16577896681))) (node (node (lf 88520954929289) (lf 837769595913158672) (lf 88520954929289) (lf 88520954929289)) (node (lf 565315) (lf 113262584086606) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 6125057697579801018376) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359007) (lf 7674638261661448142890) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3252619) (lf 2617368583) (lf 2617368583)) (node (lf 26940786663461) (lf 1008911879848591384) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306960662733) (lf 1135039062526001248) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175145161) (lf 7674611223571009454092) (lf 16175145161) (lf 16175145161))) (node (node (lf 112159850864778) (lf 107214867333160) (lf 112159850864778) (lf 112159850864778)) (node (lf 12819194023) (lf 1144052854421438494) (lf 12819194023) (lf 12819194023)) (node (lf 132506252353681) (lf 14966587448) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074449) (lf 8707655917696434176020) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3422724115) (lf 1008918479804039244) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161190) (lf 138551888347208) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777817) (lf 130856849883192) (lf 1777817) (lf 1777817)) (node (lf 17114816699) (lf 7010528450110397169700) (lf 17114816699) (lf 17114816699))) (node (node (lf 12550627475) (lf 918839886764146704) (lf 12550627475) (lf 12550627475)) (node (lf 125908377182341) (lf 1080980471284629588) (lf 125908377182341) (lf 125908377182341)) (node (lf 106994141370981130044981282) (lf 8560054936911655288840) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195187) (lf 8707908131370195288106) (lf 3195187) (lf 3195187)))) (node (node (node (lf 79791760605864921497911300) (lf 878301992559493136) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061833) (lf 810740302506950686) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929432590) (lf 14966390792) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 1044912086343680012) (lf 1941613) (lf 1941613))) (node (node (lf 10671480971) (lf 123158390014048) (lf 10671480971) (lf 10671480971)) (node (lf 3288670225) (lf 105565599891496) (lf 3288670225) (lf 3288670225)) (node (lf 102762089264516544363790356) (lf 950352990869733412) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 1062940782262845478) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108257235077) (lf 1144037463741677664) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126004372998013082) (lf 139654889635966) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827027) (lf 1071986467847127148) (lf 1827027) (lf 1827027)) (node (lf 14093884496544902529118) (lf 8707718976887310499876) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191210140077751713934) (lf 8855355968876922372112) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486430125394151096454) (lf 927853686309896268) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852597349) (lf 9002947931467330224136) (lf 7852597349) (lf 7852597349)) (node (lf 3424585) (lf 127555160834096) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 130855843250256) (lf 1597575)) (node (lf 417827) (lf 864783497632743448) (lf 417827) (lf 417827)) (node (lf 8560262138234951729288) (lf 7600977402648716738632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927719) (lf 855771899526365196) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454313395251101828) (lf 900827138058944536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15771984011) (lf 900822190659272734) (lf 15771984011) (lf 15771984011)) (node (lf 44535388905489) (lf 14966423564) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735783) (lf 134149814779916) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10035389090457605734408) (lf 116561320296532) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 102816619602099) (lf 1144052855092527144) (lf 102816619602099) (lf 102816619602099)) (node (lf 2023641) (lf 14966636582) (lf 2023641) (lf 2023641)) (node (lf 9298262528114529304756) (lf 129753110380600) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671546503) (lf 1134999474738102288) (lf 10671546503) (lf 10671546503)) (node (lf 12819292319) (lf 8265069186607118663734) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 6493893499862860808200) (lf 14832804045) (lf 14832804045)) (node (lf 3522833) (lf 1044926379994841126) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 10847144904496058220550) (lf 8855256894083166552088) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827939109294114947140) (lf 8855392031758801862734) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960348811304) (lf 8781388846397831544844) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 42332338626571) (lf 900827138461597726) (lf 42332338626571) (lf 42332338626571)) (node (lf 892941) (lf 1135017067863932958) (lf 892941) (lf 892941)) (node (lf 132506252353743) (lf 950356288330924052) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913457) (lf 129751902421006) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114910844559501) (lf 16913031360) (lf 114910844559501) (lf 114910844559501)) (node (lf 99517749035156) (lf 109964049154120) (lf 99517749035156) (lf 99517749035156)) (node (lf 6510288969) (lf 1004417077924724784) (lf 6510288969) (lf 6510288969)) (node (lf 135256306680024) (lf 15973220462) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 7969714099905612644488) (lf 8855256889685120040976) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1613893) (lf 16913006778) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 7231862342004387381256) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490079) (lf 9002803834970951778346) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061863) (lf 7822320290746845429784) (lf 31339370061863) (lf 31339370061863)) (node (lf 130305886822541) (lf 116009215262728) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855486620552901755048) (lf 9002776796880513089548) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43431850270731) (lf 1008913530189774888) (lf 43431850270731) (lf 43431850270731)) (node (lf 16040583339) (lf 918833291304992808) (lf 16040583339) (lf 16040583339)) (node (lf 8855446076609906966672) (lf 116012436684880) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057856689) (lf 129752305074196) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10403111059) (lf 954876383787122766) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 954876382780489806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 1062965523690389572) (lf 680011) (lf 680011)) (node (lf 139105067245805) (lf 8781415881189735350308) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1279072873453092876) (lf 1080969473349779472) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 8412670170696942895236) (lf 138553499009120) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 7674638242969750470664) (lf 1876163) (lf 1876163)) (node (lf 3506487) (lf 97868346441776) (lf 3506487) (lf 3506487)))) (node (node (node (lf 110510650499207) (lf 900827137522073616) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318121824421) (lf 7822176178857304195102) (lf 97318121824421) (lf 97318121824421)) (node (lf 8781650092566125297806) (lf 122606285062156) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127639757) (lf 104463000387596) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13892837519) (lf 107215270101046) (lf 13892837519) (lf 13892837519)) (node (lf 1369155862660448272) (lf 918839888374759464) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 8117540287063797563540) (lf 122606552809508) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 801734202898137130) (lf 2007157) (lf 2007157))) (node (node (lf 954846693886673028) (lf 810731505474273296) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216672799) (lf 954865387798429750) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728715) (lf 15973736558) (lf 1728715) (lf 1728715)) (node (lf 115457101795695841518534718) (lf 8560226089090658467876) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 106113677910161) (lf 1135020365459341328) (lf 106113677910161) (lf 106113677910161)) (node (lf 44535120437257) (lf 138552156880972) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 720654015100207116) (lf 7315693637) (lf 7315693637)) (node (lf 3457357) (lf 7674701316454277955634) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 105565197107224) (lf 1466531) (lf 1466531)) (node (lf 5302231115) (lf 8265096218100487585864) (lf 5302231115) (lf 5302231115)) (node (lf 15638257831) (lf 1062937482385784844) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 954870333587488792) (lf 1006739467) (lf 1006739467)) (node (lf 7315267627) (lf 1008908581716361246) (lf 7315267627) (lf 7315267627)) (node (lf 62128917192777) (lf 1004393985898496014) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194319) (lf 936836692953399310) (lf 16175194319) (lf 16175194319))) (node (node (lf 114908697059469) (lf 16912957603) (lf 114908697059469) (lf 114908697059469)) (node (lf 133603213615283) (lf 1008906384169500726) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728663) (lf 1004417077522071594) (lf 1728663) (lf 1728663)) (node (lf 2089207) (lf 1044942876427747396) (lf 2089207) (lf 2089207))) (node (node (lf 1253401) (lf 900818891184865296) (lf 1253401) (lf 1253401)) (node (lf 9371810785588751548574) (lf 8855392018564662329398) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 778319) (lf 81372987424776) (lf 778319) (lf 778319)) (node (lf 3408153) (lf 8560226090190170095654) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 11342766215) (lf 954865385785163800) (lf 11342766215) (lf 11342766215)) (node (lf 100344827939109294114897932) (lf 1135039061318041678) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404841) (lf 7674593209172499939340) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5167521805) (lf 1008913529518686238) (lf 5167521805) (lf 5167521805)) (node (lf 11879669903) (lf 1135020366398865438) (lf 11879669903) (lf 11879669903)) (node (lf 132505178579145) (lf 116009483894820) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722499121) (lf 792721505279934484) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114910844690577) (lf 927851487487967304) (lf 114910844690577) (lf 114910844690577)) (node (lf 134152566636692) (lf 123158188687456) (lf 134152566636692) (lf 134152566636692)) (node (lf 14564368585) (lf 1071972721602969648) (lf 14564368585) (lf 14564368585)) (node (lf 8523833459) (lf 747687701855387684) (lf 8523833459) (lf 8523833459))) (node (node (lf 972865490711117960) (lf 918836588229263376) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 97926681115943859833552900) (lf 954875283671515212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714764496) (lf 6494001586253917896712) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162407) (lf 8560145027595900534826) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3441023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 1135020365996212248) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707800064226900869260) (lf 1004396184519131144) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 7231916387398939181068) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956875) (lf 12483723427) (lf 9731956875) (lf 9731956875)) (node (lf 16040583311) (lf 138550546071592) (lf 16040583311) (lf 16040583311)) (node (lf 679955) (lf 129756533358700) (lf 679955) (lf 679955)) (node (lf 1085498367919587504) (lf 882795697656070180) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5704425491) (lf 1008922875703066708) (lf 5704425491) (lf 5704425491)) (node (lf 105015911276715) (lf 1080980470881976404) (lf 105015911276715) (lf 105015911276715)) (node (lf 614427) (lf 1062972121565462608) (lf 614427) (lf 614427)) (node (lf 139105000128732) (lf 8560081973902582349860) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 10551960982613777399822) (lf 7600959357463881646096) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 6912860231) (lf 139654889685118) (lf 6912860231) (lf 6912860231)) (node (lf 1892547) (lf 1044909887320424456) (lf 1892547) (lf 1892547)) (node (lf 3178821) (lf 7674728336952530599984) (lf 3178821) (lf 3178821)))) (node (node (node (lf 84122371432581) (lf 954870333050617872) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318121808009) (lf 900818892124389406) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535523156041) (lf 950356287794053132) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127590605) (lf 107761535320076) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 26939175854093) (lf 954870335600754742) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953460881) (lf 1080969474960392232) (lf 12953460881) (lf 12953460881)) (node (lf 729159) (lf 1062965521542905892) (lf 729159) (lf 729159)) (node (lf 16980549875) (lf 1044928582776586282) (lf 16980549875) (lf 16980549875))) (node (node (lf 1237015) (lf 8264825971336519286800) (lf 1237015) (lf 1237015)) (node (lf 140200686117051) (lf 1144016572148334646) (lf 140200686117051) (lf 140200686117051)) (node (lf 1663131) (lf 720652915320127496) (lf 1663131) (lf 1663131)) (node (lf 1148553160883421374) (lf 8781695104366632828964) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 123705863905425) (lf 9371900831738748370960) (lf 123705863905425) (lf 123705863905425)) (node (lf 99135164195684672269221896) (lf 1080977173152399438) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 7674485122781442850828) (lf 16443580645) (lf 16443580645)) (node (lf 3440975) (lf 1071971067906097208) (lf 3440975) (lf 3440975)))))))
set_option maxRecDepth 524288 in
private def p33569 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd3e1b482bb069b0d34295834ea06b40d40ee518b8e5616a48c5519d8ad615b41b650f18b5643c28cdc08d20b901ce03f80730045466618583aca32f00d406647d390b61f4a8cac6a12325204642d88110a1d464e39287290bd543de2b090f6a323169426485450b7d463e4308801908220028c6c67d098e11828c5c7430ef5462638a91878b321d7a8c2c161034d1b0634786c0a07b40f489851838b560e5481744f982e213e2879d06721e516be29b849f0b5d4606075904ca2ff13942c150f3871a0db41b7832321e545f630f8656a2f701a46f85179a046008a8bbc7450ebd45d625d8478a2e71c8c39a44c38b26130c2df51718c8e459c2f5516f86ea45b617f83a4a2d7142c0d2516980d206928b3c6730e8e1d6a8b2c603045945862d59160a2c714dc25085b0a2c30df4817515f8b3213e28aec0ed209943be2c490eea2b703a410751598ada16043b1515782ce008a85cc4e1217145568778183105207743dcc7dd0f71454e18b8723071a0d428a8c593098a17028a7c08d0cad45362c0875e8fab21443ea514b8b1214e487781a7229320848a3c8510f414516390871d0bd5450e3a4875ea283143c3ce885b102144f62d5913ca27f1284796513d872240ba89dc5ab219b0e4486650e18b520e2c0f485810ef51ebe87087aea2731d343a585eaa26f0064068513589ca1d2c37a51338bfa195a898c5a90e9e0e543c0512f89c2165c27c512d89c213e2895c3c109e944a6257842308b9449e27084f4904b209c41251258cb61b2485f5039a072069a04ec5a9073a1a743bf409b8136001c04e51238b2a1d7a86bc64721ad4486380870d223f1a8435285eaa23b01a41ff511b8e061c3c2f5511985a60da288bc69d0ef1445618b83688d2f0c5c1b646938d261a5c2f551138a9e06e242cc5a110b1438642d881c90b316cc40e885b0f5e216487051118a9e4352876c5a521d9443e0e580dd03cd44362a5864f0e71442e1bd83a6a2132074883c85b10b1441632786e6a207064487c510181fa075a87fc74921fb166c33e8760a1f71c8c0cc90f9862e0d4287bc5a10e360ddc3b850f5849243ce14a85eaa1e30e3c0cc902ea1df14e42d950ed8a8216442e150db8b4a436a875c3e3083143a620188099012439e42b87eca1cb137429884f10c7240aa871c80910ae1e7a870c1dd0a1a1dc286fc3930ef543763a7871f0b520dfc3bd50db8a8e433a86cc6190ef1435e38f85a90c7617ac3a686930ef143560c881b8a1a7036c08a50d18dfe1c1c2f547b7904e1eda3d3c8570f4d433e2ca85c2a19b0634817468b8b4a1a2a865c71f21931c44863c5410e6943161ee83fe8f7f165c1e084f68c5301bc3df88530f15189e31486270a59430e395877a80bb086c314805ca18300f406850bf8bfa1a1285ec11d0191034e0578582819f033c00480d2a177087c85d50798a2a145c83c50bb82aa0ccc84250b98b2213e285bc54b0caa1cda85ac5832046111c06847e790361f9a859c44908b2160a858c3e5083142be01e8174a15b185431a5089814e4222855c3e7004541861d784eb0779213e29f852c906317fc32b405d80ba092a39dc04520c11cce39985170e751f2e3e5884f106142a632d8682a14f07440e78022a14b0dec1b450a38b361d7a3c1c783000942860e7836c8627084c1a283128f0b1e14002509f8c121a0a84ec03f08ae03421ecc3b108ae0f621dfc3af0bf213ac1df509b88aa11142c147cd90a61f323b2c57d08c11d763ae856b0ec942661d883d8a12f010c19d46fb875e0efc37d884b8fca20de41b884aa0ff086483f509590a61efa849c219008e183c11850918cba197c2c1508f84321834377823300160ca2846c3b1008e183c1ea508b8762011c30783d6a113198414c50878cc21a123e7c7c1083721543e74003842e097c1a2841b00060c52232c51906a9117e232856908bd1f8e42787e2a10b1bbc19550838432011c307822ea10319ac0588298a0ff1834377832b001608ca345c5910a7a1702343c6870ba61a2a83ec793183b216c3d749df93be41fc83e849508fe27d24efcc1d20fa279424189de983b420460d84851839420624e8491182d41fe2518497091630aa83ec9e913de12244ee507b809a185411b50798b4a16f43bc857d08e51fc642087f0a0ef16942a284cb0b8141d62d284e10a7a14b2839c25b049e36e2838c5a50a8e170a837c5a50956108c23a506d8b4e4122835c0a7019141a633286aaa0cf1d4c3a885eaa0cb40cc0f790638396008a20dc6150471105620d8515082941861d884f30c160f62332c6650cc6160a82fc54d037541762a681bc8c73207c31bc8571011172631c85c90c6d416e0e580b2a0b3163427781d71017202c82bc8510f5141562c481d70b62414e3d38857103d414620f8438a09f10ac23d504d8b4e0f8c21184a908e9412e2d284b120930f8c23c504787c641162d284b108e9410e3a7877ca083169425e85930b7d40fe3a48762a07b0b641b7503b9b7e374c12f8dd8a0731ebc42d879ca06f153c0de50358ee20dae3db882710c506fe39685ea836b06fc28c81b486d30dac2c08368a067064c0e481eea06319dc33f85eaa05f07340f4502d8a4e145c0488416a057167429885850b6540a60c481dca04f161c2ce849b204b14e42d75023814a02a42c1502182aa0ca280fc03d0195) (ReplayFast.packedGroup 6 0x498605380d0a4bf199c14c525d808e183c119525b8e861de292cc41f08d1495e2c4923ca4ab0c5c1a65253a24e44b40b983d4a4a31cdc1db862d07f9493e02283d4a49b03a48d3524b847a0d32924c54b0caa491e20b85270e6d49162208582a4871a3c23452318caa1052916c60107a145d61ba9238a2c71c8c39b514b85f60512872c3e3082141ee1ac922ca0e718143995065806e00ec27b505980ae14b21e5c3cb224d415630286070e62149c208485b8b2216fa42bc04309f521560ca802290a710dc23487fb0fe521462cf923089eb138427a48498a9e485a420c59d22951bee2fc86fa907316ac832483589ba4162416c59d20a920ae2c290e4904f169c8ba481b8b3a458a40cc25920e51dde130907a83bf168c0ef45b78b3a16da18ac21706290c4610b8310846f084c11b423b842608ea1ddc3af07750ef61d783bc88d7167c23544f189ba13c2276c4dd09d916d62ce85b48ee316843b841e38b46078a0edc5a303b507862d181e08ee716843b9476f8b421dba238c5a10eed11be2cf847088db167c23744698b3e11a2111c59f08d9084610882228f13209c3c4478590aa1e1240bc85510911f8642a87e08f7721543dd47f790821fda3cac8410f29143e428850e8f33215c3cc415190ae05423fac8570fe91f1e42b87c68ac7216c2b147db8fb620e240ac7db10691fa63ed87e88f1f206c3c745cf90a6173a3c1c8530f05173e41585ce902720b42e74563902e158a3ccc8190ac5143e409850e8f13205428741518f320542002c7890009490630a8239842608e22d7c59d0b5d48fe0c481dd8b46077291ec5390b6316742d8512b8a7e165c895523b831a07a23bac5a10ee943662d490d8a2a316948a851f98a9e47e21dfc031077d421610f9084a0ff0cc483f508f8662423a821c5a92085413e2d3904e846708641194231843208c21e8c3b107a10f5e1d883d68deb139437a415b89ce056a116c219045908be10c822e84570864115424b8436092a2e2c5a50b89170e2d285c28b8316942e045bf8b4a16fa27ec4e109f913de27084f689f7138427d442d876a10b21e9c3b107a50f561d883d488eb169c23a45c78b4a171a1f7c3b307dd0a6610e829888ef169c23b44738b4e11ca23cc5a708f111ee2d3847a8f0316a43c047798b521de23bec5a90ef90cae10f832a865b087c1964329843e0ca2192c21f06490c9e10f8326a043087c8105037832240da0f6c5ab03d9079e2d581e683d316ac0f441eb8b5607aa3bdc5a90ef51dfe2d4877ea43f151490f51a7871e469a91cc7432375462e1c2918aa26b1c9489a5089843a4222840c21d210141062a29040a06716ac81951718e6a1ccc8e1871d22e148de0cc839703df16ac0f7523586ea4822919c3e50a5948c60ed855f08d548be1f184b5083148b60c390258a7216740d49149204948ae2a5864f0e6148a6124862aa44f00d404952258982104a86cc72921b1488e37b8736a21f16ac887522189d6350a90fc5a50b2612f42e051c18b3a0d648e047f9904e1fe290ec6f70e65130e2d284c2a1cf0f7482883ff21ce1fd290dc6030cad437e38f90dea2071c8c88151538322454a90cc1910375485e38f87350e721c0c86b50df8b521d3c86f50ef90120ff2071c59d21dd037606e80e30045485618b919ca42706348c145b38b3a16ca908c5290831483e181820ea41b108c2c984ab08b5482e2628204a413168c0c181dca2cb08648b251878e12461a903c7470e8a17aa902c4af08b51fbe42887eea3b3476439952038bd6434438e8730a3ff19e48ff47dd8e1646e23d6c7dd0f5948062ca9190a29b15b48a651ff8ce617aa867c5a5219d47d62d4869d23e9445e2d49116a3fb16a438f9116a3f71c8c42cc70b0e69140642c85030a0240d28fcc7230e7147de3858732a18707c40c685ab01d612ec0f3857f0d3e11da27cc54309f10e6e2d5839b218547d61ce877c8fd71fec3f551f3822609bc08850498b5641228f8c0c70045412607b904889df137427744f589ea44ac1e38684a3df16942e185bf099e08128f6c06b022d47ae1ee8400a347163c8d151e982ba457e2a0915ea3cf153c39a51e584320ce28f1c7390c3a14b28f0c71f0e69477e0218176a3a70ce48e9833a8fa31f443c3c00510361e1a8eec589038645562d1915489f31c5427c51db8bfa17aa8ecc6c90eb9475e18b8338a053168c1bb9028a3571d248d551d589ba057427851d3808608ba3cbc7dd0f2d1fee42d87faa3a31d248e7c70b0ebd473630c86aaa3971d2434b41ab806a03220d1c1ab0a06068a866c5a503ea43328e3c5a9238d457e270915ea257138489551c9817e121408947bf89c21efa8e3c69d0ef920fe420883ea38b14642958734a3871c8431d8730a383061c8a551bf8e920e4c8dd51bd8e920e548ddc5a90e3e1dea817c38f033240ba8dcc75d23721cd28afc70922bd40be0e685ab205e456c0f751858a6a461227cc4e10b3213e28d8c18d0b5607c40f381bd037203748d8503b9f2209d481d51b98cf219cc8a251b78e46469c0cc82d106a946d634786c4a367166c3b051b182ce01ca8d7c4b320d946b62cd8762a0af138427c50358b4240d23d0c1a50b1e02fc3d0905703ad46ae37b875ea35305cc0b58022a34f16ac0cc81cd03dd46962cc8762a34702fc0eb51a186020e928cfc4230b05)) (q (ReplayFast.packedGroup 6 0x508e07481eaa8430dec1d4541f870e4bc607481eca1c34bc42e185170a324382978c56d0ad60e2c978941d87161deaa0dc38703d950662a284cb0b8d505e0b08ec8a82b0df41d4541383864822a08c5e10d09503e1c4877ea81b0e241d4510987ba4422a05c2f31e1d502632984cd0829501ea0382ab05420acc7225407a80e38a41528f48a80f0a6c1568e269f6f39a41528fb6a80b010ca01c60d046540e60c1903924114ace0349024a21301a4959440d8eea44242d84405881a101429654018c3a186c29653ff8d4e11da9e5c5ff27954ff615082ab1f714fee33e80cca7f3182411953f597424fd456253f796c60ddc58e53f586ee31329f9c3b909dd4fc625b85c4a7df15142e153ed87f23c926cacdf71b2a042474e53eb894a16d29f4c58903860ab40eb505d8122064482e53e78e261d7290ac37924294f96391910ca7c71ebc9c4417d8b3619f422d417982fa002c0bc53e1893602fc41653df82c221029eec0f720994f6e2a5864f082148d691a83a4a7b3131c0a253d786460c5c38b510180120252407c54722e51eb60c181c30a6a05842c690e309e2201c4078c1d0f5a44040ed52698dee49a29eac533086d4f4e1bc90f5862e477c1a683690e0a1c4c87a53d185fe081a002c3bb0fd200129e7c03f01914f360568022a79717f43ae53c9860a0e929e3c5fd0e654f1631682ed0d8d4f0e1c59238a78303dc23d53bf870643ea9dcc37927714ef6330909ea7770e148b653b98e461f5c18b8737069a0cec19c80430c0609ec117516fa2de47729dbc6d90b7d4ed625b869f0dc94ece96d846ca76315a42df53af8e160e949d6d3a30eb94eae25686e2a75340ac9d3d2bd10394e962568476a7471b5c39953a1807642629cfc3b50b054e761bc83a4a7370c1c1d253998d3a1dfa9cbc81500094e561ba83a4a7271a748215391876e11729c7c30126cd4e36180938b86f60e929c4c5850b614e1e3d7902a86d70dac3ba538587f21b1a9c1c3890d521dfa9c0c72323c20e1439c877b0efe1c3c9bfc619227143de3bd877f23c21ce43a6874b0c3217fc2f547d78a32145c1bc90f88fab190486847b78fae1f543db885f90be43da8e5c1cd2395477e18b91cb06760ce40a991dea6fb00fc119537b80fa0224011464d8c8a19342f55379847e0a129bbc3890ef50d3e1bc8317069e0e929bac74f06d94c1606d930504454dce32a8738a6e3157c21e536f852a0dba9b6c0db02214dae06d81daa6d30be41d2536787020e929b2c2651fb941ee033907aa6c7181c1ea5361838640a29afc1c303b90fbe1f7852ca6bb02fc1dc8e18a61b4c340ed535ba3921acc21e53518cfe4d429acc60b07a1414e82985b2a6af028c06453558e9e1e029a9c3e308e54d4639a871d0e4240c4903875aa69f157421e534d8e3a1bd29a5c5170a5606da9a4c67d098e1b9a1e9c04107a54d1e29581b8a68b19448fb53438082182c1eb525987ba49629a0c54f267f194439c533d8b0a14c424983b925054cee0738022a67319443995285a50a13c299bc3d70c0e118299ac1ef01df03bc0798022a6674c542958738a6631c7c39c532f8d3e209a996c23f00bd4cae3d785b0a653022c0da53278e864c9638f8778a647022c0de532186461bd298fc0bf1cf14c76105818d26294c6e28a852903754c6632585eaa62f108c23d53158a9e06ea989c60f21314c4629581bca61f2004411530d8a1611aa985c48124b14c261db8416a60f1a3c23682230a164c162af81daa6070f8c26b529fa53e417a980c6a50d42434297fc65b0d094bf63d381d6a5f7452492b52cf817e4b3a874c3b90b1643a427752f980820f5297bc5a1030e1c6c3c488630edd4bd634f8472a5e711a48c7876ea567060c06d81a5228e4aca978c52b03d1438e87184f0a5df0dd43b8516b8fde0ffa201c403080213ac8b5529f8a9614a42958417253e1cda976c709224d4bae2be8462a5d30914396862aa5cf00ec04a43c78a7e1c341e39126a5cb014404a52e3812a4b860098174a5bf0e7496ec74f0ef54b6e40087b4a5b3481c2c152d788a603328eac6f723a94b5632a8732a5a7149c39c52d180820f5a967c58f0f4e1fd40eb855f08714b3601e80c8a59710942f552c9872e498a963c31b258b40c43b1431b8e4e0c6c37a52c38aba1dba960c29306dd4afe04483c908254af660e910721ef43dc814485b8a7a216a95dc3670b054ae60e681eea56f00dc04a52b5803205d2404c03508b913b640484eca5671ecc3ff8850a5631fd441e86c2a55f0f6c83752ad806a0334955c01101294aa61f18474a54f470c903875ea53f1bdc94f52a5884e1172951c3dd08d54a868328094a53f0edc276529d884a160a94dc0a301a14a662a385c6a52f165494948558336215294ac54722a14a4e2a385bea52303b423b528f81da0522946c1830386076a945c69f08ed18e631c84eca51316242d981c3250f207460e81daa45f023c2a58655245d4a1631b881f0b6510de1dc84ef086e1fdc406528389de18dc40f85b0a1df162c1dc90ef09dd4a060c98022a4ff0e7491c527d8c5a1cda93dc60b07a949e62118472a4ef0f7493ac41f08d549ce2af846aa4e316c431c84f0a4df064c0ad526d89fa49ae846833ea4d319bc3ae48138e861df23c3c7871025499e3578468a1c7438c0d25265847a0ba2931c23d06a9) (q (ReplayFast.packedGroup 6 0x31ec15a8c90aa8b00fcaa2554d85b60a32aa5c5750ae6552610f821d06e10d2e38d834aaa8f33d41508d18aa5b332c1558cc08eef084c3bb552b8a4214949964d6daa5a0db2133c2672a55352e2ba857306da0b3c1b84d37855634da6a3cd470556341a637cd0718de54e46b64d11843a0a642f180229a1f00340684cfd998e0a846604cf79a520a846834ced8dae523467b8ced19fa09446884ced84be09ac6764cf79a1e352c12a8cf6aa8b18341175543807e52326a9c2af0536354aaa0c6032a7f00fc1174d539aa6422468e553d855a34c2a9dc2d506e13206a9d8c81055631eaa9dc2b3055a33d2a82c5750ae653c409c94f7065e5412a98c5a50b5654c410555398c0654e2a7bc5a50a4a16ac28994f6aa730a0ca9a55378a46144c39b5535807208baa99c5730aea0b5c1b85505aa0a54b615e8370aa2b0acca9655058a4616a429285ab2a093196a8a8c6519ed54c6045820898cb31941368d4aaa5f176c342552d856e3402a8dd4bf21061172633c6d70619099e1338c6704ca33f2133c2672a3534be19a8734824b169c2d2840f024a136262dcd2f18b633d41348c6298b709bc1318c5a9a5f34bc67b826518c954ae67a8c6304da34e2a94c61f0495549e02a805105c954962d58aad141a058465a552381b6326aa90c5a90b5654265b895091771547ea8f8d2f19ea0944686551faa3e33b41318d0eaa3f095c1278cf6aa3b0154125551b84e6316aa8cc3a119d5545e291852506a9317662e8d0d18c6094c67a4c5d98ba093c12c8c5a98bb31741328cec8d2f15d42b98696aa2b545413a826919f95456633826b18b5544e01b8096aa23012c037550f8d1e1234672813f1ac535de3478d76aa1b14dc5f2550b8dd21be2a84c3771529541e02694faaa0b0e7c1618352aa0716942d58139041508e60268238aa030d1c6a754ff8d6e184c31954fd809e53ea5bac5a70b522f2c1bb8b74a9f7185c11b54f9838616240eb54f783760822a7ac64f083153ce39c87350c76446aa60c71129814e262989388a9e316942d5820a95cb036c57254ef95fa2be42408af6a9db08dca75c63329d320543e254e5a9ca352c697826719ed1ede2a485c2869706241bb87b70695539e2a78738a9cb539469c826b19e95396131827119f9538e133826d1ba5538684683d500760a3a1dfc02907ee0efc03787e90f21508e1c39422a9bf15240ff9150a9bb0f74243846aa9b7123411154d98a9208040dc542383ee508aa6bc0f7234d535617f94d383fa0e8aa68c6ef065151ae01a811928d5305e24c848d093e305aa67c65b0d014bb62a0859925d94b662cd92d8a99b0f6c346847aa983153c0b8912f298213ea923c54b248d4db6242936c901713c440591a2a99717f43028730a99314dc24385b08157054c0558022a98f14dc2db54c58c961cdaa61c6e90625530639181910e6e06ec205c03b0c02102c1ea54bf8cc252f63048684a97700fc06854b9825a04ec22e54b782c24702a5ad4b51ece3d0c12e8db8a96b52d412882691b8552d66ef82531f2d52ce41f8822a96316642cd9098a95f003400d80c89e7b181c305875c9b7f36fc133825b04e636ba6dfcf3d04da09546df54ada95a52ba79ecf3d1b6552be7b182b31cd552b615582ad1c7152aea55829b05563d4aa55cf5f05423ec2a54ce43068e39da7a5c59b0cfe1d82776cda91dda094c7714e2b9c560a841598e469c573d2c1528e2aa94f52947ac82b31cb1529615282a11c71528e15282a11c61528672782b31ea1527e19f949d82aa0cb2a4dce2505663b9aa4cd499054a0acc7aa54999ca60a8471a549783de081aa4ac009003205daa49c007002605daa48c01d001e03427e0d4911f820a9473a5491854e0adc725548f88a6135aa46c609045d49c62989270a9171e5c41453e38a624f8aa44c0bf022d521e25585bea90b080486754838c1a08b24dfc0c3017a26faa40ce1105423832a3fc03f045551f681192cc9e7b098479e547b84fe08aaa3cd023288a0322a3bc609045951d601e817aa8e715442d8547182ba1efaa37c5870b6151b6020946b8146032aa34c043008e13da9d3d3a70b65519e25f867d0dcd51967f581351cd5518e1ba91dca8c319c45aa545f8c7e1a64372545d8f6a20043d985a301b60f74287855708d5516e97e87b0a8b31ec405f858f25f9515e2ae8468a8a7449ca29912ca8ab07341035453808a05d2a28c56b0ada0dba1b5c37706d64d82a27c2410c55513623c84770a5215fc0f747bf8a7e1efaa25c49d017e3982a24c65f0859511e29f8418a88b00f402084f681cb01d4072814081bb50c406e9063a86207b40f5819720c5510e8c9877ea883037c0728022a87f020403a8022a5f700fc9fc5185a5f646128cac77b232a1df2959c4a1256550f629c85b28f7b084431988150f79507e0fb941ea82b07dca0a543b8afa116aa1cc37d039a0db2a1bc1cd03d550d628c8529082d4e1e9c3923e81cf0fac0738474a813023ca0454338f5e48f2a18c1c9032607a2942c585250949be0e4926ea85f0df40f5542d8a6216243d88c1d0f4e18dc40e81d709de10cc2d852698a62163424d80bf0b6220b440f855f0fea18dc21e926909e150ae3c78832a85307242c15427830e2102a12c74906d94a060e78328a4cf065c9405243892a107c1ee9242886f125420f9267086d) (ReplayFast.packedGroup 6 0x4b4a964a8d86260494a78952c951733e41558d309513169c2d28b85171212045c14a718b4e16942d58aab155e12045544a038b4e16a42d28c0f180612045fc498f9a6e33ea3e7c6990d2a17aa189c98f06261f3ca9894f68f9f0c4c4c78225044e086409285a50b5653c41978335136a1f3c1d88a03025a046c053952b22ae0822501c219140615cc2ba836d2a660ec429186f5192219842f58661076208642908523059e0b5431595390c9a0514225908c940729c45448299138e198464849b58aea15cc291852506e2280c54483512a4226d468e4a898a4616a429285ab073e08f41a94a038ae615d41b881250a4616a429285ab138e280c1a9839e8f9f0cd4197831329e2263c1138219024a15c42b287cf14e20a643308c91026a116ca5d4a718a4615cc37a85a90a4a16ac00e80a7192219842f5824106a60e7ca90953d190d1f3e5388c9105260cbc2b9857506da54cc29183350dea0c4c4c782270432148433082cf05aa0e343e788f70bd6190c31547cf8a260cd42b29127044a08642d485a50b5654c4104952b02ce1f3c0114a71865e15cc2ba836d0a260cd42b29127062653c44c78225043216a42d285ab025a046c053952b0412059c011838d11ee1f3e49d8931116a4ea44974313931e09340928ccb13820a6c6638ccf14e20cbc19a8ccd138e339c16782d705aa1ba46628ce519360c4c3e794fc94e3049466582af19c2270414d8cc7014e42746678cd52112169c2b2851309ee52ec2298cd914e20cc466689c7059e0b5c16a838d198a339464d834508ce2e12538c5130a4a06e4a928cb5024a332c14d8cc713820abc67090890b520cec673835f062e13ac6688c0906ee2e1a4e3c5750ae60db44e34a03824a15d42b985a90b560dc44e3823d073d271e291852506a254846a98d30931f04944c7822f007e010c01c94f71383332c1568c76931f18343019536824b280c17f89c71382049415e9505131d280e0929519024a0af44e094f1131f331c152898e938f049415e8cf69383049415e82f905f62704a788cfc938b34941508d0293830a0429185130e7104960928d54936b0a94643498f998e0a9c150950e91670cc43af41258aea15cc2d48375024a22cc4c782bf1369263e2d481250b4e22cc60185ab156a27044c789db29e22af24c7c9c5131e16a409285a71166300c2d28c0f05f60c0c609848d138e326a4c7c9c1024a22cc4c785a90b4e300c2d28c0f193a0bec1818b03182612344e38cc519b204f462c825d199d271e2b88565026604fc64682b70566357ca8d8cfa938b049445985a906ea15d42b989b586de2ee24c7c5a90b4e300c16382c5057632846928c9d08ce331c09f8d1e91672704549812506ea169c2ba85730b56263c55589b52a422a241b6836f063a0b0415f8293116628344e282fb060629cc55883590d1e353a4e2c5ab0b4a08344e348b38b5622d445985210a4a27140b6832f0046017c03c807314e60c340648ced18f5271629285130376540c0dc49b586ea545a4c7c12506ea148c292835506ee0dd42d385750ae654845c2836f05820afc4c78b8b060626c406d8cb0931f16941bb8b890b4e2e14347848d19ca32bc6b180db027e26c2092c9c106ea0bfc17c8a03024a2a4ca8b89b506ee2dd44c749b586ea2a4ca8b830105f2169c2d58d29058227145388a8b151e1a3c68a8a8d1a9d049650189b513820494549c2bb1a51049617c82ff06ea16a4a8b8a93153e272c2478a9506020be42d482bf1a3e346c684834715da097412f8c5f024a348255ed523057e331a54fc5a70b522f2a549c3752a2e16a42d58a9294070dd42ba85730b5216ac34b836f0576280c54f8a93938a2a4a54fc5750ae60dd41b782bb057e1a5c17c82ff152b27144c74a038aea15cc1ba836f05760afc160869706020be417f8a0306ee263a546c25d04a2097c6358d032a7235aa4c7c5a71962345c6a88a8d15ca263a546c25d04a2097c6374a038b4e16ac50189c51515280e2d589c51aee2a3a4e3cccf068e33124e2cd51068e345a4dac30105fe0dd42d385750ae616942d589c50d2e0dbc16082bf0576271c4da8ac9157a2a3434795011a2926d62d385a506ee2e8c5cb89b50d1e036c65749c78b4e16a42d285ab1596280c61e8ba501b6327c1a38ca8938b16a42d28bd90b4a16ac54f830105fe0dd42d385a506ee27145ea8bc516f21a3c06d9517058e0b1465749c186ea169c2ba85730b521694148836f24c62a5417f83011aea27045ec89c5178a0ddc06d8b79291e31c24e0c5750ae60dd4148836f152a0bfc18085a9054e0a944e08bdd192e272a4e0c5750ae60dd4148836f152a0bfc1808d75054a0a9c93185a716ea31c45e389c11ace271a5e3c5a701b62f1c64bc4a5192d2dd61bb830106ea0b34162951716ea35dc5bd550f998231dcaa18ce0a91f0b14a8b4d758b4e16942d58aa115362a7c15382a51acf123464b4cad80c2045a64bc5a70b4a359c6ba948f192d2a562ba857306ea0a441b785230a4a54841aa85750ae60dd4148836f24c60b1c1628a9518e132762d385a90b562ad460180db13b52a562d385a90b4a16ac5dc8a9517662ebc06d89bd0606543c5da4c7185420a9c1528c9d195a550c638526386ea148c29282f924c65482aa8c281045d553e197836caa2b0aec3154c91992e0adc6ba4c7baa2a)))) (q (q (ReplayFast.packedGroup 6 0x145c28c8352a8f70be41d1546f8a2e14641a846ed8dda1d52a2bc0db08d550de78b8ec5034236aaa02c34d06aa065419553f3848e0d529f1c5130b054f6e302860709f94e6618083ac87cf0f9c20c537980c2052299dc48128dd033605380cc81c3038499d534f86160eaa9a3c60d0461217e3d9885ea65b3ee41558f58a6470fac23d53198e861d82981c4bb0d3e4a4268dc5a707c6213a259c4b31a354afe1f2862a8e4b1c949cc44658a2e1192954c067022d4a0e7e682a7202934f62598d3ca4e30e241d2526d89022ffa931c417260610528f0c1db01aa11ea215c3e30855476e02a80968c73124c1dc86390b61472e23b847b07c6136a8abd12d0a7e49b28aac49b28dd443e10c833693cb124c4f244f58a7e13d2877c227067d43a61fc8116a1cb151425890eaa1c3107c06d81db25b611aa84ec553269d41561c692549f2319c45ed47f98ff2210a7a1cf6105423eca734c2990ba608ca6dfc3b309c614b26bbc6710d8535d67f786d51fe535ae15e82bb06a9359e18e815a9aab39a42758e0682b7062c0ad4d538a2e4d1a6a8c18f00bd353e1f3932c9a9718343ad4d41969a1a3c5a34ca9843e086c1a94ca780a200d404b49f39952329c29644ed893a126424189f287fb13b41fe4d3d8d3e4d4a69cc191264534de19f83370dde0cb2457c0f1209d22b645688af0045231646288c9004534c60c7807b036d34a614980cc9a4b0e44a1b4d2181da347625a92a89a371a7c8364d198a8a12c42e04d1783320e5c0f64d158d1e120c3614d0d8972170428a851908ea15fc0f34d098b164fca072c2fb01c9340e2c493a69a0314cc8744cfd8a6643ba67dc5fd20a933e613594e299ef161493844df8a7e4afa0a8c4df02a132862d48ca089e7182c2794cf58b26521a678c0a7297533b601c947a99cf151c8f04ce1871e472a66ac5310b0a4a0a3bec18d0ef9280e29e8a0299a31524a424ccd83f64382665c3352809331e18f91348ee71a3ca2b8772998b16bc24f8823107e1b1a3bec1f322c11c96394872522721a4c3be484f89c2213a65ac48707ba11a2429c41f10a532c60e685ab0e92166c2c14caf83e206340de910f00e5329620f94dc9943138c1d9854f0e3e14b264fc3892471327623d84d099371c2c3ae4c979f960a6c7f44c9185fe0e8a643c5390a6a2582640c2ff075931ee295873698ef254c338897298e314f42c8912698df0ed41d984b901da11d2635c0c310f1318e2a38c5f8b26170a62ec71f29cd31662608ba4970b09fc11748199b7e2e1440c8f4304ca370a61ec3b10766153420b4c0fa94652825fcc00f003a03240688bd9898e05f25e5c221056a52621b0c3610b052f1e3a48760957b1cac55e4bc58e92160a49fcbc50902124c49f4bc59296121c49e417d87620ed40be4ba587620ecc046854d08252e5e1d883b50b3619f42314b859b7e37647af82531f212e0e1d883b327b52dd62a791fa95db0a048e94ae585025502565c54109ed2b262a784e307661c8c55ec1910a592ad69f181dc91af250c92488d6955f1c2c54fc54f23c12a5649483b9125d2a4e0538298951b419c1b6442b81c210ac23a4a8ba99e1a0432e8778886f0f742c7853b0772058427790ef100e1fec21b4a8989664392538c68d0c5a1b7a501c59109ed271e11e838d06a913ce27983d6936b190c98c46638c32198c2f547bb8a8e1a5e38f90f68a03024432a828e8697154c2b091548627157c280426787ae116a11bd54705360aac678423586f64222108c00700220332015c1250626320434b834b046a552c0158211151a54b40968c5d04ce352c30f829b05560abc18f824b19e2340400b829523b5084609283130b4a16ac108820b2a590846092831319021a5c11a85a515fa169c57c85210a2608444c7848d090e2bfc57a8aaf011a53d2108c1250626320409a952c805704941898c810d2e08d42d385a919ea0a8415a8d191a7a26d416782d505ae34346528d410c2e013c4e38c6318ba00ac5818af9046e1a3c23387c115fe263c3dd86d5042217cc69c49c7824a0c4c6408cf5054234644da82d71a820b546528697046a169c2d589c714e62be406d8467132204c44c749c7824a0c4c67a82a11a3226d4167951e936b04941898c8119ea0a8468c80a70d2e0d2caa582350aea15cc1b68a8b063a2a7c4da89c7155e01cc62d49c78b5216ac4e2c9c5160526d60928313190233d41508d19014e26d24e2ca7306ee2b8a1ecc0410c0e0f624dac125062626d464081ab13891a5e09283131902271c67a82a1056a346434b8d3c938f04941898c8105560a6c1578cf11a021a5e844838d0d2d08d609283132a5a0494189834b046a26d4a9889c58a4a144ca7881bc936b16942d5820d2a590d2e2d485ab073e54845454235824a0c4c55a89c7136a087c2d385a9063a2a541af8235004624ac49d8a93051e0a1416d89c50d1e1944499423586260494557808b024a0c4c55780c5136a0c3c2928513050a08d40de8135131e280c538834b15112abe2d285ab155d2ad62d285250b56144c01e808103762abe104952c952b26d418f831d138e087c18981250aea15cc545836f014e0a5454f8023152a02041208284953f16a42d5893b116a0ddc47b4a95804617ac01e8081067e17fc14749c78626049403a9378936b0c4c09289b5138e0b3c1428a8d1527) (ReplayFast.packedGroup 6 0x2dc0375637804e17b421a963587f20eeab19c0fb2bae2f9c2518c0aac6316643849142a363133c94c4cafa3620724657503982c240e2b17c1910e460b7ab16c7430d524c928f0c17f0a524782991c0f526454a7e0c8872319510b7e82695b705ba0b7c1aa41af835e06b494f562b8c92190489c5629897e193c33e86dcac3f2ee43478bb4ab3307840ef85032b3157063fd8c1d2b814c862da85b70aa2587a96dc48f24e749cc40e92daa38f26d439c43cb8e1a15041e54d4f80fa353a686c1f91a1933ee2a58cfa9a130e248e3415b839e056a393c7272641329e2998d08823304646534d318a9a34c2201c53b0805202e2c6880aa8f31384a3c545d89165172871c53521c5439e23f90e6886f120c21b54738a6e128406d9472ac4f1c2489555ef8a8257bab12c0612c47195420b5621866258463778716abdf1c248b952d38a2a4b4aa2bc1892bdd4b6e06d848f2c2216dc2aa855109fe077c96d9456aa7754ec1b6561f8a0655e2b0ec5550b6955e606d95790445586eafb836ca60b036c24796110b6a0dd440e8781183a1fec3469304ac331294b0bd2bd2c0951ce1ee9472ac2b123c93956138942531ab08c48f0b6a49cc40e560f8c820f9420852a19be20fac950560d833a0fba9aac39326a9582e3068716ac1318bc66256078e421ce2b02c81d0b691ebe3d785b4961326540348b08ac07010c119560184820a32affc6410e7145268a481a4abfb332ca508762abf70c841a855f9876a0ec42314eab9bfe042475555f789ce139419455e18d1e57823b9c7750a121dcaafac6f7105502ce14980b2abe7018492455aba09a0b34adb532388464c8a7cfd5ab1f3e2fa2ad5c49f2b5557b603395ecabe3129483d434b8a72060c1bb871b274e0d2c2aa9034abdf1c6c81a512f8a8244baaf5d58b2bd557b61ac81a8abd7190c325906706de0db414a831f136957a63238732a4e71fec60e80db03c2077c2859272abcf0aac7bd55e58a520d52215c4b50855578e2a6943503750d5e28c8356abc31234361539f89c64e7aaefc4a50b6d57764e6848f17c5575eaeb89cd094a2fa2aedc46308be108c26c55d98942121c4e855d78942127c4eb415b8642056aaeac24720a9443e10f910eaba7276427c89d2aba301ec82f55cf81da12bcae6c42308ed572e252848f1731354611f8d50ab930c0c0a253a588464e928cfc5a7233d0f361e684f69a7b108c69e530781b64c1aae3c453089211caadfc52700bd4c16adf9304ab8b1f844175305891e4c12ae0c0db2b81528e17994a2ab870bcc6bb55c1a60a56fe285846cab7b0bcc36355bb8d5256daadcc06b080156de21184a926a556d61c99194ab670deca9955b187024da208ac069022951ce3da8c1d10022074a39846aab5f123c2c385b1103a30743fd930ca2ff17ac833917eab3315542d8530d883e036c986518d8b3646328b5c48722d653227cfc49f2b3137a66f48f7704a63e7a829c58920a653e2ad6c2471aa156ae2468be2a2f3147c0c79178ab53070c91f526d893249b2988c51726214b0685392c0ab4f48fc57155a582c213c2ad1c00d003e05d2ad0d02301a1567e0b0933c8fff1254921868f083e0f743ff92f30ab2143aaced12d09fa14fc846559b8846039a5f0c49f09322f82accc48717fd42663039098ab2f0bc4a5155959e0a0a9c79a55939dce093c77955918772253aa82c23d2a0913ce02284f2ab1f127c2db47db8fb61f12985c3dd298e20743fd930a8df700b437d4d6782ce359a34dc54d02de1a6aac6d4b30d891e1e38a90b882c7058c3c3558b843e08741b44b2b80823cf484c4b299652413459551a58e2a46928abc59922ad4cbe076932eab1315ac3bd558783aa3892ac2c0e7214d560e06f8148ab030f7423f83feaaff0e4c821405980b2092aabec6070c0a449aabdc03d02ed55e640187b903b5445e2b59116aaef176c3415575879a1172040c081028155ce0d08ec8aae30144011556f817e0ee441a5521977a54845e04d67839e359a99bd33708b955b6262868aa5834b04011556b898e117aab4c4a1022d1a6e1e49065288a51a402445a38b461a6c25b85690ad611cc2938778a4b311fc92c41b780c206daab3c4ab0b815596265868aaac715242e05513837a06e41aa82472a2545ae8b58820aac317ac33a955f884a0a54336555d899a1b9a984c3db2611556e2409274aab3107ca9e55579cd6377407e8eacaaab0e3411e82fd05d10f4630383d0aaa7024482f47138e261c142f5554b8a8a12c42df466b8cd610b2aa3c48520a154f6242846aa7270e4c9c950b98a7a42e2a9bc54507c612c420950ab876642aaa99c74906de0a5434255318f26044aa95c23d20a9447624b911caa4b14f4a22927aaa47181c2fe8410aa430ee45e8551f8d3e1b82a8dc49d01824fc6338843c8b471a6c25b93f120f216fa282c5a3083e036c24290e103b614143cc87b0aa3312e4073551789721a2aa87c7130e0a447a1f6c3ed0c5554161c682e8aa0712d483655018c4a0a32313c627049552ae10e94aaa9ef157421c54f584fe5512a78c19106a9538e50c806b12f94c4e0239312a99f010c11854bb8c0a421aa51c6710d8d528602193f8a93f527c19c548f82aa0caaa43c5d90bca1a1293dc53d217249ec50154118baa504221fc661053110ee21d8551087d455e38a9156a90b)) (q (ReplayFast.packedGroup 6 0xf8c5c7853b22391ea63d587f70f521fbcb548a372a8e2e4c8958b8f0a7601a424590c4aa8f163c05f9546a5bf1c7c96f56c396f62e2c1be96c325715b1e5c9912b171d46a68d4912cad8b16642c156c38dee4712b60c1ff21b55afe05e8112ad7306341c892b8ad6f02f48294caf8a9e32bab54d6af17465aa45c556afad6e2e2cb578b7b03fa442ab57cb7b136e5abc5c784a12d72162440d88290f2e47b44ca8ae8a3db0bbc8f656bb810a06eab5cc0bd136d5abeb5d854d2d722e9c5bd837b074a0bb42c485b110521e5cb5780bd105a045c0ae8061164206ec2958858a0af1c4482b56b9ad7214dc2988b8f173e5aec5d3962725da457c5c996bd876e057496756b98b12207cb5c89b710362e3c2da96bb8936572c8268b92ad7307f440f85890b6616d429b847d171e023417f8148ad5f070cb578a8ead6b0da4b5a836ead6f2dec5c58ba706f61d241d282bf06d251441b7875f23a25ad60e794d0ad6705748d156b186ea5352b57c77d16f55ab6b2585b4ad574a943d256a999a22e9a87bc3890a9e43da980d301264d55a60349568862710f484e8312ad4f03a469256a58c021cc2b51c527082548d60e19234ad43152c20c54cf8c1a533c1b4945106621bbc849935aad3f1834a6755898e3e56248385635843e086c1a64fc38be258d26f4c2211e8209846f44221844209b46f44dcd9f860fe46e64781873a03dc3c0857d0b0211ec29481eea6e302fc9b8882cac231c8c2a791f90e6a17fcb08569dabee160a889c18b02ce444a43fc31706f2495443f8368ad37420433080d305311e1e38a85990f0e216c638875d0ebe05cc303844b0e8e0f548c88684ad33166c342569781fa0692b39c4d7225613629e2cc9b0e660eb433793c4abd7087c10e8372aa271394195545d8322544a0f1d45d03c55716ae28aff05e62642ae2c2ef05e2275aabbce1301fa369255ec5a91579559e0c79058a4fb1744abb51798436087417250e3831645e23d1c0bf1c010e3e1c790fa8e330f742cf853b09ba05842c690e3034a1bdc3ce87a310221fc438c927d23d550be2a083d6a7cf15042cc861aa6e7002c196534d85024592909c37f24712a3633c93e693ff539c2ff8a9e93fb07c490949f983ea59ca4f5c54f26e5274e2f590670e060c7c9a643bd805217bc1fc84eb077a571431a49c383f650ba284c5090edd26ce3918350934b06441a8499586f64da24bec5932acd21fe15d83a290fb270c4e9887f10fa26944be898986f20c5c92a836904920a5488d93b88faf0de487c819124aa1c8c18b87d722e60e9c39c870f28aa187c546497d934a25f4399870b13f925f64d989eb12fa5a344fc89d3134a270c86e89ff10fe0d2c4c4837d039a57ac4ca83592382075473889fd019e27ee2cd91d093d7270c4e989a52d1a27e486e89ff10fe21f43be89890b124d8460e89fd103a1f748e889fb0b3627acb4ac4990b695a4e8889037006e05eab48c72306f206441a8854f22e647e42ff93d6ad1f59e41b8568d934a21f443f89fd2d17151c2ca8c9b0e1659f430d40ab815607b2b44c1fb21b51f762a787dca1f31c8c87c50d7a1ae1d2c9925687abd22072b42c39106d9186e3af87330e6a186c90356838a3e14440dd5681859a07bab3fc67b0bd545ae29b83dd22d549ee2c8906524f559f638793c6acf706648adc1e922b607bab3cc37b0531538e38f877ea7b74f6c27e912d08ae14fc97c4b098bf2212a4f0d4e3161201b403389e0a9c7538c52b56778c020f5ab3ac43107ee0eeab39c5490b8d212e275906110961bf2253c6b108ce129ab38c137019d59be2ed865680bb187c02dc05d0496016c296566d88f61352b35c0110012025ab34c1011c25599e7878ea301fe3892a4cc0110012024a713d499056e0a9c713433d8dd61bc419e5665825e598e01a906a82cb053c0b243158dd20c52b30c009045d172e1a285caa8db51b4a358412acbf132c2a285beacbb07fc3db55c18392079aa98c0db2b8254c2986c2010f6d4a963fd8c1d03864c32286c4b90a191a6e046854d0b2e0f043df84c10d36104c0b490ab018a4a92b2dc25304ca3e4a931d26309b559661f28416acaf10a423d56558d6e1af480e56538d1e57a2943c1c3250e16d2b28c58929f21e9c40f85b4ac9f07f404681b4a0ef07e483b564d893603048c7964ba916044a2e5d0950f9a08e42e58314837b12344d140ab8a9e06f40dc8051006e02aab24c0392c8f180c1185645ac8a3fbc35a8feaac8b1ae435b9012a83706340f9941aac871bbc1935641831a507aa67c335299d58fe025802701fa01bab1ec5f10eee38d61dd87e10f8138a671a8e28a07b07343a7903ca0af150c82b563b8cd20a62b1cccd719b2160ab0ec723138d57a63fd9107044556661c183a6aaf31c8438e85eb21a257a29adcacb0e2d38d615582b505663992714ce35055e0adc7144e359ec20ab471a53218e86448a8c7c587093616d22a8c83b10861fec41285b50b6e154427f8468a1cb054c0ba4d0d8caa0244872411589420452111c46d04461424961450d81d634340fc85690ada11d4238c52903cd11be34f95ce83c3123cae0881d2c3a4c820efc1e103be142c286855f0ac211bc8c784708f872074acc4785883e121406d858f017e070c0ed95790f621ed43fa879526b502de1d787c10f861f843c2878f0776) (q (ReplayFast.packedGroup 6 0xa7c70f8e191afe4d3413b85f71c3a383c70a83f90c2a01340d080710f1a1e443f08815077619c43194b99973238441538e1ea08b3b6c1538ee49d0f13ac7924def856a0a847804d2d8dae42fa695cdab0552368a5c2c0391709345e219810b13b9342e15282b31db534062f08716996b53a431a4ca5854a3c125d3c2810e652e8e79783f91e412e7e1528efe97330adc1528f008563033c15882ad05363842158c0cf1dea0a94709429d853a0ac41548ef4853b3c0414e8f0c853f384c70f829f1c212e4e0778838938f420c27d48658322271a111c7b910ca1ed440080db0d1e088a5c7c54509624ec49a947ed8fda329a5c5c0e91a2d2dee107820b031a4ae2590d2670a5920de391854f23f220c439a41e383121c6c1bb81e28fcb0f74245846c8b9b0ebc2fc83bb0fbe1f9441b86f90b9a1ba40a8c1510f052ba6b439388951f153c38f90d70e6128de6968d2b068a342a18dc745063526de9618cb4905b05842774005974e00144168ba30b2a1ea45c549058e16339a416cb8b16f600144168a8f120707dcb53482dad5228dc8b780049017152c20947ed900e1fec92c47ab8e3e4b723d4c20320e11e862c8853d0e2231c4b5292528f3f03a406e944520ca05023cec365257518c62cd91d10e9232c41be961a822b1634ad24005822a00144db96a9146e18c45d185890a72128424d80e3171e2e4c40f86372b4a2e7cb138ba68c63045423e9297174d142e2ca91d0822b04545c543ff82e6447208ac11516f507160b08535101504560e281150a162a3c3cf83ff136e5aa451b80690f390ffe4db96a9146e00143d68b9f022a18c43d987b50fde451c3ca83fe8f3f5aa451b853b0f3b41045c743ffad5228dc0c181a502ba075450187bf02220edc5c780d501b60ffc9578b988c6304544db96a9146e00143d68b9f0b2214f40e1818326d6076c5cc80d509564134950906e838b26dcb548a37000a142c54787ad173e070c0c18115172602fc0e28b8f0a7601a43d085910a7a057493d95251b25071e05f92a50f264db20e2d6a9146e26dc5c9850b151e00143d68b9f022a071c0e2450b822a07ec8b085192d95045659080052d5228dc5d185890a72495c40f86372b4a2e7c08a8b930c62142c0ae84208c630014b548a371746162429c9257103e18dcad28711173d142e00296a9146e2e8c2c4853924ae207c31b95a5173e04545c985971042451c3f789b722562e3c03481a50a160ffc1db85ef8a82449a210c711225d045600296a9146e2e8c2c4853924ae207c31b95a5173e04540e3c7111641068e04a8df0822b26dc05f842f17460014b548a37022a2e3c26d80691d0e4ab46f74115800a5aa451b85890a72495c40f86372b4a2e7c4db853f174e166489696bd224d0016b548a37136e1bdc0028a8f0306070c08a81a300d22e3c0e38ba30b12495c40e881f183a1e9c0ed80fd0302075c5cf815d0a7e44b42cc8ba6838f26dcb548a37034601a45c78061022a001454786f7038e41045c941c783865aa451b80bf038a2e7c0b08535106a06041db87a52a6e4a945cc41c5817e163c0e196a9146e060c63890b9076e057496791a30f621eac3d481db0fee2e6406a8439083a411a0d1c115000a2a3c0e196a9146e060c37b89b703462e7c0e28b930b1e02fc0e38c7121720edc0ae92cf23461ec43f6879f0f561ea40ed81a50fee2e6406a853b087243145c7841d2089071e4db81c5172604540028a8f03865aa451b8ba3040e495c40e8829183a1e5c904948906ea0bb41d18b8a838b26dc0028a8f022a068c5cf96a9146e060c37b912b171e14ec0e281a502ba5b3a0e2c9b7000a2a3c08a81a3173e1bdc89581c32d5228dc0c1879d228e3074410936b03b6495c5cc80d5174641bc25590b907d64adc6f841a383865aa451b81830b1a058429a81a50f3a1e7c8a38c1d0f4e18dc410936b0302468c2779257173202d45c983b71746108c0c2c5930956117208ac005151e070cb548a3703061bdc4db8185022a2e7c0b08535034a1e743cf8c1d0f4e076c0808180822b26dc37b847d022a216c5d1418583865aa451b818300d2042c0828b8f03b61ec43d38181173e04548958ba317265acc85c41818b1a05840eb40bb8caa5a82002c00508fa5b0c4db8b8b174e02ec5d1859503f6171205dc0f72b95018e23e9296800b02ec5cf80051746018c5c581fb03022e3cb548a3702c21bdc83887330b2618b46808b9283031514b654063936e1bdcb548a3700ce2ba403492d5171d0016b548a3701762e7c29a81612d8603544db890512064e2466a88290bf21e5c0c080bd022220b4032806900c607140e3800483035aa451b89b701762e7c9c488290f2e207c3fa81610a6a1634b6180d5017e4dc4157811281775b0c06a96cd01ee02ea08ac4a109365b1a05dd6a9146e2e8c29c86f7136e24144818b992b9659cc92b881d104220a43fd87ef228e1e5cb68815d194a2e4c8958b8f00d253741ee91eb022a04440d181a5084211b413885ef0c2618c405d8181030a4e5a652d6a9146e495c4148797103e1fd440e87fb017e107caa3953d194a04441db83db171e018429f8412ada35aa451b95cb24ae207c3fa881d0ff62e6437b96cf1726551c65283b7171e14fc27d56cf8dee44bab66c53d17165b2e5d396c983f6433a88ec16b01dd4316b548a3707b6) (ReplayFast.packedGroup 6 0x36fe38f809c974b1bdc6734ab58762003c0108a0318e205d6388817492b31c8c4ac495b8e92256a4aec5410e4636fa495c541259121ee43d892a91d71c44475495b8b5607349cf48eb8a864b0a43dc87b11d525662d285471b7d255e1419648922737bc822487b90f6244a4a5c38711fb07dc64848bb83ee2e2a44dc1f72b32466243dd4eb12ae43744ae895b23a216542cd921512b2252c47e8ab511360584934887b174a22ec0fb9370974b070ca169360956b23f44ac877d1176070ca398189156a52745d2887aa9d70ec4976895aa9d31c8c2d581991b7d5276a4e938d1225527607d800f003a032c4a580bf12b2126c26b8e88974b11f45d2893ea8b3070ca2c935ea8e725741bb88fca86f592c2d854298e9246743b054218b32449aa0ac5930b7d504609a80cea10b16542df46ef8c1a58820dfc6ef2c864214a028021037d4f16021822e973f1c2c9e247f7973e38723f5c0ff1afd11ae1ee83b9083e56043f5846a88731fdc21c47cd8f9a0ec497647cd8a821f328ccc70b193646641d6967d0e66428c18293b3a15a474e8f291d2a74300840bd525f83ee16ac07496a72846507c17f925f0af6072c28c852b00b6176c312829905cd497e0fb80e92d4e508c17f82e105d2072c92f539785fe087410d80e9070e0b829bfc59b233d4dc60e6874906fa07ac1b782bf28294db6246868f15d14cfeb64851922c142ae20c8415078a42aa971c54723f54b768be820486371c1418d52d58e464cfa967c57f08b54b2638884faa58705c427d5119862e446492a52bb82e2108295bc18d03e244f2957c71121711dce88387fb0d1e12443b941c7890a071a956c7f308794a9e0c680e903cd077e347822301b6077a89bc03d226e05da950c161194d48260fc91b0a2fb066439192c8a2f30f7434780db27664daa8b4c4cf252d44760e196ab234543162a391910992193c88685910e66149c86250f78a7645a2873c5932619439605f8df6a1af51a4a014015802a006c07c9178a18b1044b50860b27410ff629983b908fe0f741fe50bf89ce50a285ec0c72ced42d69a0865105fa55e433986950dbd40b62b5866c87570e041d547c381b651ccb0a87c29fb31c8431d87389f1f3e3c7ec8f95049e3d927c7cf8f1eba095c7a04f8f84a2098c7c7473b8a5640b4048873b20bd0dce14a837289e7166427092ed0e12457c39990c70762180402295a30a461c8438e90e50bd6481c27950ada93a0cb419f800b2aa12bb65768338a1471d148519410a0c31c2c9d64fc38e163f0a01bc03725c5407e051901ea0730de41d34fc3a75a0eb277ec1fd23313be60168fc29def0e141aa4eeb8e3e152cb1587389dd307f49a74d2b8a0616c265ac4c108c12e8e38f94e326fe1dea426c71f21ae539a425c71f21ed211e1dc90e6902f070c29a90388fcf14e40c395ec8f9b4bb438485991e7a4a9a3cdc30128411e0e00e802103a64e7a37ec49b20f51be6a3b94830eb917d6034871889e742443ad43bd8cb61b343424315808242d214fc137089a033a11cc2611dd5059609780ce80070984001407190221e4a012c035025e4d5a000c2a70001000e30a83f9005a17dcb1e87770ce253aa000cef90cde0a7c76d816507e201c477d85f7004a08e47818b99007e5504117822b1dfe17441de8ebd065e3bdc37486f9108e213484a87cd0fce000c77484f30776000401683151b460d04a8e44f38cde01c477d8b99055e3bd421784312ce23bf21dec031109508e6306822f007e2e62012c0711df605941f8829f1db619bc12682af1dea09fc13b8da31dd200b40268239217a009211cc29f1db60abc77a807104fe49240b2414f80624182038c29f1db6183c0388da3170a1e0a038cef9053e3b6c023860f0466420c126816507e201c47818ccb06623af477b802903420abc0a78ef504ee3ba4026881680e30a7c76d908300e23ba413b878280e317d414f8edb210609340b283f1009a08e475e8029034201c43c88815055e3bd414090ad1dfd0ebe0a785ca847317d414f8edb21060934023860f046605941f8832f1dee0abc1a28ef505023bfc30a8cb52481059614f8edb075e368c3c18ba3049a0a0413b8eff1dd23be42f68615077a3bec307804707ae08cc27481651e0613cc1978ef7068a1bf411c9095108d13ce023860f046605941eb912f21190596023860f07ae13a427983311d7a3bdc01481a1029e05942e5879a877b1e0c14f8edb17460a0477f82771dd218541d78da3009a3be4126802d07f234ac1de8f03217b332c1988ebd1dee06840a7881780e2172c3c543bd87f217b41de86351d7a20bc19788172a163bda695c66f053e3b6c3c18ba3050200943994ba3853e3b6c3378ba31dfe55045cc4ba3875e368c14f8edb21063bec33783f91746332c77c82750eba2c325d1c3af1b460a7c76d90831df60fe4016866f1d7a2e64425d0831df617dcaa2884b1e050ebe1d78783855e3bd21d7c29f1db600e4337827f173204bcb3580c8853f19bc6f7429d84aa185402794ec842b09f48be40a1814642f2012d48319961834a01937d049a00940238039053e0a74695934d04ee42fc7808ec51e422e8c79794371dde085405083af0c2a0134038878b212a1e0c11c814f0682423c78850bf85523af477d8eff1df23ba41fc9637034201343c6c7e90f2201c214fc24d1c06))))) (q (q (q (ReplayFast.packedGroup 6 0x542c2d8800f004205d40bb832b002e02541da84e30aca2af465881a70d5a13642e688cd22f62502466c1871042451c0b090f7128d173647c88ff00d205846cd41a7801e00840bb8017012a069c47c88ff00d254da0d3c539091e16b4a8585b11042451c40f8637103a061c29c859f034e05844a088ed07ba01a496f892b0e3631b440841a7830e57b487b89451282235408a8651243901961da84e30aca2af4658853910f6123c2d683b10766152c46e94e92a1616c4410914700ca0014b1581872bda0694b1288d880cb14e443d848f0b5a159455e88dd0a9653a40d3950b0b6220848a3881f0c6e207488385e30bbe0cac10790dd0d560df4007802102ea05dc1f883b509c632c421783b1119a1a3caf480d501b2035c95c817f2c56259ca078ed3034a04544db80650ac21732466c539076225a44848161022a061c8e086f7034a57cc46d41a7957a0ed42718565196214e443d848f0b5a003c010950b02ea16c40bb8821228e58ac2a594e907620ecc1c8913d1d8205fc0d281a700c2019c20b86550bbe005c466824b15d30d1c75d4abd865616b443d800f0042007400b80f902ea081c0bb8abd282e22f255ec0db1d451596195887b10e2123c2b281a3121e11b44109147157a224c29c8ae91162036c0c1928895d314e42a583b1076653a447a81870fce233c32a841700c206940ae968702c2245a55ec87b065621c42b2891d091e11b440e87fb183a0ec449092ed0b36245c55e89230d1e4c1c3b98ae911620dd406a818d03da07cc4864abd8b5a542c3b385a90e3e51cc3a193052c3526de347871b0edd11b61d8938917b1068e2d6891d10f621c41f884d90346224c236881d2c2511b61ee848f0ff626dc2368abd121926de06a80db1162506c48641a387e221c4247800f002e067c03481a28acb0cac43d88dd0aca243a46ec4bf17051596438890d0b12206c41087ef0a6e0f7424783b10aca224c46e86f7136e057467b8bd9922e4bb449049b78b12206c41087ef103a307429b848f136e47ac31691f918ba539c47a89231aa64d840f988b0936f153c030806b0376233c295934091bb1ccc99c862d2b72233a2b2c589103620843f78537091e067c034817523d6245c3168161243a33da195c56506562f64490432b8aca23741958893001e00840ba8177122e05844db8920957b1a343478e27124526de48e887b0bc6177c2cd96231246241e355967691bb159448643418d1e26da195c565121a159443d854f0bc6138c1d985df03fa23741a08ac9157a34e4491838106561ab434786ab19c923762d685652a16316447a887b121e121c29b85b1103a307446e892328e63284a068ee9116205fc1ba935e91bb14dc24385b1103a30749b096411161159646e8907159215940c88c590e460ec400783b50bae0e3443290f906aa08c4a6a8ceb2972234c62d8c6506060852675cceb1591241e2d6964b11ba241c1048ec385fe4e72483c00f21be00840ba81772d4a237443d85e30bbe241c26386ab1d865274451896302c224cc763887f11e152763478ec7293a225443f888ea93b0584497887f11d93b0e45391dd06ea324449d4907801e437c010817502ee16b4b52950b10f6178c2ef949d0d56592440f88210f4e451c483848d1d863cac3479643114d241e451890712c552760ba85ad2a162f649649649103e20843d39147293a241c4b3549d912e121c79649078a62070c0c1818102c24a240d280b501aa01840a148f38c5e47aa46ed6a521be21ec46e89750b36474447948dd8b5a542c46e81c306ee340c95e834b270e14dc40e949d18b253b246ec9070b36474446e56a5ac9623242cd91d1115505d61d8800f004215042cb912702ea5a1e2cb8acaac97592cb5356778d1e3b62b25c1f7076a138c6588936ac93038ca4e5643925623ca4e1c1cd1385588e2d49622ac6f2204450800f002e0254269894300d23632b15c15d02c21efc4b3561bac36232ab11d3c32c3558861c094d491e323c434788f2a5e307c40c692f0ab2356444b052f1873a4bc2b0dc7430f05572e0fc9294911b554444655a381b63ad274dc1611d3556665018ccb18e1560603495810a96249aac0c3b1076601840349623124d5546034806711a954f616e81eea81f03ec0078021002e241ca7485410a96259c0bb8095281e54de0b08d9e8c7314c431c551d870e0e92a07c8a500d2251a9fdc00f0bc600742eb8c9b0e164fec99c8733053208bc36a8c0ea02f21ec2f185df0d5a1a3c35584d7202d24ae1d8815d02c224ac4b4534f903a4cea1d5c2ff0755389e38f940e97972f2c713532b8ad64c928cdc0910caa30f2199d32b26bd0cae0fe934f0a9e179c01085df0bae00140c8872322220d448cd832b0666195c39b48c58762003c010801d002e22f497688c4aa1716242c68deea9db0ec44a092ed128d50360fe85df0bae317432b830528194e86165877aa29f07f41d8800f0bc6177c2eb92ed0d0a326c9d093291aa606d48a794e6a1cb036c87245f58bea249a282c1830a0953ae494820310f1532638f9116972f2fe45cb549da99216d444b847d091a2e0c4515473831a3282a16c3b112c64bb44b953ed89922e0a9cfc4c3208225129b8c879110a130e2a384c2a59313345c152c3a7da3cc28ccc3b112d24bb44ba4def876237ba822c68f1d8d37be4b692ed12c1) (ReplayFast.packedGroup 6 0x1c66295817f0a320194450888110f644344a1848b00d258dc38c817512c111b6032832b1102246486e896f06fa21ec06a885108da4e344b54851a1ba25bc34791a112d511b61da84e3092257a441d95c312da32c44a7432b80ca0cac48c890312610cae0fc90db2d4e24820d1c83b1a2901960d1832b00ca2434490889b11c1019603281a3065611b443d885109020734b538391111d21469268850911f161c2d681f103ee16d444a881f22b618dc29588e9111e4324497488f8a72058408a933d23821bdc49390b711a521460e6942311ed1546af4960488db244448189288657068c032887b001e178c2ef85d7065611b42a889511222123442886ab12aa1a3c49482ff111e207495e95e911f60354a828685292208bc714488f8b1216d2428c91121ba24a22a8c06503460cac43d846d0aa224cc42888a3229e25ca428c4810b0e48f440f87a70386030c0c0942c8aa319c443d84810b0e16d440f87f5083e030c21e446d90f60ec400785e30042177c45888c1116a437435588cb0d1e232446292ed229e222c0bb81611db10cae0d1832b1162154445a432b90f601940d192c9127e0cac2cf846d121a55fc4288927125224ec47b83dd0a6e06241bb871b2676207460e88110ab648fa428d2c9111e060c29c819f001e175c00b892712520f742c3933b103a208460e87fb0fde0c0c42880d52aaa234c04c822f00da47ac81288a984e209ac6d9488fa592003c2eb89271252225429b8ac903224cecb0e882106060e3446987ef21f208c462d94e500c218b48f5446d86164b24447893d08da243a447c30b0a6e1544488933b103a307444792351125223e18594d307020dd4ad488f48aa30c2c9c5446d8b0e223a195d2c9127e21ec346832b08da22e498588b688db4b24236893d0a6e24fc2d6892906060deca69950b113215442d8446d8d1a4b2449f887b0b0e4c2c236830b111f0deca698897247a154640e8c1d246911b6346930b259211b427494ec88db1a349648927125e496498793888657244448781a78a6e49643fd934e8347019443d81a703460cac23688c90aa2468449b4551891e0dd4939446d8656005c00e80f9034e16b443d83b1076611b4269854b0c9e105c030855101b622c446288b9091e4e24414879729120bb49c588b48aa3123c2a888b9118a161c29885b1017e1ebe4148797022115461d892ed091e15449c485cd90521e5c05e81108aa3071c4a6446d87624bb42478b8308da036c7578e9f0b9a244448b83b9121d11b61d8800f003a22e446288b70772032c98f432b90f6069c236832b01b622d2195c5ad09ae005c00e80f910f60cac0d3446d8b5a135c00b801d01f221ec0d3848f08da568c458446d8b5a135c00b801d01f221ec0d3848f21ba0cac06d88c1202e232a195c48f1d69068e03281a710f6068c195846d0f5e15443a481cd06fa0dbc1b685e70042175ca998c9b236e0ca22a8c48f12ea254c4b9868f0aa2570a3d7d38d034511b6032832b034621ec0d3848f0b5a0ec400783b3003a24a449b858725da24bc0658531017e16c440f88290fea1e5caa38a95124e152c236864f082e018408880d5072215965bd8d2488db24ec43d85e30bbe135c35589330d1e3a12195d2df034724840d1887b034e123c9fd88e0834721ec0d3848f0b5a0ec400783b3002e135c48e81a308da243c411854b0826104441f862d0caa024c467947305ea46d449142e78caa024a0f0c54b082d069e43881a7110a21d40f0837d110e4ebc43641e190f221ec24085870f5e21e40d3888510ea21ec240887121ba222443485ad03c21a34173936110dd0b9e24093e5261621da0f0c30110e20dec00b801d01f221a486e888910f2003c1738d2926c2030c43793e502fa134c6468ac8834f221c43d8879090221c42d691bf202e2222032c0650656221c2cd856523a221b20bec2070f35019643d848f0aca0cac2d68065034e05f444788a901b6542c10588ad03c22334943837b02fe062448490f911e1233624788dd12921f0c1ba91a0915b0cac0be85ad034e1594454820b002e007407c938d0b5a542c43d80db0a9e123c1d981e10d1e49cc94385b506ee05fc41480050f2e1c8cb0e89f311b202f48f948a98b5a0cac2b281a702fa223c43d848f001e178c010801d0bbe005c46585cd11821aac34785512a1616d440e88290ff6441c3cb88a9116e13644768d63159222b2454d19b11520bd4362862d187a018405e8116911f437410545cd8b5a4e34105417d834e21ec24785650656003c010801d002e223c06d88cd115a173445b88d511b623040be88c891b714dcaef881d0ff6441c46d88ed8e360d022e6c87b111e036c0d380170656159424788cd0bc6177c46e919b118222a412582f50b9a232c355868f0aa23bc4362825f1e31235643d888f01b6069c2b2832b0b5a235426c48dba1be232a46ac79b116923362a7800f0bae1c8c5648191206e58741c6945d199e336420788a921f23374118826b1981223e00b832b003a069c07c8ea28b9b437445a41a78aca0ed42718cb10efa24da032c565076a138c03281a7196222920d3c87b091e05d444f9389103a30742b2888b2c2a070c1ba936b02fe062444790f911210196032832b001e005c04a8565157a21ec24785ad034e43c4107917d2aa237c49c684d8834f14e443d848f0b5a)) (q (ReplayFast.packedGroup 6 0xfdc68b4805892e378a3f1cbeb0772301a1b1d5db09b50d861b18360894f229c1fb87e3100a129a46bc15502ed23566aa8e5e919f07349ba48cd87f237aa465c2f32d7d23260188b08918b1d3cada48c1872a40f245fc02d2c7922e610c94aa865714c419543fd8b160ff23d1c53b0f451bf62c386fc8f87122c3e148b780f23542416c535105922b629e927a914f17dcb3a48a38e3e27fa31cc5870c7122660fd933e822b14d408a414f8bf2053a335cc6f00c902c6058866a8797165c1e548978b364b1a3ffc5a10ffd224e248930691231214870488f893a570a446c49d2945222e2c593d4911314dcac748858b225492440c7210c3e539a43dc4bf22090cce2c4833290f309241aa487782c228aa393c7510e4d21be02083d908ae511c9b146b19ece098479f43cd8b2e0f32138c6b10009095e12b886f207609c41378dc290df095c6e08f8d04e63e5a12bc25710de096412d8dde90df095c6e982611fb5095e12b825f04ba3762435cde104a63daa434c5d31a01219e24089f4907b08b411585d300120a62133d56d0b26487c1334817a30614ac89847818d521e02403c5272d411ea61bd8c908f47122c8844505817a31aa27bc549040913c628b925a8727449c19a84f68657058494242e78b32256a0f1c52b22b50716090841280cb0cac0f188b105ce4e340f1832b00ca0b9c45890dd119621ec00785e30042177c00b88c10d561a3c0e2859320821ea498688b7012a21a44458ab502ee01a445e81611b39071645c88c921b633442ca839322862314101888b03821bdc0e2886885cf0cac45a81e38a0a078c17390df12750b9e0f1850500ca13c41734563840646c2278d0dd21b633442ca91432332080c45386f70f5a2222173c50521ba25d40f1c50500ca21ec2f185df0bae005c3b381e30b22164c278856305ce1e8c40382010b76219c41e86ab132a195c12587330dee205c3478963110a1eb44514817801e005c04a8ded1ffe3e8c12e881690cf16442ca85e70bae203c90a8716907b14149c684f0902f2234435480780ca078c2c987a305ce13c428292990f3613523d1c2e700ca13c40f185930b2216543b3887b0bc6177c10191b10d563cdc2eb85e30d020ec4347896312a225141dc8c771e410b9e03284f105ce1dae101941885cf01940f185950bae178c2c993ed0d021d9c2ef86ab09e20cac43d800f003a005c07c80cb05ce1dac347895121ca22123b5c3b11d423ccc7918e2101b610d443c42e78a8e0ec400783b3002e08042dd82e68ac7151c1d8800f0766005c23e9299040608042b182e788220b9c20945638ac653ac245893c8ac7121423f887689e301940f18595126d078e0f180650a8e21ec2df84f1125e158cb2e84cf0996131444a8933124e10dc494456383c613c443d887501b6005c195801d01f201941d8856309864fb44938a951d6113c627880648ac71d9c43d85e30bbe24cc355868f1d7113c61d88c710e2223a20f1c0650a8e0cac43d801d002e1ea498685bf01f22ad423e81e32d1a227c0e1818309e2130c820896322f22502278c0db001e007406587a31299078e0078065261a008455a81770f5241c43b3850510f6178c2ef81e310ce058427894eb26e2130c48344f18f524c3443381610a6a060c2c681c309ba151c2df847d0b3e107c27887b1107a4d849af886f101e1bdcad28807246a4e342b182ed110a1dac6bb44f18c6e13c437b9143110d078e0078065261a008455a81770a8e16fc23e8017065600743d480f910f6036c0f180cb0f46036c74d889883c721ec06d81c30ece01942f185df0986410435588171146225c8bc853303c605fc4ac8890902f036c29a816122123a64347939e8a0b01942a385a5065621ec48681c3102e224c55a89170a6a16340b088810f521e0c2df88710e7a11f428291091222410448748818b2a248240bccd112411ece29a858d0f6218dc5d295a4872716941da84e30b2a2f120eec49103bd0196032891903ba25bc1c9806503ba25bc91c896c83bb0194498832b117e246443d8def12da0774477854f23a21c2c5ba88590b364714480894f03120ddc3d9815d28b2220477e914e8f67354c0dd81fd00c2071c44041dd917e070ca8584e9076222840c18c8702c2223c0ee88170f621ecc4778637228e4744385834f105a06942cd890100c256441ac88d6911f22fc1bb890110a34e749e890388e33124411145f580023c32236c39d2b110cae195846d0a8e17d4b648887001e00742fa81fb20e2164c06590ed0e320084428891d12a2258c3be80bf114605dc0b08e0290a3151c2fa96c90e3233344ba887b0d1e151cb6485d70bc607ec83885930d02177c66686ab18ee3cca2fac90d0bea44ec44a8719126621ec00785e30042177c55a892f02ee05841c887ab12761aac82245f590ea21ec38c89330922151ca7488f7001e008400e81f5112a2ad40bb8187125e05842fa9041019624a405f8e0a8beb225443a85470be91c661d8800f003a005c26193ed01961c6443a8929124e02fc42881f5112a2ad404a8069152a362a428c875125202fc1d890ed152a386238cc1fb21da003c00e84c301964fb41d88719122221c4487935d122d1c660fd879a88db01944988065123243744b7837d0efa0cac440887b001e178c00e85df019202f423692b90e3225ac355868f1d29) (q (ReplayFast.packedGroup 6 0x38f650f8b39167e2cdcacf8b3c9c7712ec71d81392a3d38ee25d8e3b0266547a71dc0eb09765722249c493298d37b60a48035028d37861df8309287e05226e9d0d122e1358e1c88d628cdb039c211866c9ac71a7ca2644718d3e03ac25d8477104e15fc2384d558ada0dc25fccefd00b11f260fe9328813319e433e92ed228a0114915936280b30c2c02c80991bc200fc5b98a8d045e0eb409a812d0f912dce9fc94030eb91f2618586e52a9a4f22336c007002203422fcc5150a2e18aa2e5ce071b0e068472e44338e920dc21dfc3b51aa9084e72f82a51f5902661858099016f3a646b18fb880b30c2c6f68de12a7208649e58099271e1ab407d8dd300b2332c19780430eba474c33e86c9049a18fc329827b211a389c9038e950ebe05dc2b68019029a0dc48608d9d077e02dc1528e611cb638f472e8e5f1b0e0d141fb8b72816f3ebc6e38f891f5a39147da804d07ee009c10985f9016e541a1dfc2f70f920a6c1568e471b0a38ec2e58e4880b3374c1858de1075a08649e5809900b2550401f811b17f218fc13d920721fa034405483bf0eba1b2417243bf8432481c38987050ce6343c33640599ba60c2c6f68de12a7202649c780fb028a016474c83be80b309ec02c43bf91e219f48ab93130d92389c339953904320efc6608d9c877f39ac1528faf1b8e3e247d68fab1d9a09740268433077d374e6e98de09d330a6c1568e589d2b08649e5918922ae05cc903863f045d016630f80589bc302641858e5284df37847b58f6304de36f26f0ce951bc2098c6ee4e9584d24d9272bce5705420aac77a4e579dba0a6c76d4e53a65a4ff414d8f629c4f0ecc1da847300c937b61858ded026a0eb26f7cdef1c4e0a6c1578f549c4f3d841538f489bdf0aac15a8f429bdb0c2c36a809911e137ae18e90a09bc70ecc1da806509764bd26cdc0a721121b9eb1d876081330c2c04c8de30dce366c36f83ad026a38a46e9c6510df1366e04c8de30dce12ec3ae86990cce019410e90d08dcf1d7418586e30dce0b646e98145028e366c7144de38132326a31ec6990c7a1b92691c0a71a45374e333821d17f2330204cd38d087e02b400e8009002242243398679043a0c2c8a2910d1ba61b5432880990289374e39c87330a22144c3ab87592d350cf63a4831f0e0a0cf437a4dc3814e59e26aac3b31aaa0192687c69f00ca1f3a199c00d003e05dc887401b8036343a122c4930665065639691d3067608941228177032a0d4a6cecfb7055a0a6c72b4d9b8276255c3734d63854a39aa6b0c4e12d893576ac98f0e9aab12ec23a4d538a9e3f64868957923cd35462a791730322444485d89b29a5703bc83140819716497c074808099d7150c6754d29a28a1cd2691c03501a1345e0008f009a030d2c5704cef870e02aa675c59924ba435ca1044fd8b3213f2672c1910376145c1a84cdda1ae449a66cc723238a0d5266bc67d019d333e00c800b0191330631d90d09943166c0674c918c1a4df2646c54f22e5321e34f93aa98df0bb408781031d550fbe7978f2107ea3ca20abc01302ae0fba394c6a50e524d52278c4f1219d31ae0c18539066506e60dc818b1a6d31960348a7498bb1abc70e4c5b894a1b1a118c043291e17541184c598ada1eda61ec71f0e9e1dea03fc1fd00fe06d260dc18f2ba1306618b82470699305e18f86f48bdf165c2f7426584ca09a41378f5e84cb3f6c1328f66815707cc0c680ab24752f6638f874f26ed2f1605e91ec974b108c9024b83811e4922584c225107128ae51593148f5f1ebc9c44abd837628ae0da818d041527fe40f918e83b71e4c3ca8c1d104634ac0ed49f38a8e33d2467c17911ae0ce22fbc199072e4cd22e0c9b50e6514b6638924f217110662a7885887770e54467402f8bee00bc1dd42a38c122e142258418825714b44f985c10a5a1384095812305461066845908305021062151c127197e0a8c15f8d268b83049c095852d0b82335a4fac5d12a5d1706296830313e6047409585770ace11740918413024e170462b8cd307ee10cc60d8c1901da305a4f9c11d024e31d24bac6ff0de925ce2cd84608eef180c14086568c53166c22e4029809a1ddc1fd80290c5125be25c929092d71d2c3a6911f28850b8e10d821d05c525a600392e0929b5a7c4a6496380124ad24acc54112a61c34398494f929e45ca4aac519129e47124a9c6010bfe449a4a8c005094a26e23a7c7430e9e2cca3dbc1f50f6d253e2ff8738929316a494f8ac912912536849860d26b525263a5874d0af216a40c8854f23f23bac42689b5280220da4a3c19901d207ba4a1c4e72a2525061c893348d7f250435986bf1ac125066b786b91ab924fe65c8d7109d6355a49ec345000924ae10e84e509c6198430485ea8077138428d851121320f4401d841892470584521491d89c2139c28f851102f606ea488c2810e6d243e306873692130b2c23d48bf87f222fa483c5670a224eda480c16116bd23fe099820e91f7012c081806e91f300d427184e7014655c247ac8f519fe0a9c67748f5856a0a8469147db89c2139cabd44a78a224f8a218c1050862129a348c61729fa1f6c34848f191e223d4157829b1ca523d615688f191e20adc1538e4491e339941528fb291c34234b4f912691bb12842528c1a91b7236c24e849913c5236e4ee84a5183123662b48472914f) (ReplayFast.packedGroup 6 0x25844af93d2868329946228771109a0d041be8ba1234231240e681df16a2508c43e80bf0dfa2c4417c8687019e19c41798e64868329946228771109a0d0244dc57d0afe0db2426c77112ce25944c48b608ee328fc5e681df16a22f445968b1d153a21345e980e3103e1fd440e91071936226c512866f10fa2ddc05f849b0dfa1c6c84e8af10ee20dd49b44b1d9dd247747698b76944b0e0c5df49fb8ad215f43af48bd81864fc2426d3c323162a747748b76908b166c385935119351f0e399871d0e2d0f161c391a084470bfc9b341df878a318c1e284c3078a07ec3e1859303be21141118eb916bd21168e88a80844721141e2820103be1f0c820820310fa164c0e1884d146a299c52b89f32052128c1118a5c909b02f4179921323a22d240c180690946045c3c98c1d27ee4d7a422c7c3069e2d7c1e285930f86077c3a48761069e08043379041040621f45128b49017a0bcc03484a3022e1e5c42295bd0c5e56c456d41df98920f140fd8ac5078a1f0c426820310fa07ec2c990dd13e64a4c62693f5187211f40ef484d878a1f0c1a783790a8e41048b98723129e1ce438b93d70bba492c32b47c3878a164c98683c509860f145e78c63147e0f1410181fb10fa2a740e1818317a241045dd84a3193e2f4c8bc89f317851cae30c8738878b10bc0418bcd16ba27ec622439b87060e921c2c199070a1caca71839b1d623bda16fc58927d508f62b5857d08b9065694f83c481bf1d3c68440ab87023542041c08316a206543e18bb1109a245c48a80ab01be2f4a055c84d0702245c48a823d01562a7211ecbcf0b122134b10887d094a16d440e87fb183a224c5e1838103221c8c16f8355047a20de1248836909b2ec45bb8bcf122e24542c4884b17a6213443e84a50b6a207495e8cef1539213638d9641153a0dac346868f2b9e2f0a3e1c083032a2d443e18b77271e2ec23e1c917122a1f0c5e9869d109922763a793248f871f0c54e8bb110f7245c48a8cee8f870ddc5e8867d17620c045fc8c8710f621f45e187c31775037e1c2854f270230f2059c0c5084e074406f80b2878b153c3918fd9078906560418195113a16b445e8aad22764adc1c88b7b10fa035407b8b1d0b1230142da88290f2e232a610c2f32d592c76252848f186d26ce33a967e917b2d4487f8c068c9319244e9489d832a020c45e889c921f180c48743c5972e0f1245ec38d032243e459e43c58b3644346e98ef1084a0f1244ec19516a22e1c603889d237e302244ec5890e364e9c1b585370d1a2f94b1495b7180a1a3c5fd43c58cfa166c263918d217a116a0cac083032a2d42191c47b00c906560ca83c503220de487c8b6103220de43918355049221944d983232c6a166c9ce8bc7106e40c4ad58064878b43fcb484195a1ba065462681950efa2b149c681951742162438d93a706d614dc624868d0d1e3084adb8c38832b43743be859b21fe47445408b6323a216241bd94d510fa2c74b0c8b5e810722745d8889d01060f1460385ad16a240bc2cd8b3d062e0c6c3858333207e477c19c867f06ea06548ee88bd20613bc618193489dd71234af4489d913a2f4444e80831dd64efc5b04eeb81062d4477585ad06f258d418b834d06d221fc14a824905a6081c9dc95cf00ca446a775cb61113b0f14041889d07062efc44e8b2d1db70e0c3a481cd234e0dbc15f83a4913b227454e91dd1da70dd45968bbf8e1647145df489fab622bc244ec5ad10a10f16526808314ca28fc1bc889f113a43d4512408381060f146034ebb81d24f64757c0c523e11a9629585190ca21cda1e2c3c517a11a8638f94e30ef61a94350874b1d5d0f161e28ba0985b11ec496c52925710f1653283c5125a0be41be83a4925b038c4109147039a508c43e87e716210f165328341958a477486e93f481072d446168a4d170e2ec487f8083181246f474c8aac8107038c40e834b0e361d2488387fb0b3616b4496892f180a2ab40e6839122b6146428f8529032e064c658919f258210745fd8edb068203545f28565078a020c9124c2d96a23aec7698b77147e038c41091471dd22a7461681f710fa1f9c578838726d130b67748a9d01c6208c41f859b113630b475c887d094a2e7a774c0e3103a30749b091dd22ea2f4a769ced316a13b6e34794da9db30f14a1a4ed393f63aee5968ebb06fa1d240e6836d2bee0dbc2d5859b22862f1ca68908f216640cc763c2bf29593aee2d6910b040e2894071881d183a2a0417f923494cf299c9098a3e9d7347445e74c2d8cfa326a5dfc72323f64ebc3858c9b0e660e941aa854b2cfa08525a8cb51177d2fc6414879717892d465f88c2d06f62d4464d93af23a259f42b695329d631604a9e4eafa2361702750d2e52ccd3a6e0c88d6a9d3345d48ee4e95abf65a4a72ed5592612414272dc5950b89238672288e09c8f391c15a82b71c65391e74582b31ef9370612a8dc0816302c41b04e45a11a0e4a2abd2f30aae4bda71dc20321d9358e29d806d11e52386a3488e1268e56724abc593233d209e10e821f214911c65018429889a216a075d0c308e2255c34f830303ee03ac25d850d274a11dc8d788270dca10a428a85270bfa1a2439a87091c79255e2388e3b1c8a0c0c4ab80eb09760514723869f08ee37bc6b190809c8f00fcb234957827204b44ab8e289c8b194471dce3b08e1)))) (q (q (ReplayFast.packedGroup 6 0xe4407b892d08e9307e2a0871123512f3e0e68391179d102e388817111d64aec98a840b0e652f4e89a8914979f57ac99a4bcd8e424514833929c97430f2427d49538e22494c4a9916285cf0b9c5d04bc38b321c24a294ba18e22073427085ab0e922f0c2cc8ba083e307c49534bc38e920734aa485ab0b320734270915f25da0114384854115ce40fc9b190912afa45142f586410e6d2eee023841490af11d403243bfa4ba215a059c59701d202cc1c88303077e4ae4819819705c2008c8328eba85c3086c10e82e097434bb484d903e973b1c8c8644b7b8982583a5bbd0910d0511ae299847f08d52d8e032944095af2b5c19c46398dee18e25b0c7490e1610648fb91d10c8e47643ae856d0ce61b54aa48e2722892d768a294f296af47fc3ae4b499a1e0ed49e08064965b15ec0f74b1d89864312588c51918f52a26327854b15112c3e911832a93d7110c06749a58e4626921b5c71b06d5188e31190688e77195439d89ea95e306341a8c39706a20d5418c824717252b9e3a4871d063e25d254bca9707722a62230c59b22510f0e22f846107864b2a56dc0a305c92196391886495af475419b4ac7895649e2562d1450e6d2b0e07b96b895770e5cb3d48318e6a20c439c4a8b871a2a060c8872321f23a5253bc723032258441a84a67839a0e448ad4a6387ba11fc3fd927494c314ccab74a5d8e0a331a51fc3dd08fe33f251ac16d2d75286637b832a942340cc19449ff873a1e04a1880651a551e061ce878101ee14ac0f649e1a2620e5429592b892df29bc4c68ad715b21e16242878492cf00d4b3580ca92cb0d145684451888611442c149498daa1b249959292922f1d3c8fe49158d52019488f490392924c92447d139264921ee0ae81d5195a4c52428c71f11811fe609e845e88db07e423647bb8912358a3d4c4c528291dc638f83990efe1aa403296350f751016354896f0afa4c92189c3950ac9077e44787f92a3505f62a7870b193647dc88791d923721b54713405990f601640be877d03be240c4288a8103be01640be87a9120621445a8877110fa1014909849b017e463c40e8313122910160ef8b510f521dc443e849b00b205f448188510e9206441bc854f0e4632348fc939d129e0d5413e82151d36033ca41836f0af615d42028c0e8627163c2da881f0fea19c45b193f706252456b5792bd1895240e3d4805902fa1df40ef8b510ee221f48c7881d183a2b1448a891702fa01640c881df16a21ea43b8887d231e02fc3be8903158a126cb28815d10521e5c2a7961d0376018408b8b5f05ea2b6a481c17d00b21df456287a90ee221f4481891503be2d448c7881d183a245e62693611741245686e817c920705f402c889f83220de487c47a98f5221ee9c6817c8f5301640be81df0f5233445ae885186f647444b094508f5305f402c910b040231121b9d06706e617aa0bec7a902f921363d389fe80ff05b403f417d82fa077c5a8858f00b22f446688bf910fa2a745e6849b193e2f4c6688bcd0b6a207495e938f16ed05f60be87a990f601620becbcf03be2d443b8887d017e05f402c849d153a2f446688bcd2ca2463c0ae881d10524af43cb8b770322227c17a811700c201ac82f8bba8ee301640d1c1fd190105f60be8c9f17a505f602c896712ca212c626405980b24e343b840598ee201640be8899109905f60be884d1422068c5314785817e163c20f92a52559068e0ef8b5100b21dc42ca8a670f5221f41bd936914320bd424e80bf0e921d8433788512a96297495281a282fb1dc4426805906f64da42ca81df16a21ea443e80bf0f0a2b0c5878067038e30dcaa5817c8f0b1dc402c837b26d2077c5a8887d017e1d242ca87610cde484c2c7849d10a2552c3c28ac7157629dc20f868f05ea4ac421e485186f64da40ef89e102fb026c0be478583061e142858b56909b213443e81df16a202fc0ef8b510d0e033c74986711891213602c87710f53080c3d4483b819e38923b8cbd1122e245402c968b16590d0638f94cb151505f60678d9280b320ec1e28341107601640be877090770d043b8883b14ce29840ef8b510b1e298c24c884d120621f416f881f1052208c3fa8797107e0bcc338888f2a36232c68a868d083a03548e58a5c909b20ec53081df16a212641a0877114ce163c50885b5103a4af44288a34907720ec1e2884c92c3326cb3e9086909b258407188290f2e1dc41a0883b06fa1d240e6836f03be2d44a1180cf10fa02fc24d8a3f15ce2bc44268b5e95cf0734a11887d06fa0bb417c82bb022e019c73894a915cd2bc65a8887d0936038c411883f10521e5c40f87f50b1e0bcc447951b1196512c346841d01aa2b068e584d6947f1dc40e6942310fa469c67080d511962d7a4b0c771068220ec0ef8b5d109b0df40e68c9b2cfa54ca41dc771068220ec02c817c9077077c5a8883b147e21f424d820701c620a43cb87710682484c1bd884d12c22b041d449618a7225840718823107e2e7a560c1df16a221f405f82ed05f2045c0338ada94cb04fc0998e88947f1dc44c4c2ff2715258656180051a06312a4afc95f0edd20ee621883b16b92136428877090772b040c181c30ee20d049098c4703be2d444268b9d257a1c6c1bb87f310760dac81a868d0d1e30d44b0887d040e12745cf496181da540c60f849512bf030c338909c909b) (ReplayFast.packedGroup 6 0x5845094cafa56e242c4868cae8c4b189437249b3898e1b8c372863b136546be6818b7c995303dc4fb495d8e4632a44ae8c1e946b28d45e751a9a56e276a7f8cecf1fc613ac7f8519b8a625432201c06d093e18bc20142e18ada1464170519996e22bbca5b8bb0a32f083c69551958656301a8c6c7110a82458a350c71f27060e2403286a0998b18b46624ba18a8249442f74aad8a7e2e82555c1611c110ff631783fc941b28345588aad155610dc55348539f52094c6fa40158db600522c5c3b90b16214a8c5c19102da462604381ba94c7298c3f94439901a157c21c5179a6b248b4399517596020d645c648478a66211a6b9cd5b1ae610d464a4c819902364a79cc161143d3cce3438f3290a70f744294e879d923a1c79c51718e460644432838d106e0d52774c7230e720d349258ee8a0fb070c06d936b20fa232a404d2e71011015e02b906ea2cf107c34781dea0eb14f483290750129455e353944ea0eb014c02b9074a29f14d40b081a4a1a71244869514b8b22415a75fd39110591e6617980bd1d7e1e6470947198e324d8278acab306ee2e32783c377000934aea188d2a9bfb1244b29488d8c5a2232423c58b108d36966d28f0707f23c2a6bdc107021a35ea6d3c10b1bf908e66d382391e2944ee24c89cea26b060c29c9288a263114cb38512f8936264a88fc5d1223d44a63048688a21b42ec8a2910ca24f219c500511f8bb61a2288ecccf03a54426887911a9a5343446945105ad3651542c147bf806a032487289630f7d440602b8410a1eb064cae0485787660ed442b50e580224402871c5fd0cc20874328863b228a51dc11785eb223600243a8843ea1c30d8417450d7814e465a864c00907ad431605192d6a1871bfc65650bda95e40c406750bb8c0a4f1a856d4510ebd42ae24d8af6a147002c0ce50a1800e0044064509d8a5656fa84cc0a7279d091629b8244a0b3014c82c50938ada4b3a037c04d00dd418e5c29539208b1834399503d857a2e6281dc5410a96422a3b2c56b0ec940d638f93a1264940be2b592eaa04b082c80bc18d03dd3ffe99382cb24713f6e10781ea9fb3082c4894f2383423c8a46dc4a311b506fe10f81be9f6f145cb5146638e8a4f2c331429d87f20a727dac6031f69238629e88e08f4730fc3d18c249f6b1aa4032821d05ae2e8a380c701218d3df610c8f7c9f675504115822f0e1e1cca590c5ab16413e8e93381ee9f2f0d9c379832c9f1b00fc02384628ef314742bc877880df009c0374409a626102442d4b0d80d22c3247dc3f911f53e2610e90672c7538d62fd803304a601341fb8e3529f53df63068d0e93cb103c4f24f6ba33a11724f2c6cf13c927be36592fe91f700b42f888fb285653fa4eec9dd11bb126c46e486790ce27ba7b3c6091709279630c8283243527764ee849913c927764f7849f13b93d8630392f898cb0d1c9204a9d892a27b2507c97b148e01ac50b4a09953a283c0358a08953b019c6324a97952e2a727afc6091ca53d561c083a69c470e640024e19817a030c4f8485d9c0638642758e228eab19a43aa47fd8b1e2fda3cccccf2af514262d087990ffa217428484689e931094840967911353d0e01a92ab01913cfe626853d0b22216c87687a9099e04d409f8ef684b309647a348798e5a21e279bc4af084656148cf4f338ce23a4a791ca690ce2296a790cc110ce22fda78ccb3907722cda780c0bd0186273a77bce29280e55f48434ef1a2be2cf2775c37728ad3ba630f88309da729744c8806d13992976034806715e9255e0ae8161225e016201bc037110b22146c94557891214ec38d868f07ba155a3e8c0bf15ed07260c981c922b5039e21184af01ce255a188c7d106211ca652e87290b3640c481f950f19fa1c4a18cc167063249ba4a0c1cd12813aee067859728f136660048d989d73131c33e86e09d631a3c7754e9b811e452a518ca31077228ca74ac58d0b1e2d426f4d00907a63a226e9c4c90821366621393369b2b193425e937b2155358e4d9845a915b353c5c94037806e22b2442c53d0b225114065896311093546242911c9123070c4484d098e1e531267ec7532abd312e3918e9a886300b4218494f8e46253a60bc48525491c361d9870c84630cbc118402f886a00ba3a8c751182d25d638e8974928f0e5c4a349558a562552416c58d1059150e2a18c4a864f42b41934cef892245e2663c70927cd18c6ac592c084cf131413345f3839a18c2292c52521c50ebe12e83ae853b17cc14e4cada1461d72110c06104411fae6ca957702061faa3e7d0670f9e5582643c1cf214e510411f82e88d23119c3484c8181fe3662626d25d2b3130669338bce8f3f01a4245811685c303a4170879e969305cc1e6496b9bd237c24abceaf028922764ab83eb214d1d6e262859109c2108c4ab9519039e3abcaba90a68e4f107c626470d8bae179c5a4432387660ed4191469392d6465204cc70922be16648b3874901321d6a1b9c71f0e1a1c4438086931139090e1c6963506e5066e0cd824306a50dce393838d20aa306412490a706e531ee0ff951681c30384a814373862e41541c6821b06e51c362a0870d0c8e1cc24aec0650b4e2572626c47f2545311e3888c46989705bc1e64c4986d24a041b74c47a38a102a622c91526a9310e88d93389873087c8f24c37896e03dc9d8928a925b)) (q (ReplayFast.packedGroup 6 0x20848a38187034a509c8e0871b103e1e9c40e91070ff616242ce848d0d1e3ac447689b7081a15842ac881107c2075cb1f8343004e02e40a8878a85cf05740b08ef08573252c059924d1649072e4a581c98166287a0d4c68f091a1542059c2b9039a072c1a785ad071e1c341c88a670ea60724ac5851902fe065c17383490a72038c3528821228e0d6438880b322ea21040d4815d09f644b4841856b0c622ab402083cf1da61a241818e288167299c28c83912b161c340594359a2ea4f7c603434983960ae438683912b1616b41a78a670a32294c173c70b15ce470c5ab40b3969202cc8cb42b98be6072c1a785ad12160b9c9a2870b0f9a46648a68aba83970d3c2d681cb05720e44533958b0a3214ac1a483bb063e342462243498572072c2d6834f14ce14ac29485190722562c0e481cd0ea654ac1a483b5001e019447b8895127624cc077892d08f61c6c071856508fa12bc346881d103e24a488387f512bd0d264f38703238d0ae615c834f24fe2eda173c34f176d0ae61a78bb5069e072c5db85f301c614e4385917d0b56167440e881f10421fd431b87ef228e24344858b711772061c38d82b9176213842cc915f0a8205cc0b580ef061e4694b4d82e6861f1c2c3a28747293e26d41138ac485cf4bb41db866f05ce2eb424c80c308750b9e2a085992afa4bb4270890b121a589c222867708ae2eac82d9145093e2e841ed8b208573058441683f3034a0edcaf98baa83970ffc0e5834f0e9207341c8836f05220db418785ad14ce14ac28f817f0a325524670927f05ce1c2c15c81cd07221d4c1a48359000a52dc602434981c620848a3881f0c6e207429c859d15c6234c5818afb0e360fcc1a48af486b3038c411883f1042451c40f87f50a7207341c887530b120bc420191c10fce0d640b081a9010621f4604806d093219c4061843d1a2a03a45f2841d1a3a2fea201c0e31042451c3f788f7170e0cac2018b810693192439b42b994a2285c5178a55149a0bc438d902b103a207c41187d30f8e20fc3508a49093219c40619597057209ac12a83488d431d242cd903f233e19bcaf08a4a83970ffc1a78589039617cc5da8b7115de061c1ac95f1137a46048c291951761072e1ff834f0b5a2aec2f9890b121a072c0e0856d072e0c6c0cc85890e161c8c1a8887922b2001c818895d01c62eb45d8881f0186058497e45f3869e28ea1ffc34f07fe0e445db43ff869e17cc1868a5316020ffc5c69175176e5a9c09991c103aa39c22f9c34f14a62c0460882f10be645d47ee45f3869e0ffe87d8bb6878b409ca458384869f0f141a742e183ee0e1ca0f82e128450e1624d9488869f0d3c1c5923907fe25c4350834f071648e41ff88fd140a29a42c48b15070a00140c386fd06b241ec9598c31091e30949ee8c3e870b0e141a743ff869e0ffc1c592390e3e1eac865941d074a0ccc02c858105da14c48dc80d503de14644aa892117461ce21ffc3ff069e0e2c38f94e323aa1dec1d291c50b025a021ffc34f071648e41d381f713010d3e2f98ca9069e038c4109147110e33ac00287e7030e475440f86370a722f6c58a8ded034a43dc030894507fe016441683b7249230924a2c3b1249225126f6c15d02c201642a083ff076213ea675c38f17b532a644385f312962812443c5f3110d321e17988cb0d860354337915903dd2f36052911c96f7109c7a44b09807e3eca0abc57502ad162e23f858a91b703ec46d48e18b22238252fc11f218923ee13988fa881310248464a5b8a962dea336c66d2141296627c8cea8e031c743804a2588ae3d82386c5e90e1925d63a2897493ef121472e42e385c6321a4f8c51d179922761d9889c878757e41e14081870e02020dcd0d50371055e273815692af1c848f1469787121a5a4a9c54112a50a8e1519312805309840144887870e255c44384a5069e038c414879723aa232c06a91c525710ffe2a08387039a1d4cac589e70a56451495c83ff21dd279e3a889b50e6d255e44384a5069e038c4148797070e16248ea895712420bcc05e88cb123e2df408b80d52be201840348af3177a0be485b86550a560a3c6a78b0892af129407188290f2e45f417980bd25522bca443c94b110e281a077c0f700ca03ba443c34f070e252c4e481cd0ea6562c9df80e313ce20744dc89f725721464295888723aa1cdc3a8862d136a255c4cb47538ea64dba4abc0e3104620fc8e0959712ae27c24fbc0d51d6232a24f3c48d0932127c4fb89f127ba279a1a7c5f314d217cc1a748a5a80e10fc714476f90ae37b406e45f3870e1c2c8fb8a2526d20e949e585f321864eca1a7c94b070e4da4521834f130229b416f88290f2e207c3fa881d220e1294ac581cd0b12229451c8a1b017a232c8f680d514b24ae42a585290a56255439c876f0c821cf49b789d28c931904324476f8e3626dc3b78a5f0d1a11ec20e84232a36296a4b0c0d5119517ce38589fb06fa07343a4836f0be625828f4c32715d9479650c8058a3b303548dc51d58dee1c441958058a373162405e84a5286d462e2a6918a915b0634aa9816702da03bc45651b789f230128dac64f23ed46068c0849f175546568f491c087e713740b0882d10220fcc0d25181891a12645d79181175912ee18185a708de4cbc25d930301da146c2b4857d028e37b4ad046a58d4a1bdc3889194a363) (q (ReplayFast.packedGroup 6 0x7c0c980fb070616b405e800d09a6033c744400d803e064c03d80fb07060b9c2c485b510521e5c05e80992d72035408982ef103a1fec0798391001a1d2403281cd0cfa0d441ac94dd083a32c415782ab09ce323c318803f19fd0d663a495eb216a2bd21a8c01f032601ec07d838305ce16242da88290f2e02f404c96b901aa044c17781cd0e920e44af5800d00ca42d457c400d80f60b9c3a48065013206341a8800d06550d4600f819301f60e0c17385890b6a20a43cb881f0f4e20743fd807b01325ae406a80bd11960f3c3d78bff17d20184a6e87270abe10745fa81d719620574b41401f80f60264561807b01320634032801f0e9200341cd401f80f61d9c0c9809906324adc439400d801a007c5e7432b85ce01ec04c8065031a4bb48af804502d22502173c1930ece070649a831880f7064c4858767063201ec5d8809909f22c9203dc193164a0b9c1dd902b10521e5c40f87a7103a441c1f080990a9e064c4858767063224340c687dd176a03dc9ee807b175a2dc438d832b02ba468c0e0856125de07ba195c099031a064c0dd955300c20d6457742e78776064c485876706322c940c98bab094240ac40f87f5121a242c04c87dd0e162ed41a882e7175a02fc1dc867108750b9e0c9890d0132242c3ee8bb50e162eac250902b104620fc414879701f6153c0c685ab0b360b9c0ae8cd5178a2bbc18787630cde0bcc05e90e92b790b9e2cd870b0a9e0b9c19d832b061e1bc439092c486a3153c0c6839722fa1c8c8b1887906a2195c0b6890f067d0f860c98baf164a16241dd848f0b6a208c41f88290f2e20740c9890b0ece0c644868099031a1f743858bb52c3e1dcc1ba8c868777064c485839b8ece0eec0c9899d07364adc04c439b87360eee18c8193013216246578875137a574c3ee838f13ae26c438d83bb0a6216b49b6868f091a035420683750ac90f3e5fd808324ee2f9218cc31903262d0a1ddcac313a10c6618c8099032632bc0d48099031a102c0c98099031a16241ca8d672d721c34561894101aa05b498a8061010e466c1c185cd0b650c6604c8193195e27620d4c193063206a41cd8c1503262d0404c96b901aa2b0c0c982df094a2074b298b3a8737064c59241a9832602642c48bb7039a5ae456181f101aa27444ed81a913ad0c660c985ad0132153c0c685ab195e0c641ca8d67039a5ae41c88ac301de1d4c032816d262a021c01c963309b20cfc6b2895722110e560c98bb6863302640c98caf188e21f44ed89bd13ae5ae456180d526da27420b1c7ed14e228fa0afc15f02c501ee8c58319031a0e5c57880ef1726149c03d95ac871705c438888eb257649aa1c1d5d92bb90d6617a8384869f129489d4349891e2ffa195d3150a9e0cfc39b828305cf153c98a833f067600e404b8013065a139438e956685bb16bc24f862f2b190ae62c484a117e2206a0f4c3871a55072e78d8f13068a3bca0c9c387013207cc1d34151ab0e3b22073cd931ce209d474640b98e4248ca059d49f0c12474a04cc0b30172245c04c40b98166039c2d680b9041e064c58d809902a20e54189881705ba072c06a91830a521a344ce8a1f01c620848a387e715aa20743fd88e511d21e044ff9121167659cc3f284df166d072e50f818702f22cf479c93df15d23b020a8c0e702a1026605980e7164a0e4405980e70b5a02e4107899d143e038c40e8b4503262c940e58b411042451c58d87e715aa19440e688e511d207a428c852b161e2cf404c8b428397349406a80f71bfa2cea0c9c0e7016602e42d6820f21e22c92073c0b301ce02cc173837d0396064c05c82b921fe033cb18805902f24e6c0b086f91c160acc76542b985ce0df40e681cb0e920dbc1b682b9017202cc86183290016333c8198b731d8d0b9e0c982b9039602e4059899b05ce0cac99c84f323c90cae0718821228e2b4c3f38b1885cf072c0598193057202e417384f313362cc402c817905e6058417c8ed085cf16244cd8b3115a657c458c42e19ca6366ca5642b98326072c0cc83830e4657bc1aa805906560e6c37b93ad0eba1ccc8b990bb0a9608520e5c1cb032602e405989ab271a038c410914716de0ae459187e715be0be41c388290f2e2dac25280bd05e6232c08b956901aa01845a792b90caa50d492e828e8573038c4148797103a469ca6b80d516b6123c6fe8b6b27ca45f45a78bc515bd072e0598b328327072c15c819306fa07343a4836d2c62016405c80b312ee40ac414879705c2289c87f939b0602033c37c94ac85c302cc35684a512c2430c50842b99db6064a0e5c0b31451064e0598a1c81d704ec20840b981724b7c0a880b30172039e1c58c3c817302cc07380eb03262d140e580b916362c9438d818711ca23a40718821228e207c31b881d0a72167404c82e7167a470441683f315aa0edca048b36839702cc0738b428393193caae41938332039c2d68a6701ce05460598b2481d70724073c0b30172039c45d80e31042451c40f8637103a14e40fb80eb00ca0c2c5fc859d070e03a49cb941f2d4e0b845b7876f02fe2c6402c84cd0e360fcc59340e783ee02ccb538a1c8173072c4a580b305722d145a080e9016616b45928a670a32064c5a18b1b030e238c47288e911ce038c41091470a7216b417391c1034a2b5403082fb01722cec073922f178638f205cc53901c6) (ReplayFast.packedGroup 6 0x4dac06a8c4101b2265458b40d980fe129402c85310b1216cc40f8823107e20a43cb8637043e0bd415c8c27209a30cc9f0948902ba21ec03081b5111a06ba06bc0590a62162403f85b310521e5c40e87fb183a087c0be889f06f603ec9d3800512a2224c5cd936915d60ae405e88cb1722035482680d7172900be10f817d113e0dec03f80fb00b214c40068589159a2b3c54884a50b6620a43cb802f157e4da453c82b9017a232c55b80d5209a2ae406bc0cf1e6500be29885890b66208c41f881f0c6e1e9c40e91070ff6129400688c711861a3c9b689b711da036406b85610aba1d0439f846907be0bcc36186c50bda173c0af87df09de00bc0eb4223894a0bd4035862f05ba5334200417d9666016429880f302fa0c049c791af24e22f7a0bec92101e6162402c85310b66207c31b821f02fa088c8d7884b17bd088e10f80f3032201fc5ed84a500b214c42c485b310521e5c05e82f310f6414a10fc2e7044601fc02c85312056096c5148059205614c403f825b0b5a003407d820710fe437410f42e780b214c403f82232056290c12dc821228e207c3d3881d183a070c0b08183251a5a5c0c0422381e6003454385ad001a01fc07d82070f3616b4006807f01f6081c43f85ad001a01fc07d820700b2162450991b1159a2a443cc95f105f229e20dcc00d154902ae2cd92c480ff096c11180ab037201fc02c800d0b121d2486e85310b5a26b443693a713320de4391939d2072081c2a781c1032226940ae8355064206ec02a83010c62021c8b8425b815606e44d54223837200340558982843f29b46818a3883fb081c43f41b983724e3403f41b9815601fc86e80590a6216240fe81c3205606e411189bb140e4e1c8fb8c9b23a20dd410f42239a0607144dc421fa796166c84394508373207c31b817d037107f6006898b038b1c2c8fb8c9b23a245349e5859b2b6506e61bd9255222a092416993b905a20a54191911a83531c2c61c417d843e086456b40ab931201fe055807f1335059e0bc82071d9101fe055807f17f22cca055c5ad001a01fc041816702fa2722041c0ab010505f61858bf91dfa4d9c0e24167801a26145fc8aa2815705f43858b75193610649a281670e3a0cb4059408397f2081c7e1407f810602ac041805903522a7c2a788a30dee20ac0ae910f00fe21c4425407f80fe07f43e4822f037106a60d48083001a16b464f8223040e25e4a3183a684474eec0e2c0592056207460e892314862df491a91c1060a2bca0d4c083001a327c55140ab987a0e240414099993e2daa041c083013206a459a80590a62340c05581fd13350706afa8c8c815702ac58c41a98106044a04cc08300b200342d68179205620740898b3503520264103941683530034815881d22de0262089c00d14f5020e02c8531001a020c2a78113130a272c68189af0e4621644e4411383fa044c8fb870b08320eb405593cb18721c748f44113801a044c55281c32c422dfcb589386822714c40798d0303fa0eac5be40f3801a2a8a041c059001a0ccc04191f70e164f2c815881d183a03cc5528a4523ba0dd491a8bbf15da0446861832681e70164006902b104620fc40f8637103a307438589fb193619bc8fb862d0666026441681111542261445880f3022621142cd84af0a2a1d7c331847282270edc38589fb15322a5c24c854b07c612d468e81c5173d04460e191dd205248d41ba8bbf05fe26ba079caa1153612343604099983a282c4bc81c32052088c516408380b214c400689c9010640ac40e881f1042307431b91471546290c4918183251a20b482981a501aa02d417f8061028a12bc25a952081072f2402c800d2056208c41f881f0f4e2a8c5ed892317be1a3c24694f927d20adc361407b894a3082006c00d03260264079807b25be24e418c8b61168901ee079807b01f6064c2d68111010602640068193127206a427c8b44810703cc03d80fb032616b4041811190a20c4a041c00d032630245a28193001a304c29889391276020c079807b01f6064c04c96b9072222b4ae291d8810700340c9893903520264079807b182612942c485310b6220843f787490a9e2fb40418ac31805020e6b3893b031a020c51a8b0281e7064c0068bb924fe0e52041c06b11e501ee04c800d032601ec04191bd2351020e03d800d032649fc5dc407b813200340c985ad00f6070438f89fd11820c4a03dc9bd25e22ee2006c099001a0b9c03d8749039a0e4456195eb0655003604c807b1586003200fc0cf1cd5003600f8099001a153403d81930b1203cc5fd8083091e107c8c780bf2d72207440f882901aa1fec3fa87972a3659340888c0505de018457d865313ed03ce00f806500f60b9c3a4811301f60264006854d039a06340c985ab06a2193c8da93e52d720e4406780d501e657ac05e90b51d1a32543138e4316722b5412d964c86a3007c81588290f2e207c3fa881d0ff6044c07d8099001a153403d81930b125ae406a80bd06a2126cb2688cb0f5e57145ff80610caa27da1a8cbef1bfa2fd2089c07b01322b0c2178083003e40ac173807b0b36256c3a488290f2e03ec00681cd0132064c1ac96b907220354af580bd02261ebc03082ed031a0d44ae288ad0caa140498a925d1996491a1acc1930132123c2528bff2d720d46b14864f059a519a0e0c1930381003603d80991586)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc47745cd8bc6175c64d91d116c25a622afc5af0402157c00785e30bae17cc11985cd0aa217d634185b48be70ec447585cf80fe25b22e6c5d70bc61a2400782330b6916be2d7820a8b6b2f2c1918e288b674ea449d45af8abe061403285e30bae158425b86850b5d16c62a793328b5f01942af8561096212dc2ef85af06462f2c3bb85b1001e175c39994e704660cd429593148b63003c00b827f012d16be2af85af0eba1c2c47445af80ca158425b818518ee15747f94561830a01942f185d710ae389c94b869f05b20b3434088f0830b01941d883b50309157e007801d0191157649982f310e9109e2138fb9054e3fca196c32d0675154603284ad0d3e389a280c453282913ce00c80111d5e0e0c74d44ef871a4452121c31706720e34121946f121d137e1c6887921e5134e224963888d31a9c5634445874e2624103443d840221fa0f6c20f03d910ee1498c18884f0a6c1578fd2881f103c7c282a71eb1103e15082b51fa510361bd86308817031421389728807364c71c826d1d191006a42921887ff0ffc15a82b31c3d0ffe70682b71dc90fce7148def1942366a1f7cbf919ad0f9e14d8e0509d639321f0c2ad054a3b342758fac872b17d414d8d1681670974707407b872a01ec05943df87be0aac15a8f0c87bf3b741578ee480f73b0c03d41fd856e3fca03dc07b277e16b40fe889f00f50f1600083ee80f701ec180939c80f701fcaf7807a8573384c1558e0c80f701ec1bc800d0b5a081c03f83a305da0be400689ab14522dac5438adf017a0ae42528067078a59445a7947116a901ee03f95ef00fe06443918865001a16244d58b6b150e2b7c05e82b900f62d3c06d8d1b16b50f3e714906b1bdd03ae07584168777420c1c943aba4ba33721cdcd0b29010c8e16082bf06450e56af7807e870b070ca2d94128107020c5eb438381da2d8a070c0e100ca12d471342e785ce27744f18a9d140101ae0358a2086b31c8439543518b2a396c9f784d4865715e42b99401240d0c868bb949e8633154c77542e791ba236c6118497185d0b760348804858f555c64081030212380213ecf991b8a09a47a3425996de2c8c1a58a86849f00bc5b342478c86581a122c7c30e71088e6bc8d5b09d632f210fc07d07cd07061f4904e83730cfc0aa8338835f06bc29483eb107106be827847b0afe3e8a05cc54b017105f6390854b2bfd046608c82e882e309446de416b81662f5a0afcfa504c2404a089c15f0226596c12c416787ca0fa426a415f822636f41278dc482273774b2d8f6281e72c344cb40d7867e035c19d40d98a72060c8a4943c81af0cbc4e340b380fe035c041c08300fe00345518bdf178202cc5be818926c20ddc60e8245103a2ef4599834b231e290c4e481712c9d02ce5998b9d00fd020e06c8bd917be020c07980d9016601fc2cb858902262df48d7961706d614dc247868d177a56dc5e441138a8203ec39193e525aa45cc3808af3129a0c041c0826f280a41948ed40d980fe036403f92bb016603ec00685890b5a081c5218aa317b614e407191dd030620841ba92890fde035406d8bc908464134a3d8bbd04462bca06cc3cb173a1c44210933923a61c040b5832c816702cc03f80d7a1962f62059c0830166035c77e89ca81af02cc0dc89cb148a0c2c9ca91dc816701fc2cb80b320ae3bf44cd40b380fe03cc5218539235e2e74599408397be2ccc03f92bb0e221084895815d01e616245ed8a43177a14e482991af056e0ab4662918c80ff01fc9c685ad001a00bc03f808300b24e3c8d08375001a29ec0e1815e80ff00bc0598749242601fc02c853101b2035c1bd8827038a0e9486182f902ce1c8c646819106aa312c08986f710f20b14163945102ba33dc1918bc724d212948188b5282cf1be417690c30e92312415f829505820c8c0ad8707228a539c31680fb0b1216cc40e8823017a20fc0b38c5b0cde0ad4a148e39199e53420b3cb6d257a00120add1e70e664f2c8a241138a9e1c8c0c891f902b645c41aa81bb1836103c16380871c4e18c206cc02f0166016400680d701b20dec861811302ba0714810882b233a46aa089c02f0166035c1bd83a505f20bb486183a7104e003403f80d90e9201642988589022622ac5428c4914de16cc25280bd052a0ae440f882914fe18dc3cb811700c2417c0d787d52389044e3858c9b23a20cfc2cd94bf28a103662a7874900b20de49ce91030e4606448fc89a506aa22ac190827d106e07040ae8247231218c206bc0b300fe03ec00685ad040e442a059c07f00b214c406c80b302ba5ada059c0d901ae00bc64f807f00b214c42c485b30166044a0afd3871631044e2c48b31094a2c64b0b8b34816720a43cb80d901ae02cc2a7807f07021c8c0c891f9129e4d9c1aa81bb05da2cc4162821500c2434c1c28b2881b3044c06bc0d9005e016403f80b323ee035c0ae85312d6d0366017805900fe326c33791f70c5a14c42c485b3104620fc0068aa1094a56f206bcb750e16106438e949f238a54e498a40b3805e01fc07d8059001a16b410380b302ce058450e40b38e1647dc64d83ad1eaa4f2c17c90c3064e02ca017c17d21ba00bc5b7821f005e0034543817d0b12016429893a716460dec53b402f82fa43740be938d005e070c10f817d113e01fc02c85310b1216cc40e8c1d01ae31445d481892512) (ReplayFast.packedGroup 6 0x162007c00f09e5090e007824289bf003c26f443b801e10ea206c00f08190cae007832a8d2f003c34b41af801e06ba055c00f015507a600781e882b7003c0ad430f801e0c3a433c00f1365216600790e290af003c85e4855801e4432429c00f2211212e00792029093003c6944845801e3e22420c00f1e6d20e60078fa2906b003c447482b801e2d7240bc00f18851ca60078728901f003c6b142e3801e0b8a402c00f1b291d6e007875a86e7003c1b947cf801e1f3a3fdc00f17251fe60078c1e8fdf003c4f847ed801e3aba3f3c00f19811f960078d528fbf003c8a245c1801e17022fbc00f0bed1f7600793348e4b003c3924693801e1a4a3ebc00f23fd1f56007943e8fa7003c5d147cb801e42d2389c00f0e251f2600792668f8f003c5474525801e14923e1c00f11891ebe007968a8f57003c6634631801e18c23ccc00f13a51e2e00787d68f07003c8bf4781801e225a3bdc00f10a91dce00789b48edf003c96c476b801e429a06ec00f01b91936007864c8e83003c980473f801e2122395c00f240d1c9e00792168e1b003c88d4073801e01ca37ec00f21a11bc600791928d87003c89c46c1801e419a35cc00f10711a9600790308bd7003c2f54023801e008a101c2ff04060eb2017c02f16251a866d88f3b04ba3d32335c2b510a5198e48793c48c9336041288d828c3740447d0825f1ff913ee27d82b5056e38c22fac463026e116a2f9c12f0ff117a61538fb08bcf3fb415b8e628bc70a9c1578fae8bbf2f2c2ebc2c11c51173e7cf8be717fa122460545cda066469ca6845c9abae58cc4ea45b58a9e1cda2d9cd33244232da2d7cfb91f9a1ae47ea45138a26148c39a427d84ee54fa0b8c27d10d609740b84561801e49f434185e50cb6223a2aecc63019d15467ab82b31ca914162828e39056e3e12282c2b50a0914d677382a11e0914161598e9289f73de41598e8289db0adc70d42f785ee1f2c2e444e385a205021dfc541077d0ed67c88bc087670ed41d984e3090a123c61744e3a24e0ed627683b5091a12444f643b589da27a42528c28876730ec433849b18550ec67d882ad1ca102e600780b921a10c8e0008f28830b061447242b1843a0864a034185904e237a04ccb4101322a140c28b6516d622645984099968202645b59631166102660e182b1144e0c8c4d480bd01322db40c28b6516be24042c687ad070a1bdc1bb880f00090c8e0c28b651c76080c3b58b5f12024a545a6853516a60ee416ec0c310690ac60c28b6519a22daa04cc099168106160068185150907ce00791c6830b2cc45a08b6b24262db403d80050696289c5b58b4124261df45b68a852c624ea45af41758ad650ea032c00f043a4f32010c2b31ea50076a4f91d326e608ba00bc00f0eba42ec2ca85470c35003e0ba85e30bae008434294910b6a061400e81750bc6175c01086852922005c478800f2cf20eca00bc18505fe005a010c017004201920c2c01700ca0614010c4af0bd2003c01081f2830b0ec449b92ed030a24c4a858175002e01942d383b5126624a44978499001a4e2445a881f0c6e16bc49d961711ee2b2469088952542249a0f9c38310ad0616335801682eb378c00bc323002e0614498401789f607cc007801702ea138c04a82b1030a01941d884c3096e216c4938929152a0b7227dc18510e9138e03283b115110c8e1918175030a1c3445a4323856214e40ba8185076221d449b92ed172e24bc494825b22a90ac60c281f3112905d60ba81f3001e00840bb801d019206142ae8065002e21d444a892f017a05847038e03061a083cac08561096202546be4193856a3d8a0bac5e30bae0ec49768683030a15740f9800f003a032455a8175041e31dc786832317310616158800f003a03241da85e309c600842eb8017030a064c68884fb0a0a32c434285b48a0b178c2eb85f489f7061403280f7070e005c010801d001e064c68892b90a3207340f983b10bae08cc27d81772a9e15ac1c944fb8bae003c1198017004200740c98d11056207140c2806501ee0e1c95c851913860ec4282833109f6173a282c2b10bc6175c00b8021003a003c0c98d11038a1a0c0c2806501ee270c1c380c903e60ec4a1c919d205e2b2c63b805900fe141455588a0832706141c3800f0bae064c1d9d369045d064e15885e30bae06141d986832d12003c032868527ba138c1da8cb1003a03242ef88a505f2195c8fb819311dd0ece007801d0192175c1d94185801e007406485d70aa206141d9c8f105f20eca0c2c5510562003c00e80c903e601941d883b50bc6179c01085df0bae1a0c34292ed030a166c314805902ee081c25483ad05f208bc32b91f70b9a0dec2d945cd80ca169c1d887830eae342c42e45b3a0721d2462445518562003c00e80c903e601942d383b50bc6138c01085d7002e59e468883230b66154434186850e92166c1d48185220916ce00b8021003a003c68885d7132a08ba2a8c00f003a03242da42b1803a07cc03285e30aa20c0434f870d1c4e12dc10382b10abf59e41d243b3845e16d20f9c55f03e601941da83b3074e0eb416489088abf24dc0f990db07624bb403285a7159224c42af88b511ee24bc2d985afac5a01922afc1f321b616ba0f9c55f03ea07cc2d7c00d1261157e2af85cd0b5e080448c83b125da01fa2e6c5af04020ec42af92ed0b9a)) (q (ReplayFast.packedGroup 6 0x3a72083c1072cd1212e067850489ef16fc27b85c48ef712dc34f884b101107c618b889a820b04146f881f10ef6365a087c8bb1fd10416082810e9183230415782b51b6523066ed82ab1b7522ee15a8f5c916b2bd424b8af6909712dc34f82bf109522ce1558f7291630aac6db488b85563dc215cc88b055a0ae2445c2b905663b72425d29709861b8c37286610bfa1a2241cce83055e3982404c47908ee14549d848018ed60dc23dacc5318aa160a1abc51706ad1dee6378d7a8eeb18643bd46fb801a275202bce1b05663b82028c05110120252028c05100ad1bc6354904289ff307440e87b510024cec27f955a8ccb16a4332932484c7098c6ec46e996a221f424d8485186907c608381011b0d041608281f0821f3aac0878da684e70994139826d1eb5113e22792448b93082c773427384e6099224ecf091c3603fc74f4349869e0d242e4434f869e275424e889e869f126c24c89d686931ba41a495b7069e2fd21a4c6330692275a374c89f17e656dc31946398de24d522f6c6ad0bd918ce3198bfd09222752319c4a5091a27422f6d26d091a2fba2dbc6d723f114be01c890f04650726181854b0c9e13340e4863d0cf219cc4254195967a4f940ca8c8d166e18e459c4163883e222c3378162872717b430a82610c6507c66378eab01fa3982074c603269a4df447840818532073441c400fab96020445595cb001d037617d822e801f02040068b3f001a02042cd800f17661d240e688b30865014e23095431749003e074859b01ba22c42c087490e8e07c44a38a930dce00647cb88b5001e525419d400f91621d1c3a48a930afa003c31484c508fa08643a2859b01d2037445a875d0d4a1b9c0048609045e090417d866f0b02251c00c8f9703e2014c0408775085e13a41c985150a2e1464297915b03ce0b5ca5c862b0c5a1ba41568fdd1fae3e4c2db834516f11ba674b8e7f1cda364c37486fa801f0864458859b01d203743a38749152622d43ae86e700121824117844b001e1eac84548b58afa166c3ab871508c632d484548b18b3603a406e85ab0ec23d2c3af8677066207a4549843f2d36002411782fb114b32541568d4483d307341c8942481bb2dcc00486e70e9207341c8875f0b9a0db2040c21903ee0e1c0f482ff01ba02022dbc6c7296616da450c2d711e1014e07484c700a619f446088a1028a55ac3b2925d2106469445848a180a6230410c84c70cfa03a445d88c3114a183c45087450e5618fc6878eb89143014c452925d098e19f407488c11176230c223821908161f242cd88a1234a353c84548a5898e014c33e80e9118222ec461821908161f2445a812d0b36116c0ba84250ec6230410c8c910e2618fc4528eb89187166c841822f02ea352a460c59b0cfa131c184908308be05d4aa2876280a70c0c07484c7043223040fb90f5028e052402988b49183572c45548b5898e03a445d8219116a079c841948d2125014e02987ec916b131c0a380c5116922ee01f8039028922d687a8de09163023c84548ad8c5617aa455c00d1819229631f95009147497422d48a18b5642fc441c21900461fb4023845c90c755f4344425984b228a23d2ca690f4a29ac64f8a508f4b1d9c002c7a503ae01fc0068005159a58c455040058f4a02640eb807f188e1e940eb807f00f60014431834b14d258c452048638f4a075c03f8c512c622f723d2c77516811e8eb4d82ea8eeb304c3d18ab118221dd40e187a5000a0d2c1bb9387236e29423d2c79317691e2639187888f4700343ba47938e461c2c3c4c31706760ce4021824289eb168438d8187228243da022c85b0b22457c38492ed22461d740228747089613d49b1478584921c323bac1d7113e0264608850b176913ce31b8ebe887b1e244318774881b305c3c280db0f260abc8e441d7913e02644508883017a13cc66882010efa10f46b38c51159a00140e18eeb06ee4af42a9873d0f4a075c0ae94d9036a063c1bd840d006a385a279c8a1110602f404c82030a16314453488a3159a22942798687019e3a4c15782a71cd639641d082bb1cee495478344f38a8e410467a84f30f4522962ae8e24914707ec8b08e250a32317c06748838132080c50288830f5d228604c8bdb12361eba44fcc4f112f2f5460581c50131225617c81108c630e34318838d27e5224e3ef8736911f349c14d82a119e5223609781aa87270e4c1d54887855a0abc745487f816a0444a5643e7a4020f9a2e5ce13055e387a27ec4fd07c30f84156829b1b0913f62e582ad054a13f22e5c5cb053639240d08e0490f7389415b8f348223044442ec70b29051b9e21f86e689fb3eac0d08ecc87c3361c1528dc68223420c37c887b0c12550c11791d30012010c27e8111074a01641f0835f087d044637c887b0c12474c43f90832a8608bc0218009087e13f402c885d074241848fb8bbf022121fe841887b0c1208bc02184fd2a861d2402c887f10ba0e84856487f8df20af48d081c490f7326c37c45e990f617a47f6487b85360abc7e7487190e20ab41578e7d1d2213ac70448758e925a3ca12485d90ba0a9477d8ebd09d63c0a1f0c3e11b3921c67f882b711a90f9e820868487c30f841f388d490db0d34232832f21a9037606380dc864b05641b28d37064921ae5418b6906ee2c7a3bdc6670bd50d56391877b06a913ce0ae81610842) (q (ReplayFast.packedGroup 6 0x56618094ac82a705640a9833a8aa3154415282a11c6d16be18283ef994a3892182c0cf016a24ec678803f2a864a6c12683050b5e1ab41f791290cb2196c1d694110dca09ec4a0829b28ca3fd47c986911d5925067c58ea91f9a1a447ea45af9276550c304868725fe033c182803f253633c41d69411193e0014172827b0b5e591414d8ff49277033c49d823522d924ee72980cf127304cc29a493786021a1a499cd0505563512396c72d2bca18aa451d3f9114524a62ed85d1125122a613a88a892630cfc01b46bb99be0ad465f46b59ede0acc73a43f38d761ad41f9478d87f60fdc73d402d87f23be4016878c925f0a9470b49298a8224621d9cf1d056e385a173c47d076641b4173492187d603d423a44899242122424f8b5892432d2c2468b4691b704449de48c58532174c2f0801c84730adc62e8e20816708e4aa088c501660adc70a48c59e2e3bbc12e8daa847308e40598eef04be3cba059c001056e42640598d7e91233b8415a8f288f9758ec2c146a18a3e146c27388da80bf145428c805e8ac7231433585630d4209741538f448f371e6c15382b51ea11e6e7e582a11ef1158e6d882a71b75140e74182a51f9513fe1508cbe89fb18249e242ef85de394415b8fce85df0a9c1528e8a8043008415282ee895b3d341598e4887e73a3c1598f82877f13544ef84fa861737ec1508df885df0a8471942878d0e197c4fd86050d0909665e58def0616033a127c6612251065614d8e6281070a9c749406d9c920a84716406ba94a3962010c0211ca100de01b806b050e0eb2035c259032a130c01b806d01f608040fd83a1019e0bbc71494070cde1dec12783bf0992020c147806a849f0c1c00480110cc2093c04943bf806e09641d0806d01f6065426180cf05de501c16a810485df01b407d8195098600dc067825907420804626817905de4fe40048039060e0dec27e8a1c860f1984b3c42ef840231340bc805924ba03ec26180cf0742061447888710c1a500c16a800900720414b3c85bb0bc224849ad4259806e0c0412c406b832a130c03680fb017a01ac4b74195850e0654086c10d1ca50a1e1808036832b00dc180819483fb00d401e81b4832b00dc0fe8195030a0a1c3e58110850f00dc9c6828683fb00dc1d2806d01f600dc1778e2903fa0dec14342ef806e198412c8dc329590a1e0b5803684b30e9401b424f86020b3cb3c8285050e194c87241fd86024e340fe4195806e065403680fb040e4e62115cadd15a229bc6808a1483fb029c21f83f2838f07f473541a39b460a846d04195832a00dc183951c832b06540d190ff001a2d9a0d1c00d165d065603680fb006e033c18094ad006e0444a41822b077e093c01b40df8e925a74a12406b80da0bbc6c3806700d5020e36d86d51c5100de0368037167e003453e81c301062cec06d80df167256bc27f850326d5037e59290ff1685020e03680fb006e2cfc006820b01062ce42568d3d227e2cda041c06d006e2cfc00680bf01f6082c21780fb107500de03684c3167202fc01b84b70d3e216c5c78b3d166e3c6424b8de8806f00dc9008b42806f2cec2618b39166e00dc2a4808314fa4334592408387ba01b40e38d51112201840ae817f037500de59b8b3b00da130c59c80bf01f6287c0348847006e2cf2036c08303462cfc0ca8917168a2c9412c8b1b01be020c03681850f9a072487f8a8b1c7909660068a7d030a340c2988b430f9a2cf20cac08300da061406f81a3167e003453e8209122e1f340ca81c9168a2c6c8cd8d028347037c8b4806c81bf2d0c041c06d0106037c2b18bf903ee068c5b3807b04b1043621392fb016d020e03680df0ac62fe43cd808280db26740368983021a26ac44c899a821b01b44c1800d134d01b64ce89ab193e26ac4ce8929134e33444bb84c3134226b4036899906ee06143e680591d2a030c086492d978e366c7144929935626740c287cd00fd24862ed8920924f394c9be80b680db2674036807b134d0de6648840e80db26ac900899f133a33444bb84c31342030c067899b06f24e6c4c6809b00da364a47bc75f11ee1d72491cf35056a3b9a490c5e111e511e61ed84788b0f161cb4a455b8312156a48dc59120e919963a6866486ab58d41aa4919913a224a128c25112c9090e39182428877087421d490f84be3192486c38d22310eee1dd83aa8eab1bcc3aa490b8236407a3bac21d0ee9242601f8a5e86670ccc0c2489d98720612402d10f03091fbea378ee88f7f151440245238f7e033a171c2fb05c5121628d889c87a3148c3f7410998722bb2081c3d126260f4c71440ff890a0ee407f81090206298c82848eb896e03dc47548fd8a8e130c842870b11fa1d7406786d90561240630486030db923f62a391230eba470c47bc7450fad23ce3eb846b8e561d8207fc46b01fe211a2adc8f30ab6156477548f38b421c6c287885e91df15ac6aa48ed8ef623c22f2c5d9043217943448dee91d71a7c40448e9a27a2eda472cd2705360a9c69d48e381f6231a0f8c1f12101237e1b48bb6916322c46ea40518846164c02848dd8526008a46dc05f004523569c98bb691a7408c9e746258c3e1892463ced3141d23164628f4d056a3eea462c2a1054e3da23aac3670ea922ee16b86e0893b127467982af19fd127615582b51a7504360b08384820f12740838df7021a) (ReplayFast.packedGroup 6 0x250c2708031211608642bd851f126e183426f417b809e1384018908b02f624fc37785790ace1d820bdc4e109ce030e021832f02f5013e0618d4904f214bc69389410576344c6a68ccb03360d1416082bf1ade32ac30b804f04761f0420d94c2818709e406182bb0a5e349a061c0c30a3a147c1a985770ace1384018908b04f2118c2bc82a3060a104466583450ec60adc2708031211632245ca83b91721030e13c80c304fe087c3069534818715dc2b384e10062422c13c84632d06147428f83530af615e42bb856705460c14208834501860adc63981a10f69030e2708031211628cc51880c31911104615b8c84860b0adc64142a3856e31f213cc27104f2332c28e851115ca1cda13cc2791a4e2b94270803121160a8cb4182a71aae353465c8d6918d20fe40d08a3c854753d419d8cec84f300fc10c82bb014e2a4c15f85d3170a1a82138c57b0af235b210fc4e10062422c49b419b99260adc6b84031860a21fc018925d2106087c1988281033609c469d421f8a36138428880310546420c10f86451255087e2708d2711ca0f6435d419b855e00c484182ed008e1384989860f04321394273851d0a2235346a488e504f2323c22680a70046066c10f865304f61dd468986bf12790c16018851d216e420a138c031210619bc02384e12626183c10c84e509ce147428888e504f231fc22680a71a6a008c0cd821f0ca609ec3ba8a3704e234fa084c6030211059613c8c8f055e31fa018c51d0a2212fc018833502ca1cda13cc2ad056e34ea0b2c4bf00620cd4021851d0c0642dc11740318a361444018860d04f2105c0b286552a7d0596288851b04f2104c20b8165060a104463f86bb056e349c0a78d3a882300c413c85110a36104c20b860d060a0a0436d8411061a04fc63a82b7128e337a208c5110a3609e420984170db60a042bd84bf0062147c82f8331060a15e40ac8111082210d41d0836d137e15ec2bc85770ace32146398c8f1e461ed2297c2a7054a323a21ad03d074d10460ac813f19be0adc63a4279806210d47b3860d060a086428d851d0a2254d4a9c8279082227bc315892b1a4e1aec47c82e4886b0594018860d170a34ec47282b70a5e31fa0b2c5b302ca0ab4018860d060a146c28e85110a5e0abc647892b2a7254d4208827913de18aa0b2c2ad060a146c2888417082616cc297814f055e323a0a7c6d5297d00c60a78031086a14bc693829b1a85053e21a83050a3614445728165082d00c621a852f060a0fc444a8cb71a66053c01887e90f222394067954301f61a44126808f023e3184a888ca2912b10d429785b38536349a297c30519e113ae3748d64886b0c1428d85110a5e105c20984eb086a16cc36a894c886b0c1427084eb16a2144428d852f082e180c20986db112a35646498435128e35c244ac5110a3614bc20984170db60c141f88895126e180c4a3489598e6232464445b389c2159c02c85790ec6301a275c5110a3614bc20b860308260c1444a85b30db6255427583050a22146c29784170c06104c44a85b30db625424aacc9312a324dc4a3d087054a349a44ac2ed128e0ab4649452f926e3d9c1828159112a251c29785670af21d7a4a6d4bf0fc9251e2d982ad09d5250664781d5197124de2bc85670ec6138444a893700b214ba49bc93f056e13ae63984eb191114be2708c06897f1474288852f097d225665d81d5192512fe288851b082e19548b243a38412132c10243058d2212f425f84c10aee139c28d851d0ace144444a84630c1224dc20b80391ece54d435d809100fa09e46938065125618ac182857b0a3e0b5ca4b83a2926f24dc140830d11b624ee69382a5192924de35d8d270c8224aa44ac6910982114c43f954105024264472487f8a3a144439c47e59a4e1aee152829b18fd0c16107800106091a4628d851108261966a9c841089ff016452644ad85021ce21d8cc7503aa32ca182c4e10a36144463a82b7054a0ab466f8d27199218241518b85057e315c64c80fd060a0a04633430598ae334c28d851119b6105c1fc89cc80031384067842f060a42640008d2707b21824669829b19922b947b3827d19b6315c45f8cc2860b32fc1d884ff1a4e0aac1828cc887631aec000d0990002337a182c0cf08a613841ec842f0af615e42bb8567014e0b0415d81ab18ae58e46698cbf19c638d4661406d80da0a9425641f7860a3d3c15981f686ab0a941d84305854a07da0acc355126e0d541828159112a529a109c2ad042516be109829b1c9906560ca8e5086ab056418280b686a30e8405b41d183a20d520fbce4b054238ba0acc3050cc205643438689060216ba0acc159070e0e941a887e513f619640ac81f703f60c1418082bf0d211f9633086050d0a0c04a8e81588cb319843f28159070e25049cd830110fd0566330893b02b219623f2d0bb0d11056618281590a8e198410e860910b21f7c39c4659928e250433086090d120d4432c8207043a1f924a3c9410602251a4a5cd051a0e160a4a3c3052959251663f82ab18f12506330893ba1761a12348c2c115820b9c74446598cc242ec3428bf90d1116be30494ac875306e401b43518b5e19841a886890c120c1415c893706a316bc9cc8305297e1a441d48351057e0a1c16082ff0cb10d4615f8287219e080c1a88515058211ea348c2bd295919661738ac100ad)))) (q (q (ReplayFast.packedGroup 6 0x474c0d686f3003a1f3c2c0856b113a06cc1e8863b12521d940ba922b25a106b617e91d3113a068c1c9953f035a24c41d482c10576029c01e88c5004633f418f87df0bd618ec1f643938366068c17e845f210614120d9c6db0e6506b617e91d30986049418183012a7e24c447a81ad007a51f42cb88d6835b04948508913036223d40d981ad060a189c2b141a38346087415d86610d9a1b5c9d190bb25a61f7c315870d006d068e36b92d321764e8c0d183930d9a0c24181830105fa101426186750fbe00dca73870d041e18ac1cd82c30662237a202c6d725a642ec9d186d9223e529c831947709fa08bc19896a10b62001c1258405252623bc5db4405841e1fdc6528ec91c1e35fc70d88e300510ff645a899083470bf41808303072600dcaa190bb019e130c33a88550762026c463820f03450ec62a7882a87270c0ca578219294d0dce385803686e30acc64a43538606033a19ac03f11850cce841845e8613418401b4305841609c60068afc84bf026c4638df084b33e047a382611b79087e8558afc83e7082c9a5418b84be09d46d741578f8a20543e087e107f23be4338839280df0fe441788330fc21e3c77c80c100dd01e61608bca80bb114ca5640158a8e096434b807900ba096400a8547206a0c3438f874b0e9a07ca03ccce704b2055c2b593250666055c182856b264a46ec03c88a0820b04142dd87ea80f3055c02e818b19ce0c1418485910dde15ac2b6909906e201e4592418b860a055c2b5932504e246ea0abc30519ce09640ab8def0316087c199c7030e1e245210fc2d7187907965ad89ab2a622a1a0c5c157043e41c42a3807900ba339c12c871f0efe4c941ce818a831f059c315418b8e9a1c7c9aa85a90e9e1c34199895682af151c38f873919ce183410f90710a8e16fc182805d04b2005438f85a90fa6062c3218655106a1b0c7da88f1007e408c0c784d50886160c0f2815721be074a0c7ccf50195062e0c5948319cd062e673860d04b21f4c10f85470b7e41c4182807900ba00543888703066a0d4c2f590d90c3218740be857d2116062c16a847b09aa4264231418b99ce096430687030a8e017403c830520e216fc10f833506a617ac3e98619073a16a4a00861f11e200fc102818f03162b6c01143538fa6176c3a68665106a07944f2877511e200fc10285250375087e1828ce709ca1de410f85ff0eea23921a0c5470e710cce3a782051206062c0d68d36860b151c38f94cb19ce096400a87410ac10a8e4a282ad056633ca03cc25900f10176151820300b90a8e67387111e7d01762368547002a1ea41998341054601747148def060a15ac8dd82d726490c162a39071026a16fa02ed0df080a151c00a87a90666339c37b82590b521834349837500ba0b5c9928779106a15acb2f965d12ae091c0bf835326be0dcc182405d99ce18343b88547002a1ea419983410546096438f85a911e20ec438189150e724c943bc88350c8601742b582e520e204a42df43b19922339a1b9c7b317a10d4e5068aa88667339c12c87408613165498c42a38a8e0c2415185be861304fc1519070860b1e9427f8a171492291c1fe8a4a854715ac81a42798cce196c6f7427185ae37ba12cc185120a437c48f41a9932629d406d8b06802b245c26182a304b206a413893210029096610e821902b20962138c70b04e1005613c8014835306a4666920910e50a8e2a3872684e309c413cc71f099e445c94942719b7e00562d1854704e24c942b585bf23de1cfc00a933084e3130c10f86cf0da24a64102873f043a179210fc547266106a648b821f035203ec261854711fa09c439f93310432087449a894904b109c61998726843f53248c841a989861c7c2c889590f4214b40c28372833726040cd897b12f2436cb18807f12fd066e0cd820702f625da0cdc979001a25ec44c897e822b061408a880d0fe2267c0f989a30f7626320bdc1a90f5d030e33386de80f3151c34b404f80f2008a000c4e10002016401880c3009e09fc097966b279d013e061803f009e15e42b3817b2d062474665832f0ec609c45db417b818600fc10c817b054e349c15d80a7057e1a820bdc0c30fb62b94027800109c200c48458d571a9a35a46348cb907f2068452b40c380621384845804f000215dc2b3846316a200c4270908b1ae5013e00084e10062422c2bb851b0ace013c36689070db211cc061845d060613845a8887d0dd2030464540c3809e1b5c28e851b0aee1b643668473120e182400084e10062422c10c84e50ace550c13e83090c56203c275404f8062147428887390e6a4d343bb870b24f90006027817b2a86030c17c80008187182401885770a36114c09b89090db20ef4b36400182f6013caa1819b01860bec00040c3809e3d9c061968311fd066e2b385110b7d05ee0278f6701865a0c0bd819b043e15ec2b7851b0a3a147c2b385110b7e083c104812b03de0af449d421f833605ec027851d0a221b6409f84ad0619066e2b3804f09c200c4845857702b2117436c851d0a2212b4018851d0a22044493e883082f70ec4061c04f0a3a13f42888ccb1221013e27084e7009e030c02784e10062422c0cd8331126e05ec153821f1a4d08ee14a85ea843f029c15d803f04320afc44686a08337013c2bc84e509ce147428f89430652066c01f86308337139c272804f0652) (ReplayFast.packedGroup 6 0x18343e3409d80b60aec82a80368127016c15d82bf057a0c0c180809d0166024c8d38205006e0c5c1ab919d0b8502ce035809d035a000c3068ce68127016c15d82bd069a0bf4180830300d6016c15f82bb013a024c059907f040a48dc8ac8bb6816702cc577409d80b601ac181830101de027410681ec83e71d745db41eda13221ea077c05b057a0b04a718002813b06640f6405b81de027402d869d00061b4c035830306020bf410782c303e62e62077c05b0d3a000c34c82fd00d6086416185950df20c6c54688f2813b016c368869d23f2000a049d0832a72024a02dc05b00d60c0c18082fd01de000c161875d0df2183466583312a8a54d404e829c80b701ac17e824900b61524161875d0c1a332ca9a921885870c041924249860203bc00182c30db60924192cbb709de00da124c06b04320c0417e85950eba1be418d860d11e609240cb872d072e47ba161c0ef00060bf403583010dba45942779297176d08a603582190022002400c87fb0bee08a214ec20f173107ce19a80ce813b10041618ce480d701ac0f985b7013901ae0f9829d00d50c2e19b803683e707cc20741fd83c61d820f9c30b00d6029c15f82c1013a07f41818301259a0c940d680030ba62a4c4f081f326a90c96625809c8617599403541e38e9258ea04ec1fd06060c0404e820d12460c0c03580cf00d6078cb3282bb0dae0c040fe8303013a0834217845706133c947988dad117e3bca0f1c30103fa0c0c04e820d0a6902760fe83010612000c8fa839d013a16040f1430980d60c0c18083090b02073406790fd176d0c2618081fd1575097e585912f160908a61ce800283fb0c9403541e7856a37d20cbc5170a2a48a2080cea302023892035c06b032e130c18183011e02079c5e5830b0d9a1b642a88c0f1012119c4e88bef092e2f8c9008c0083cf141417e83010606065c0fe822909860aec78081e684ab1604b4d42298986264445a9201160107f616083010606065c2618f0101de00dc0fe86d91d1107f600182bb057a0c0417e81fd15de2c0418b942883fb14140f3c6d703f901ae0cb84c306060c0478082bf00d503be18080ee832f141436c86d706060c04a5382bf0576065c0d881e703fb3a3471c82551c85079e1598ea702021bec2e441b19ef60acc744419785fa0c0418185050db20c140fe8f2c81df55fc1848bb680f31c8c1a0405b80060c2418088d4800701e4001805b03ea31640c6405b835a068c02d40938072026c04984c90a8a440202dc1ad06060bf402d86d901de33ec04d40ef835a016c30386d90dae1054001830309860c2418082fd01de0ff412f40ef819e3864201405b8006130c0d84003800603bc03c830906060c04114400381de079c03c841b05fa147c2d581ad0ba21464295805b032e176418186ad0a0a103c91380a7057e1f2402086470005106e2958519299606b2208ca93081d08a610788e881df01e40f38309035a17641808bb7006e5ae46b380ef02da24c42ec85d30ba21c320f3c079061206b42ec830103ce2edc01b96b91ace08a40774353857a1ae20f3c1e70602483a0f3c301035a0c2403c86030c1a2c44474418d831a079c164923a80f306b403c81a38c06411203cc1a300f20c0c180820b083617220d1c1a3053b10d40d641b39e2a30520d1c07906060c040d18931007a41ac7ec41a3835a1c3c01b40798366068c0d68303060201e4304890106a60b0427b9451053901e6181835300f21b5c2824079835a06cc181835320e601e436e41b38db2130c0d683030366183442541a3835a0c0c15e82cb0346104422e8443036511760d6830308ba1b72221c60d08851176301844386a62f2a208c2bd03460c041818410886b0c0c33d80ce8823082caca439f843a0a5431c429d873e1042001c003056a37d475b8fa920320a7480740039f023dd47a38dbd00063e12219c20b0a69106e1598e24882f509415e843288271c4c3a843d1854a3f344538fc68767400c15b8e7086a7130c067432589860d4a10fc661294d07b615e82bf03d907f6181830105fa2bf44c8848f0942087c57c8d3d15e906b601b81ad0a8e0c24180841704320f444158295176d06c6181884a835b0ecc1818301041e068c0d882bd07a206b45e541b18766068c180841b170a06c40d68805066e2f2c0fe873f064a0afc80b84132a11106e1d9830306020bf420b822f00864c7220bc1a3035a1412209c8050ea60ec2208d5091f810f4617e822f008654d410c83b303460c0c18084110a9e06ec295818d04160ec4a7386950db60f44949441184320ecc0d1830906060c0410782050a8e20ac34a83d1252606cc1988bb707220da21e8c56920590ece0d182fd07a254fc5cc82fd2a6a54fc10c82bd057e0aec39283b306120c0c18082fd082202cc4e24411860234945db43d1834606b41ff41fd8d6a0adc15a8e2e835b0d4c0d1830306020bf426181ad0e221c0c1e8953f03fa52bc667820f1a1e55ec4898d37057633f43e787df0c764b4c31541fd87a2130c17e953f06020c0c20782bd057e029c83592cd03fa0cdc192902487a30c241e88504880b082c1ff43ed841e0ffa1e8c70309860c0c18082fd0432420ca9a8ccb06623df422f902f0db64b4c2d883d10ada083c5cc82bd06da2eda1e8c463084a083c2f587df2a2a2e621c9cccf1a6d06b60d182fd113a)) (q (ReplayFast.packedGroup 6 0x68c261805d0a8e024c298871708e2112c02486570bb61cbc10a847d13e616b40eb86f700b207ec0c285a5057e1574350940102fe15842b381150335159e2b38a091b12192453745678f5a41f45114561813605c405e898c8abb068c38b875700ba0e842d28019015e159ca68844f0aba0acc682455d98f2320c642825118f911c65e5876103c643248174093830a091439c90c30e42024a02ed4ad00ba0ca60ac81ad8a8e140202ec05d040207ec0d182030b4a12741e78e291bde001c00580cf0b2606b4820892d0e2e177438e854726ce583202ec20300ba38a406785932526080c71480cf0b260f3c00580091bde12740fd85a513d60ca43348583052a074a194ce291bde370c1d2405d8346056402e8159098641042c98e5302b2198434191432112366421f41e58cc21a0a0d1c1a303c9088e631815883cb42ec1018505019e318c1018505019e42840f28601081e029c66781ab0bfe31c402c94750446439c2c993cb0baa16940fd8561065206745bd845b0b7a192c56f862702e107962e985d1002a080c2d6855d03f608042b7860b0a0a02d466780cf215e164c261904108e206b40eb8f4300b21aac2078a93178e4a4c23e85792caa079476b8df5201e407443b83f91a81079635781e48af3406415a8f808adf18442828203008241ac207455d8a0a080c2ae4259856609622b3c2bb052650122b0c547129d071e0b681c68aab0ab474645519fca0ab473f454d8a56479a281c503056e0a9c727415f82be37c2298c5d50bba195a297cf310d7a3c3a292c4251f19145ea84800d176513ae54985d689d304fc12f44e38cee430c38585c08697294c5598b8d181a0d2c60a44e1942e29cc5818afd06962b8a26fc3610f950dde15b83768993226c84044bf855a3642254c2af056e361a1aacfaf054a39820cac35503291226b4385ef0e2242ba1bec37d06d1119623282ad054a3bd2236cc75055a3322233c4671e1a0ab470f4467856e172a06fc441089e037c28f84de88cb384414d8e1288bb00345894443a1120d9c859443b8912026221cc5810aea15ec2b683652d3510d62f788ce883700e49fc440188fa117c17342a99b960aa46c5406f8be201ba135c51b09ca22b20c5d4b504d6062a1e8ce831d021abc742439d9bbe33e46da43978002234a1bbc6af1ccd0d5e15d84e286831cfc48b43198cfa056212dd6170aaa0c620edc00d149d06de5e9839e813300dc04c416d855a0abc74940db8fa22642043c08718023044606800d156612942c481c301b6076c4654087981a00345598589010e2fac40d8537036e2e340b68a5304b6301c5ce8b42836f30342c4808717d6206c40e8c1d001a2acc0e19361247e30541ba86f1176d05b68b88bb6810f303460884a5001a2acc0e180fb041616241a08a530a9a021c60a961705be3cb45c6881f105212a40c8905d0f4e1e5c5fb8b01234602fc0b6815d036e045a043d5bb17ee0d045298c0d109a0f8cadd8bf70d5222bc606800d1566070c07d91a302ba2d0c606800d041634c449a9113010e28aa1a0cc0d182212940068ab301f6495c40e8c1d251a03548268bf7017e0034105883a864b303460a8ab30306070c192802906ea0ddc5c6834124ae20744148c1d0f2e4dac9468c0101aa12cc34f8beb24ca2f145804341893612842478bf717d634f46004325a8261ec460e87a7103a0c940718c0c864b30540c181c306822fdc2c983250b890d0605f91a30302057460390b90e222d0a192c1c30986487c2558c1117d633bc600431b839a0e446f5843b06dd0c0e19b809885fb1f243ee406f87f218540378634858732444784087810e008a14ec3f92025097e014830c8493153c1234243a62a54e419f4229817e163c5308ca7077210e2109c7a90d0907b68578470835b410490684ab10b64d0a0d4cfbd1b920fe47df419785e602720b6c2f50139043e10c821d1bdd042e229868681df14ac28b81ab259a06ea059c10f055e0aac7bc409d821621f404e80ef133902760598987013a27542c4810b10fa276c43989b12c2e0dac4ec868d0f9a0d22085c99d013a2754298858513b6042c4d893a7032d042e04e89d502da066c50c810a82db05b44de41978166261a0b6c09d13aa359c439800d0416065c0b695d511ba13ba0cbc31721aa0e34a37409d813a2762077d4c10e2203ba04ec09d1379042e3c489bc81df2764077887d22be05cc12189bc81df4b8c4ea819b09d202cc4c391dd137a0dd48ef40b3937a276437d809d8a162672049c72b0d4a1d82035c2130b5d016e01c8bba8053016c17e806b00061b6436b8609035a0864a3b86cd01260c6c3eb8197210a00a2049c05b000601ac30481ad0d121984161405b800601ac30481ad05fa550ca3b86d921060c0433e82c3176e0af40f883171ed500a617e806b00061824117800921061b6436b8f67082a06b4aa194770d9a0c0c180805b00523a24804901307a20fe415e82bf057610fc0f884771d6a057c8d381a880530c04181806b05fa420c00186d70db2550c7b3805b082a13f4014878d01ce097a014c3d1114e042c15d8f9d201a00a476a405b9e02364a001c09300b60aec15e82fd00d6420c1818301000620f40778191069a11946b5886d0462149c0dd8b852a72174c14c80af045259ac6e9820a8007024c02d82c100d6086404e81ad0006) (q (ReplayFast.packedGroup 6 0x3f946ba8f631fea37742fd803319f2184c1fc87bc83a352b47298661043a020401b81d10482205a137c2ab1eea36f47c08f8711f63a9a11fc6890bd6430419e41d19a460a1208cc13121ad020633a867b295a394c6a389330892114c22c821d21120c9c08c945f0f06073c040821d014e08fc011803d0615020608c8081050904661378081a95a394c844845908a6112433d86750cfa00dc0e894ad006a394c10e8d47098624cc1b080a7061a04643c1876b00aa06ac58080811ab9046634c863d0c4a0462193c43908850c36a2f8783039e1f540d5426f83a219f41378b00846b087426f82d50d410206729821d295a029c08d8081076208220e8d4ad1ca608d48d04157abce3faa073c45d040d01be1d9806f01ce0adc0e88df480df01bc15b8e7f1d1a364c721804d02ae389448783a11ced0c0613a827984f20fdc6e8829b1bb90a8e13a827907ea3fbc14d8fd084f33f9414d8fc684eb3fac14d8fcc82f705ec024404f9ace013a139d08d2626201c427426da142043c83486ab179a1dac2928278849f33c41ef4247849e130c9de42459e42033c3438e1e846f1394447821d0cc217aa0d6c5991ac2129c01583ab046d062e33e803f01a2029418c92fb0056033caa182190cf200c43299409011e1334a58886f062a0f943954115823a04bc02f40f39ef60a847e64079822a012403c80cf208205ec0794115a1ce033a03cc0cf035a164c03c8111022901e62a38ccf21420184a0a844d2082130c00a80490b4a2c24244957b067e0cdc38782450e7201e40c5852b0a3a189a122c6570bb6187c2b1866b014e1d5414c8d0506ca114211dc1a1068a0ebc3ec835a843f3e141558ff2842b30344ec84a117d5000e001873283e73e1c15a901c81e703cc50d400383e61944aa08931113a18ec3238513042a150486387010e461f7c01b949f0d823aec0018def04f2029c43390c0842b07cc328954112620ea410a8c8d2af5085632881f32a82000c6f7863b0c8e029c422849d0a2624c401b88c506720d9418f87750dc6114486042139c860adc7d441f38c8e1944282822f22ca425c323889d0c76194411791650086020c00e831f0475020e0418fd3056e396200ec1c70006071c10991650676180c00e82150a620c9c0f9838119b1020e1528082803b084c8b286030a9645cc39a871d0039084e14081c683ef10942fa41e9a93206aa0c5c18b03d107b6139839c83d352d40f48dc11b6907a613686b080df37d480790191d2601bc7d441d184ea40620dec00d113d0666002810b8216406c80c86b31fdd063e840925d1f1a118c0538e6882ff0824007820e821759547f986af0d7a3fd2074c099037a269a066c44d00820332069c7df0e6901b614c86ed2102034a02ec037009206142ca804521b6430c94b80e900ba1d840df875d0e921d1c00480a70e0e1bf45b987df1c5213ac09f825f05761dcc315818f07ca11c202ec0e9006e151c330810b00da0174383821280bb03a4330805d252e436c01b8185009201b438386fd0d0a11040bf8249045a0c34a56417f809208143ab817f16e6423c00481e9087d05fe2ca8049030a05fc0d181cd054657dc20b417f8cc2169414c969b00220024056851f06a60a8a02ec0e9252e436c01b81850a8e0124391805d0eba448c64687310cc2532c19586850332482a02ec185006e03a4391817f252e436c2ca8547009207443b081bf0e8e002402e8b7309d238a20e8c707030a00dc074872302fe4a5c86d85950a8e01242d286610eae1a141f384c508820174186822d05465a6c8b881a3996208120bfd297014e05fc0df87070cc2114c342410ba52e042c86d417fa52e151c3ae912308a6532c4fa872a81d303a494b90db02fe042c6f78c910eb905fe94b80e922620de43ae410b88a65042074c049164a00dc02490db252e043409f825f218606142ca85470e921d8489180e918920b241c882cb040a092402e86a50cbe1cec26a847b0a4e12b4a5340e990ca4b72061c0c311e1037e30281e48093080c0248c6301be033c0ac83fe81bf0124631815921b6151c87681a32c06042c07482448093037c0bf80450091037e0248c4d0986074406f417f809231340d181d102fe0124626850503a301241008203199e07b406740498402068c0bc8049045a042c17c89268217068c11682330012042c0e881bf060e4da20e8c1a3045a08cc004960b10d21bacb3c8547095a0e920dfc59503f9042e0d1822d046600249be925d00b20be408541678b261492085c3a5060e21c202ec2470df901261018201034605e402e80491262059c0df80cf20823d0c08582f9057605c456f410b840608040d18179009224c40b381bf019e164c207810b252506fe282817f843e1a0a0b3c04900db061400b404980ba080c02480cf0b2601b4898929280db0174024806d0406033c2c981158ec22f1c3a3841080db080c0679041098601b2024c0492082037e0ac850481271654235404980ba068c1018185009205645e58301077e01b42ca92970ec21cac0f182c102ce22ba036c54703461c5c12282f90a61012602e82f9098601740d185930a8e024c10a9293074208040bc8203030a169404d85310cae1c5c2ed847108961d5c024811500da06fcb5a81d101bd01b603681f706d238ac3f78343163104561008179002a080c04d85932526) (ReplayFast.packedGroup 6 0x1ec35595ab10621f7c85d840e80f7196c207401d80b2000c0b5837b019e056c850882705d6220400e824a80b305ac037835b06f6153c3be90dd0006312c14982bb00f6333c067906b035603bc96683cd0e6a01640e2874929a246cc229807f01d23db47fc8ff704a23e6a02cc00300b101ee1ad806f057e000c28282c102d60a5462588270a9e056485d81e50fbe071442494e702fa187498b84d902d6166c8a1870902d60dec3be90dd000603a403f8f6d056639ca037d38d02d501b6001850480b305c4017401d82d61e2c03d400380b200a400140139bfe0adc75940038006004c584810500260164584806f000604441238095003a01b401482470532174c11781671c320ed474940958a8e02540fd82010006016415d801300de04941d080010432495414a80c30c061e641179401000e428a061c7330e721c84386405980260164301822f00060e940048307012755040e340598006004c0498059074a030ca468009060d016646d83a50e660164306822f0012034c33381988187030c39980d300db1834b30400380262c2403680030986056401488f08007004c584806d00de0254088821902d6000c0b6837d0742081c47890bb02b219d41d8406d80260444584809500da0d440b6406d8216004c0888609045e002c004927d213e056458480950b4a07ec2a38593208244cc41887330a3a42440e994cf074201b20b6c16b00060da2085c01306a5041600988db068e05ac04a9083038e0e8415f82c1233a226c2008463158208c4744406fa8fe01ba069c55f11e1025604a809301a605ac1a390a481a7088c5cc4095874e0af41d6409380262c22036c247016d016600a837f02d5004e9b4837b05f20e240b585ad04da004c0ac88f105ae016436f810b03ad01669b4826d05f2004c0ac88f106f605ac0248225044e0eb4ad88059003206fc70c816d1cd501661bd838902d60564204959900b208041c3817710e2151ca9c88f105aa05942d2821901a6004414b819d2802024c04a806c81a723c484085a5037e074c1728095820a2722009c26d26d20dec0b58049044a089c17c83ad040216941c483872b62164c82084c306ca09ec2de82db012a0cb4167828d01a6004400981d30469034e1bd816b071241042c980490b4a0e1c10c837902ca118c845878701a600643fc40d380460a5c03680d286f301242d28219060e091c00c8321033a2294a00432d85f209b405b4095a1ca025400981d305ca1f94478952720b2424431086aa85cb10fc0b284de85b7110484088f084f705ac82085930092089417c885b266e420405b426da6d20dec0b58049044a089c17c83ad040216942d68389070e56c45e69357279e428466780cf015206742c9904109863d0c0eb83792af60f5c136941508b614442538b770eae1d14196426d819e130c2c990990b4a16f422984ab11ca0b6c13d940104da0b9216dc28d05b6042a1bcc4292b310d962c98cf50956108c29e9336868f01bc0b5833100061d748a1859b02b1084e195834704250cbe15b900e800701bc198832f0e664714121835b000605ac1bd8989074e1114a2a92b90ea60afc84f808280071ccc36b800286b74e2c0b54319932a05aa03dc07b16cd01be18c806f05f251da037c31919da4d3492e8083057601ba18cc1c727f200241d28307021901fe03f886a84c312a46ed4231856e40520dcc1b9056e20e20dccfe9055a3a0a00ecba70e660424118801c82d706e418c810f038e109c54985d30bb617840b58261043f33c40c9c21f055e064a1a9cb0901050c6618c82f9022205aa195d005056e39da18cc1b9081e1414053963b05fe033c8d9816a86173f341528e88837305ac0ac859b03720b841858b73021a002421f430b863205642cd81b905c208642718110837306e410c830b022106e60ac859b0cfe056c15e821d03721eac195430b82b219fc18c87ab09c60c2a190c59b0e560984382875e84c31cac35291b283732efc385832082b70984385840f0cee529c22b92ed0372227419f815b2af50a867e482a11eed00360068be6868b08241cd433d839a0e441b743398a961904858430d88464ffa074c09901d20cf2142c3e922ad03a604c84a5093e267cad580e884c3017413080810866529c49c8e5284c30984207867d061a1d5c19c80050092529c729845301e60a1417f833d934e12442518b592b562d2a142ce5300f60a14b5a4339881e529c22b92ed06550c36a53859b228627ec2078453061a03cc22b84530092166c19593db2256508401e843b0a2a028423a432b80920c2a186c59b22860b82185c07f165d0a161d0853484c33ffc72941d196060dac5714119805237ba016c261005902060068b3e806702040ac866f295a394c05381d10066033406780d12182348c02081130232133c501877b0dca10543468af515ee2bec2c58af8823300cca5680811ca6348c08980cf019a07440ac8285026a047c08c42858dca055c34f94ee823352b40408e531a46029c0688041019e03340a486cb04de3c3a039cd6700e5033636a81570102394c33085fd0d1200cc0e894ad211208740ac80cf1a46044c3f38749224627ec98194ee806752b472990890cc208740538081006617f430f823f006d00ce72982d3295a1b940198a25099a0332019c081295a394c16986e502320b44356866f04de))))) (q (q (q (ReplayFast.packedGroup 6 0x76001801d142e007c1388a7303862bf446880d306822bfc06b881d183a041491c83750732569a06bc0032056161c16f888915f62bdc4c8869b15e9034e0018aef003a285c06980d722a62b5206bc0031606007450b801f04e229cc0e18afd11a22b8c0e889c51a06096c3469387160214dc57d87cd25da457c57a8aff07920f040b480e10bd9034e001801f04e229cc57e8b0315de007450b88d1060a026c57181d104b64ea43468b0102ce0d2204dc54f03224444391838d151621e40b4816f28ba18c42b583c70d810076001801f15fa09c453991dd06ea007404d92391601026e00180e3103a307453991dd06ea067c0e184e115de2b54022d11503e243e448691e0803b000c00f8afd15f200742438af5091a2bfc1388a730b12070c022899111a20724082401d8006007c57e827114e616240e18af9008a26440cf8209030614e42ce8c6b24ae0dd440e8821183a451c94680d501362bd41ee801d0052034c57b81a70d1a538c581876d19d22042069c4c726f2035a00ec00315f2026c57a801f04e229cc57e92571042451c40f87a70b12070c022899103062bfc0698af701ae0074a7c818102ba2bec2108ad4803b000c030801f15fe09c45398afd24ae207460e928d01aa208c41f881f0c6e067c10480b50282050c176801d15f620b415b9384803b000c10485410b2e0eec1a283ff08964bb400e40d7800614e42c4916b229e06941db8afb02ba5a1a069c00324ae207c3fa858901ae2be204dc003003e09c45398afd24ae207c3fa8589038601144c8819f0412026c57f80d309822bdc06bc41f1179034e001801f04e2067c104854b14e62bf492b881d183a4a3406a8c6b06ea060c0698b0124722b5457784e10e160c5c8b1810923ad034e00192571042451c4c88539029201848a781a515f6057456a871101ad026e1f886ad005213343278f2705ee3c22022c183091e50cc9b5401f80062c04001810b132204440cf80f9024a2bd452e809b0a76007c57c83dd01b601146368afb02c2367c27a817925c6034a06dc003003e2be4088812515ea042c4c88a5d11a2130c57b80db108e059e3e68afa82b30584114401f8006042c09281590222067c04d899114ba37c425b84ab15fe2bdc179801e82b3000c57a899109460ff42618afe824b04942589296824b000c07c920115fe042c4c88af90d1e4a5c02284bd1d2a2bdc20f81de8223000c0858991142e15240888aff09862bdc58085950b7e1edc25b8a73081a2be2088c00302222c0494b800301f2042c4c884b1097a2be457b841f0d1e163c0ef41118222000c94b8b008223000c085899115ea128c50b8111024a07d45398ad50006042c06d8af715ea285c2a4899101f21d9c8a58afb22f20ee41148e7f1ff60574108896706ba48642d88de70fb20744a9490952a0e3e72092c00321b62c02088c00301f212ac57c868f0b261d9c356810b13221edc53981d103ba1c8c41b837529e1042e001810502165b0450b410b800604142ca810b15fe133c949410b8006042c57b81050b2a1ab494b80452cbe12e457d8af5086e2be2085c105098a4a5a082c003160103e600180151605007e00180fb085e097c060801e81df000c455400d80060032074c56d039a5a6a073c68b0a7a2384267813d02623bda06fc3e908d1034e0018ae2812b10d419f407f80062d0a03dc00317c101e60018bb2809b000c2e7402d809a00b2024c0b7295a1834024822d038e1c2c06f406f80062eda036c06d055e3a3c35b8e8a80db179c1bb8e648093000c02482250056183466582b1016e071c0f286610b361d5c389806d114a5a6c00182b106360a4c027820902a101b600180b7038e00ac15888a52d360c6c1498241051a18740a882090416359c1c188b70045016678782ad1c49012692e810d0092166ca0180090dce0ac401c81c72186000c30687c30cee10bc35282490ee609040bf830880934ef40e3403d9c7e0adc7d04003807a000c17f835a807b080c00140258066064a00ed57d03c9000e00e80250006103c012803d0006212a01ed0e7208200f40538049000601641d292cd06f60e041c94059804a000c17c80790136079c6de403d804a01b2017c5d32cdd0096001802f003a056401e94a709861984012403d82f60072017c329003b0c640b5938b003a01bc0b5800306f60e9ca2a8753007a00bc0128504805f01bc001816b003a0dec1d39455005e0a4c15f875300b100f6037800302d600741bd83a728aa00bc14982bf0ea600f402cc1c500f621d201ec16b00de0dec1d38003003a515401782bf007a0db402c807b840e4ae42e691c480b301bc0b5837b003a0e9ca2a8753000600bc14992cd05760cfc429817d01ce026c0b8403d80de05ac1bd801d074e51543a98025000600bc14992cd05820afc2be8367066e0c0c01e8ac105ce518480a403d82d64374001806f06f60e9c00e9455005e0a4c9668367066e0aec1a6857d05820afc01e95ab185a026c0b8822a807b05ac86e800300de0dec1d3801d28aa00bc14992cd06ce0cdc1818753004a0aec160803d02e207cc570868f15b100f600e81e8805f1d4c1b78749081e009685d8682803b000c02c94a700b205ac037835b104e153c3be90dd00064284067815b00f600749ab802501460b1407c803d079a4c6c01795c70ac501ee067854f06b2) (ReplayFast.packedGroup 6 0x18b495c84bd2421019e00a80bd0e32079c1c8868f00ce40cc66782bf05b2399a033c293002a02f438c81e7219a05ac0c38391039a1c6c248868f04160bf403389b70aae21840068795107e232c08b8d770d8a0354030816d0c5a3b6495c4067839a0e44149820b05fa001c00a80bd0ea643340b584910b3e154c2ac873d22ce5a140b6831f00ce00341ee879f0a7601c2033c0150b4a1efc25e801d037634d47308067244e110c0e8410580de039c00a849104121a3c03f8105017a54c41c781e681cf082434780e703f209ee0f3836b00de0684138c20b00fe415413884ee83070e348ce831700fd039e104868f04f606845c581e7252a074c0b6848301ce05ac0378183001a132c7958283921a01fa0c1c1830906107c0e1868f248614ec40187ff0f72141c9af87690a11039e2a38d3901ce01ba13dc2090d1e01bcb53836b03cd039e2a49151151640dcab2859101cd09c63c482950f0909b61b9875d0052009413680b710b21cca136d2fb268a550a132d661087d098e9618dac83db0a3c00e81ed115209941318db884cf078c38591ac84bf146c0188c9c84b32334803425184a20fec1fa8db7056a3792128c251056a3dcc7bf8db908623a92128cdf307ee402a125c3fb07ea37941538dca849309642014247882a08d400640858a5214648418658809f021402742459fbe0fe47f3424185824bfc0ad90a88467111c1334203a106011c307828129621d8c3a3804b1231080609f83fe83f70bec84141ad8d0e27d439581ac836f11240638661211208742fe832721660d8442081b7239a0b8a0bcc1fb0332120c0bc41dd8d424382078c01505e603c20ebc5710056228a0e8d3cf1181005e0698016833b15ac32e872b10c5066e304866105325a6c004802b046506460a282d90dc906162fe86d509821a120aec59b03c61d8a0a0c14102b906061ab82d102bb1fac00a41518376420c0a88137025e04cc20a800d02ba059c1fb8f1e82cf06ec0a8813702663c9a0aec1bb02a204bc0998da882a306ec0a88d8f027238720a8c1511ca20aec720801d04ba39ba0a8d08305220bbc7b38d8f02ba3a0420a815082bb06ec09f8e1c82a31e34006409d87f2003200ac151002a02720a8c09d02ce06440ae819b02a23a640eb4167a1be27220aec167155e06020a8c1dd10a207420a6c20103320614252819c823307c407881bd029a00143a191872472080c0028015113e070c1ba93871c4503c600a800481b307c406c859b23a2026204bc77b012d032e0b6815102d5025e06580970231032e0658097005223b2065c4c3096e05742b4803f251603c406541f583ea558a11ac50305de0fd41fd82a91bc9000e00182448463000c1a2422d8006145a10ac003042905fe001817e835b000c0d640878006021a115c003064906ce00181b28453000c55e41a38006068a111c0030695076e00181da832f000c0cb421b80060e8a10bc0031e010276001809c8423000c319420f80060fb2106c0030809082e00189348413000c60a4207800613da102c0031649080e0018c048403000c1a741fb800617b20f9c003171107c60018c1083d3000c60041e780062aca0f2c0030fc5077600189bc83af000c4c341d380061ff20e8c0030625072600185648057000c01541c58006082a0ddc00304bd06ae0018208834f000c10241a5800608320d0c003171906760018bf48333000c5f94191800627520c2c003139d060600189d882fb000c59d417b80062ffa0bcc00317f905de0018c0c82df000c603416d80062fda0b5c00314a505a60018b7082cf000c4ce415980062cfa0a6c003156103660018bb4819703b406540978006025c25b814d0d9205640ae85b90ad230dc9818204812f03640ae8097029a1b2425b856908e614a40ac85b9037503660ae8037029a1b5c26184b70d9220240ac890b0ad211cc29385b90ef634bca034097829a194425b814d0d922024261946b02b204842b4847307d62e3c36b8097007203620aec003096e16fc28a88eb265e13da0acc5c70b8a145446c4155843608640924151892e05620a6c0292769049640c8289003904261f083f900d503663bd9406818704240064059800605fc02c409fa076030a040c50508aa426c1b8894a8097152ca174043a6221062013c0031e36009c7738a1f00863b240bc90ed01022cfc53e85390566414a021c003143e02640ae8f390342054459e8dad21da2cfc2918131011e3cb424f800c804f000c013815d0132287c0a881a125f636b479a827f050614ba013c003030a3b240bc896912c6010c8768023029a055478982170102287c59f88e714fa14e42c4905323ba44d406c80270686012c04f83108223000c5d7410b8ad215f43b041099e623cb41fa8f24820b54ac178801c81f303e4532946481f33c3c79681371c49038e2c985c481c31c4c47b40db8006405c7ed40d791e2501c3048680802f227400b40d38e160172006c00d01b60174001800d124a1ebc06d400d8006034c5c080d70019034e00180d3006e00348a98baa81a7000c5d591710019026e432809a801b000c5d58003148e034c29c800d154e16240708bed274e2e0406d8793166d03868df80db80062faa06bc00301b630740068aa726c2035c5f640db80062074069902b17ca0e2c59b40d78006437c5d540d380062f9a00fc003041d)) (q (ReplayFast.packedGroup 6 0x714a5394ad057e0af406d4043805a16542cd85690326141402180ce80f709b408c406980d20f7c034802d08fa16542cd8033295a394c0678d2302324a3c0bc4069805a11f42ca859b0ad201a403d8029023205e401e93531a3a0ef489281231e7a105203dc015019e529c15f810080d300b42ca859b0ada15a402180cf041a0634107404388fa00a408c8179007a4d4c68e811d0bbd00f6006807b092a0662016c043016a01a42828069007a010c2ca85990b364c4c04d809d056e02cc09f80150376007c060828104ee067c80c8fa9065e00b46fa40b380860adc0348f34813b04f413f81ba8137010c03480b5038d01c615682b703aa3b3a034c03d008602d42ca859b0ad21d6403880691ece182405b9535267252fa034d4ad294e1b6409e806880e3010c159803d016a01c4a5694a71b7a0afc75380fd002a04fca4d4071808602d42cd8071012f01bc05b40718c12010c3ac803d016a166c36c9087174e06ec09f83ee807b010c05a859b007a0ab40d8830b1fd600a4a5f403d808602d40dc850309f60aec01e827f2a720074028c2b70c3500f62cc859b008602d427d93131be20adc803803d082a0274808403d80860adc05a84fb0372140c15d803d1be20a0400e825d1ff9010e2cd8051019e1664038800d07a6025c09a96710262010c022c21f084d010e2cd859907a600340218cf10cc2009434293cb04c5010e3ac859b0b32394c0868043226e011478d95731b59025e8048097013603cc13a8ae51ece0a746f8409b812e033c6918cf10cc237c40ab8f7b05f60aec69682210039025e80a9283056a33c47bd408782660c8a030c0b319e20182038c05100e2166c0678097010e04c46918274812f16642cd8b2a810f0144038859b019e021c67884270eb22e0caa14087819e055c0c98e53023e19840c2812505a609bc07c40718b36033c2cc8029026e04bc03883d9082a2b942fe908701e501c6067812f026e04cc038841515ca2242038c0cf026e4c4c02092610f3501462ca805100e2071471240718b36165402880710ada15a40148e8909ae03dc8e582cb01b50146028807080ff397c1578e7c80e3166c0e380b7295a01be13694be80d3135c15f82c12395019e73c8d8d1d02105404e40618bc6325a02fc6d504c5014617680f8808b457c2cd9313002e13fc0ed81ab1d0d00de02f909d0e6d000e01b8015000603bc0f381c302ee019c104820b008a07a405f81a1044606cc681938704b614dc0b7848100e20032022c037002a000c0bb858901da01440b68045001a12cc69081f1083a161c24c881f0fea22f2022c05102da000c033820902ee03bc0f3806f038614dc2498d03103a068460e838d008a01fa028c037002a000c033820902ee03bc0f3806f08de12bcae7915d03e21a34006836b093e06847969171035500de0018067041205dc07781e700de082c07d81c5010e08ac0b5809b034206cc12d92db042a126c0f48d3d02d9000e033803703e20184028816d03a6000c01b81f10a8e12c4034868d012e411c20e80cb03be0052065c0030a8e00dc02884b100d2025c82385690d1a019c104907704f502fe138806e812f1a8c1f180ed05b20b34a3680d680d3000c25883e300a205b401b81f10a8e4124825935301da15a42be857f002a51b468c81a71a1a007417a944b057e0b241b7806e80a3000c02881e727ba00dc0f8806700c10146033803703e20144030c06103d101460ec8003097a019c0718051034e0824adb868d06d658bc0d040518006025c8ae81e88007019c105809703d2000c28684b903ce01bc02885930846537c0b580bf00d205bc3ad83cb01be1b0205fc50d03660a0cae7406982c21634a0983850f6202d42794051812e07a4001850d03ce00340b6805102d601a4a0987b10c6e02fc950816e817f1644006805102d614ec04b81e9000614340f384b900ce082407680bf03420dac2ad868d08f101a604b81e9000614340f3805100de070c03381b3030601a405fc95300fd01a6006816b0a7605b40b781e502c20b72028c06f012e07a4001850d00ce31ec0ff805106ea2a040d94051812e07a400184b903fe558c2b4800d18f605bc29984dd00de14340f38067041216840769291151611d434681a107b61c6c0c4843c800701440f381c3012e07a4006854700ce08242d0820b00de000c4be81a700d2068438d818910be0dac775868d0ab21cf456383db090a143c2a1853302dd01a60288547012e07a4001897d034e01bc8a9807e800701bc02881e7006e07c400680150946019c10481d302da02fc0018069229601fa034c1c303ca01fc8a981a1257a3bac3f994f6800700540b680bf00a200dc0d3800280a300dc0f8800d002a128c04b81e901ee01440b680bf00de43341c8816b01964ae4034816f0a56246c3d0888480a300540068593095607d40b5805122f5025e01b81f100ce018201bc097098607a40e9816d163a003406a8015005200dc073816f03ca040c07f8fe481ab130c0b6800d08fe133c014885b01aa05bc0ea816281cf130c2a38591255e1c448c881730a5a3914abe83ce81ab05b442d81e51bd101c634d816c80cf437c0374061820a01fc03781a10412039c00a871903ce43340b5839109221a3c05e819700ce0cf439e89b70aae21840068795107e151446581171aee1b1406a806102da) (q (ReplayFast.packedGroup 6 0x2be8989543054102160218079016a04dc3cd80af02a101e65e580af05dd011603180530086011407684b50856026c0688502808b018c02980cf294e014c03c80cf07c6018c0228609096227bc342965701ee030203cc053019e06ec03180431796140c10c827704fe0a042588085040601e493186a70bf102165e5870b2805018e029808500c5034e19894028157046417d862f003902767bb82b31d01018e15f82c100a611ec28a852700c652ec84385fd0e61018e02980e32ce20afc16080630402014c8e580d30eb9018e16082bf08f60f8c1f4805301c61ddc00b806280f300b43b1903f0e56089c1024063801a0bb401684db02320bec00e822f0c5e18340a8903f056e01e42c4960880a7169c01680d5084656ac02984ab095e018c16082bb057a0afc991847b0a360fa404e906b035e02ac06b80df06c5035e06a867f0e561dbc3b587a281570354106867f0e5602ac3b7409d895e12ac21185a7005a00240f1937f013a1d84055d13101d20714a4d409d8012078c0dd842f005a02741408f8d008e03a40e2830880c7014c25781bb0956108c0ad800100c602ac1128205196203060e283ee8157014c257815b00c6108c01680ab24ba4fe423140ab80a612bc0dd815b0502027406b82770002108c06a85a7044e02ac3b7876b01ea1c2c01b40ab82b6014c25781bb044e03542558281013a018c06b8277000256ac006802d01824dfc7ff870b01ce1d8c05587810596112c38e822d0b6a06a400f892e81cf4c8c06a870b0ec6054c33b80231232145445740d78e420a12060c0d50e560fa435392e90bf20c3a031c0010376108c06a85a7005a4f3c1cb80a5007e4d5c3a48205044e1dbc35381c080a7108c01680e302b6018c17d908300a5018e21180e302b6248402181bb00c608141138225061603542d3802d072e4d5c186872a8097012c44940638002108c06a85a7005a1d249bf83970ed6011c314404388fa010c0068063002a128c24580c101ae130c0bd80050d52421483c84f081c70b0415f847681af010c0068063002a128c2508029112d018e03180c18052010c23e8119252e00f2057d5410105018e014804308fa018c20580af0182057416080d701c6391c1f980d881c700a4006847d026604bc08e80c72b9a0944026860b0465035e23e8063081603040ae8043005a032c306845f03ee424c9be8a930662105a060c0af08fa018c021800d02b6030413f80d702660f1402180df8196080a06bc15b001a00b411a876501961d8a060c15b21060cd42f98246815f11f4031840b0102056c1408ae50665020601681fc80c711f494b80630cfe00a4021847d009a03b418695cd0eee0902031c08100c600a43a48043001a035c08c406388fa505494a8515024e41bc0314081808611f401680af010215ec2bf80c1252a216c0998139266e18a4023815b05f60aec124801c818303540148043001a00b406080c70232013442080d7893e01e2060c029008611f431480cb01820132065d08b0e2a4972060c15b05824a42040c0af01aa11f403185a726fe566c21184e700021fb4040862880c700a40218063009902be0578029008611f408c80bb00c601349bf84230a22147c28e851b025611d2057c57f0052010c23e80af02b60b049489297009902be057857f0cfe00a4021847d005a030409992fb04fa054c441866d022a454402640c18afe11f40fd8628815f15fc2ba857b005a11f481180af0c5207ec0ad40bb8b4a169c01580ca808702ec17d80430182035c1f28a5b0c821c84841815b05825452060c0432b5600a406c847d252e030457380ca81af11f494b80432b5602ec17d80d50052036401686a508160f0c19a815b04ce032a06ac219043a056a065c17d091a0562060c079091a044205dc04308fa00a4ad58fff252e084400240818eae020204dc3e320da4bfc2a59522812f0afc160906c808b0f8c2d381bb016609fc14082730a3243aa021c47d252e010c014814c808711f494b8029023211f4016817907c6010c0998127027201148364085850e042a022c0bb10165a8484191250bbd010e014811902f211f40218d1d20da15fc16082cb03d60114097808d04623d9c5cc40459a3a15fc2be857707c6169c0a183151015010e014811901da05e2016c5690b361654016809b008600a408c81791a4200f2021c0970b32166c0219313005a01140608085001a024c1fa807e8127221c2f340858b3600b402185992626025c0228093013615a42ca80c108ce0484478847d0ada023c0468085035634740f7817911760462060c0970b3600b4021859926260114049809b19e204b41ca409388fa105400680c119e2092c2f44045812e16642cd8043262600b4a9c8093001a0114060c07f07ee02fe13084a9097d01fe03f82ad056e3f8a049c0432a7216642cd9313005a11f49188043012e024a04dc0970b32166c0219313005a11f42ca8015019e026c00681c7016706ec13f82810829026e25084970331025e02186090b3600b42ca85690136025c23e8029077a04640bc93530079026e02186090b32166c989802d0b2a15a401f8cf1253601a40c5800d005211f413c9539054501a623e811925fe11dc0bc4043805a16542cd856d0ad201a4021809b017e04cc08d8033016502fea5394ad057e00a4059c11902f2347401e409b819e) (ReplayFast.packedGroup 6 0x52c0c082d9073e004c00e84fd04ae06d402c814e802700a40108001005a1d2401b81810296198430482b1051a1b540a7844100921f7c0098772806f0a4c30482b1007254d420d80e50faa1dac18e8deb2a76051c22794bf097602c2014c6610042182400082b1005a5a6c13280278e8a1d5c2e0402180020ae2009c79d0de9000601480430026009c025800102b659c43cd400180ce010c0098027008a0084031804b007e028410c8047001a00b46af8001023204bc3178259003a4974846908b019609dc01b840b0ff1019e0218013004e01140108063008e00341538d1f0156000601380450042000410c804b008e00b406793cf072e02a405281750c1e422c06589290edd018e7e482a7202100860258047004204dc00b84d88097009c0098082808b009c00980430c5a01140258bcb050201e2025cae502b659c2023c0270026011c0dd804b0502056c0678bca8097009c00980830096011c0dd8027002659c414f815b097a09fc3ae8ccb2bc6007caca404b808e06ec0138013008600b4281879b0166016ca5780cf0192000413f860f03ae111c05283390edd011e01380130086011c0438502808f009c0098137027e2e62022c50315ca1e6a013c013008601140ad8047004e13040258ae50615012e0238045004e1304009815b0cfe016c06e4027808e009c009804502b63d9c0dd82810096152c225867701aa596438992488097004c022815b03760a040238f670086105422b830a808f004c022815b1ece19dc33f80d5009606ec140806300ce011a031c06300970bec040811900960034009804502b60074aa1862f0fed02060258013008a056c57283ee8097004c022815b1ece19dc33f80d5005a020409f8133008e0a04841823d10ba1d7a023c00d008600bc02380cb009502060068013008a056c7b3804303760a040318067005e422c52c885b003d019e009804502b6009c0dd802b005a0e5c3ab8ba680c7011401380d500421ebc26c4027802601140ad8f670002010c9a692fb040a4974031800d005e11046588027027e01740e24027802601140ad8f6728ee52840da802680c7004c022815b294249747b392fb269a4fe402d95e3098212f400f83ee808b004c01689f5290e01147b386090e56018c9fc934d040a4974afe806700b6578c040833d04350206022802d290e27d4304872b0002014400983ee80cf0114031802d290e27d4304872b24ba3d9c9a6800100a2004c0108043001a00bc02e84d080c70114304870b290e27d4395802d0ebd015e265929680a300fc97d802b2b4101160098043294e44c4079401380c601140dd80130cc20afc15e82bb058208740108043002e014426c84d70cfe1f7c95f821d0cc219fc3ef86fd216d01460168051038a019c2e885d50c12215c02b40518b56072406d805104a9019e330821d005a1f7c13580670b56072412a80da80cf07147964063808a06ec0098661057e0af410e8021008600b41408d2d0bfa005c32187730caa1cac4ba84d90872036c0e284d300ad014628f8b2c808b014402282fb003a0aec021806700c637c2033c0671e8209747b2406784d2094c7ca4063825e04e402b4051827a011417d801d057605c2022c2fb003a0464009866f0576010c176802d000252fc304947704ca00ac0228441027e1304262879d001a18bc3638843104a415444481cb03e50116009860905820bec132839f210613f4a3b95431ece52fc00e82bf057a0aec02181430c521324198815f252e05fc2a682428027018c009909919e20bec09b83348027018c15e82bb00a206ec00981bf0eba0ecc004829301a6084c92581688027018c02881bb050209fc00082bf058200840218013008a136426b821d005a118c81794350ae2109405c8762808b014402182c1057e018c0dd827f0502004c033802109b2093415d80470406101c0698ccb0452007c02240679ffe0012009c0151be2004c07e8e1b07a206f40e2405180c60aec160804302320bec00e8067010201441e84081805a180c117800903f9019e03182fb057a0aec160813f21b600b437c87610656204c3ae83310e920d3411640638a0a00b4029c0a703f9011602282b71b563b147888f1704763bba022c2391c3d00be05a8067054a3732010c02100c60bec00e80450012014c021812f026e00fc04082bb012e00bc4b54081808a00fc031813705f6007408c805300861e6c4fa80892266003431780ae8043018c17d801d0232014c040808513ea0224899806302320bec00e8081010a010c0298089001a18bc0108151016a0a9409f8efe811303b425a809a810b010c28184b5001a18bc03c408180c60bec00e80ed02320114004805300860b0415d9503001a18bc017808102ce52fc01c82b71f4e400412e8df28103014c022800900c60bec07682c12a0600bc08c801d001a18bc15d8043013a04f4042402f805e34b40404085827e3bb2031c04500a6010c0dd80cf002e02141f1808901ae030416082bb057a0afc0318ac12cae15fc06d820d1a5a0a2a06bc1bb0112011c14081e08183014c06794a6810b033c0dd84db00c6303c846827f042e0a040334063819e0b0415e82bf289a07142768057297e3ca2022c04500a6018c04280cf0086005c26d830a816b3a041528fc8810b0034021811905f60074317808513ea44cc057948d0041)))) (q (q (ReplayFast.packedGroup 6 0x405b801b000252b400c800f0bfa198434280170002006c1588013005a54e4117908322ca09940038009001611843cc8729239a187c012812905aa220c264833113f500960a282e9098a0d7c02491d280470a4c031802280431984056806505aa37ac14c40178036000405b800f0042000400d82b100321984a5f8017009232b43b940218036007600094ac803700b400c800f00420864aa192fb004a00ac01f801b144a0034009811b025a04d4000802913ea03142248301003a4222014c5fd0e56473a012c6730c7e0382010c01b0026046c09a800f00320004010802f004a16944c78033009900960008019001e008401280cd13e9009602580010032003c2fe802d046e1cac0129023023200a433988f70e260812017d1250bfa11dc32f80cd0d0900a602580210032003c2fe8025023219cc11f8098804b006400780210bfa000435686850cc2394a010c01b002604b408d81350032003c2fe8001005a0354062867d0892031c0ad81e301b2422402c801d0cae08dc35286ff036d007630f861903b9006e00786410032003c2fe801b01aa007419092fa803b006c00980190cfa036400785fd01aa1a940008021026a056c02c832712e9006e0008019001e17f4010801d003600ac97d8d46804300c411b401b8026046c00c800f224a540c09a85fd000200b4811801b289200fcb2f802500d2055a00ec019001e17f400087470e561a1410c8024803700b4ad0400f8032004c0078135025a0074512845707b20104303886f007614841f2801b0a7e00b40ce95a0803b004c007812d026a00640008415001a008414d8029005e087400e402f9b9a0fd41fd8dca80530004010829b082a003445c801d1f923f141fb8dce803b000401680a70cc2078c00e875f2a864becb008712804310540068021005209146eb402987ea0fec6ea4021882a00f4006401d882a003400e804300420fdc6ec82ab1b7100864598fe0803b1054006801d11620fec4458244803b0fd41fc8df0801f0004a5680190c12003c010800f0032000405b801d09821334a5f401d8032000405b8661001e0ac402d8415013e4fe2007c01900020034007801d0052133c33e8191211a00bc0ca4029803a003c00c8001252e1314a5f804503290076007801302764a5a007c01d0032000400981ab016e49fc007806e803b003400c860900022964014908b006e15441fc801c808b003484694bf021100be01783f500d500f67f38dd907ee3f8201bc5551fdd00766ee82ad1b25006600c801d0e16081200ec02d178d006601b8001003a23c4714810f002600b43b181e3001200f403f8019001a011404986030e56190c117404587ea0fe40dc813b017d0066000801d11e200b43b181e300121d143a3903f1c52043c01a8019040900d6301864d045d00660008013003a23c48ac802d0ec61d0c0f180090a96043c7148037007a15cc07583e50e56089c02b80eb0a4e14a4714842b02ca006426681190c46198c038806c803323c405680190012043c0dc8145006a023408c81ab0dc20b5c3ee403d8e8a1d1c000860f07aa420c395864d011e580201bc001003a23c47148013005a00dc3b1903f0afa1d0c8178765031e32d400784c5211613e40d5403782160004714802d08c632d4065401d8002109c016801d018a07f200ec02d00a6004c09a9297000237bc01f801301a204d4030803500f5004e000801d00260e5201ac03d085605e2009c01d002600d4000824e806b007401a8013018a099c00e8001072900d60098001018e00740628037006a057201bc01d000200b46f782c3207e081201ad40307bd00760098001005a012c01b8045018a19f4023843f03c6017c01a801d09ce073ca9690b2803b0314098804b0faa1fb4336807700aa00740008f8f00ba013201ac02d0026012c01b8045008e03140f1805f087e115c01a80730e160252031c02b09ce073c26f8dea80bf031421f8449006a04c4aa192fb03ae01d43ea8deb0ed6139c26f4047808a004c22b8037026200040ad95432a72023c151800c808b004c01b8131006a498402286092a86023c000953929c2030a022c0011ca500de13680130096011c02f8cf10cc200dc512800d00021a142fe804480bf004c0258047014e078c21f800108a619f406c80c702920e0c16a84e7039e37ac85993f900b302ec4c7404b81aa006a023c0130002011c025867d01a200fc012404b8096056c00992fb00a3138caa1404b808e004c00080d1007e395a023c0011ca6004c06280470002560c05280a3015200b497d8609005652f44f7909121b6097a023c0012b06004c01b8a2500be003201bc013000200dc22b83d90082181c00d80d124c202a40529583099a06b201bc0130002011c01b821d014e198421f818502923edc168804b0caa044c00e404baa864bec32284130c9900de0238013000200dc3a387451ca608643269542806f011c2fe8013005a00dc10c954325f6012c3228320808f004c20a8453099a27d40008155008e01447af872a80a3004c229802d006e012e0188050808f1054229800119e207b2022cda5008a0aac6d083f91dbd011677182ab1e15010e7bb82ab1fcd00de0008e568027000400984668043023ca9a4013a1b60004010846d00261192014c08b2a69008600089c0802700843048001005a00a43a480370282) (ReplayFast.packedGroup 4 0x400580b6801b0034002800f0836182401c9345045d004e339867d000a003c20d8609007208bc3a4800100160ac4016807d0046008414984b308590036002800f0836182401c822f0e9200040058007002a4a5c00b800d012201f400f80130042041a00bd2970016001c00a8001002e225c250801906aa0ab414d8e4e80334a5c1f8800f0c12001401c822f08361d24000800b0562001c01694bf003229646cc804e80330054972831b034a041a00bc3f1000a003c20d8609007208bc3a4800100160ac4003801505e6128c1aa82930636013c0d292e5020d003e00e800b800a001cb318005001e035433e815b00a2106a002c0170016000401680050ec237bc05381e2800b002c000802d05c2001400b8007005a033c22984490a02171410389f90a22068a002c017001609b40038015000200b47298d9b032624cc10e87490ebe181406787c3089232c40e2940b0009005e005801c8027007c232400b800e004c84c801304da001c00a8001005a005ca5f87610016078a00bc013002e09b40038015000200b402482c70ebe02b40f1401784da001c00a800101e202f47354013800202dc0099543007e2dcc10c80070002089c21380cf08a6115c33b83210602177400680350829004e0008426801f001c067400b815a0b1a003c26d0036)) (q (ReplayFast.packedGroup 2 0xe40038011052620040699142800f0014007841b00721d24000800b05621824117804f002e0c6c0038015034e0034a5f80131d41003600c8001000e0014007841b00721d2400582b10c1208bc02780170636069c236800d005600b433e844b08820124011879d06764bb4a494019800a003c285841a802f) (q (ReplayFast.packedGroup 1 0x1d240038d9b084d001e0028001038d0016000802d00160ac400280170cc20a6400488a5295a1824117802703350016000800b056200140168749001e) (ReplayFast.packedGroup 0 0x60004002802d0ec2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33569 : (runProg 6 (evenMask 217) (s33569,get4 s33569 0) p33569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h64 h78 h87 h92 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u29 := (R u30 (R u22 (R u14 Z1527 14) 22) 30)
  have u32 := (R u30 (R u22 (R u14 Z1533 14) 22) 30)
  have u26 := (R u30 (R u22 (R u14 Z1536 14) 22) 30)
  have u62 := (R u30 (R u22 (R u14 Z1539 14) 22) 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33569 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,(R Z7759 u92 92),(R u1 Z5 1)⟩,⟨Z822,Z4894,Z822,Z822⟩,⟨Z1862,(R (R Z5772 u32 32) u62 62),Z1862,Z1862⟩,⟨(R u113 Z2551 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z179,Z4032,Z179,Z179⟩,⟨Z1028,(R Z5241 u26 26),Z1028,Z1028⟩,⟨Z2051,Z6056,Z2051,Z2051⟩,⟨Z2781,Z7022,Z2781,Z2781⟩⟩,⟨⟨Z357,Z4496,Z357,Z357⟩,⟨(R u87 Z1236 87),(R (R Z5380 u32 32) u62 62),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2213 43),Z6336,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z2975 124),(R Z7328 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4749 u62 62),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u87 Z1603 87),(R Z5663 u32 32),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2327 109),Z6716,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3263,(R (R Z7482 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,(R Z4982 u26 26),Z883,Z883⟩,⟨(R u45 Z1905 45),(R Z5805 u62 62),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2612 113),(R Z6929 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4104,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 (R u22 Z1100 22) 30),(R Z5264 u29 29),(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z2067,Z6120,Z2067,Z2067⟩,⟨(R u87 Z2828 87),(R Z7065 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z384,(R (R Z4548 u29 29) u62 62),Z384,Z384⟩,⟨Z1292,(R Z5594 u26 26),Z1292,Z1292⟩,⟨(R u107 Z2235 107),Z6432,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7379 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z579,(R Z4830 u26 26),Z579,Z579⟩,⟨Z1659,(R Z5696 u62 62),Z1659,Z1659⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6764 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3434,Z7553,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z969 87),(R Z5008 u29 29),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1972,(R Z5852 u62 62),Z1972,Z1972⟩,⟨(R u124 Z2662 124),Z6954,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u22 Z263 22),Z4240,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u87 Z1178 87),Z5298,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2088,(R Z6236 u16 16),Z2088,Z2088⟩,⟨(R Z2861 u64 64),(R Z7180 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z400,Z4600,Z400,Z400⟩,⟨Z1360,(R (R Z5613 u26 26) u32 32),Z1360,Z1360⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6484,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u45 Z3119 45),Z7405,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z618,(R Z4852 u29 29),Z618,Z618⟩,⟨Z1768,(R (R Z5730 u29 29) u62 62),Z1768,Z1768⟩,⟨Z2483,(R Z6796 u92 92),Z2483,Z2483⟩,⟨Z3500,Z7608,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,⟨Z999,Z5042,Z999,Z999⟩,⟨Z1993,Z5982,Z1993,Z1993⟩,⟨(R u113 Z2714 113),Z6976,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z330,(R (R Z4428 u26 26) u29 29),Z330,Z330⟩,⟨(R u87 Z1195 87),(R Z5351 u26 26),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6280 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2889,(R Z7301 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u14 Z472 14),Z4676,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1506,(R (R Z5641 u26 26) u62 62),Z1506,Z1506⟩,⟨(R u45 Z2311 45),Z6662,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3208 u94 94) u128 128),Z7430,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4870,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1802 43),(R Z5753 u32 32),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2515 113),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3633,Z7668,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R (R Z7822 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R Z826 u78 78),Z4921,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1875,(R Z5778 u32 32),Z1875,Z1875⟩,⟨(R u113 Z2555 113),Z6913,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z183,Z4048,Z183,Z183⟩,⟨Z1038,(R Z5248 u32 32),Z1038,Z1038⟩,⟨Z2055,Z6074,Z2055,Z2055⟩,⟨(R Z2785 u86 86),(R (R Z7026 u64 64) u128 128),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z365,Z4512,Z365,Z365⟩,⟨Z1246,Z5384,Z1246,Z1246⟩,⟨(R u43 Z2222 43),Z6352,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2984 124),(R Z7337 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u43 Z531 43),Z4778,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u87 Z1607 87),(R Z5667 u32 32),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6721 u92 92),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3327,Z7489,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z929,(R (R Z4989 u26 26) u62 62),Z929,Z929⟩,⟨(R u109 Z1930 109),Z5818,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2617 113),Z6934,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4192,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1105 22),(R Z5269 u32 32),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2076,(R Z6132 u92 92),Z2076,Z2076⟩,⟨(R u87 Z2833 87),(R (R Z7106 u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z388,(R Z4560 u32 32),Z388,Z388⟩,⟨Z1304,(R (R Z5600 u26 26) u29 29),Z1304,Z1304⟩,⟨(R u107 Z2239 107),(R (R Z6448 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3042 107),(R Z7384 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4834 u26 26),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z5707 u62 62),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6774 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3454,(R (R Z7563 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z87,Z3843,Z87,Z87⟩,⟨(R u87 Z980 87),(R Z5013 u32 32),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1979,(R Z5858 u62 62),Z1979,Z1979⟩,⟨(R u124 Z2668 124),(R Z6961 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4248 u62 62),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u87 Z1182 87),Z5303,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2092,(R Z6246 u16 16),Z2092,Z2092⟩,⟨Z2867,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z404,Z4620,Z404,Z404⟩,⟨Z1384,(R Z5619 u26 26),Z1384,Z1384⟩,⟨(R u107 Z2275 107),Z6518,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3141 109),Z7411,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4857 u29 29) u62 62),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1772,(R (R Z5736 u29 29) u62 62),Z1772,Z1772⟩,⟨(R u49 Z2490 49),Z6810,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3545,Z7618,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z159,Z3984,Z159,Z159⟩,⟨Z1003,(R Z5052 u62 62),Z1003,Z1003⟩,⟨Z2017,Z6014,Z2017,Z2017⟩,⟨(R u113 Z2725 113),Z6980,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4432 u26 26) u32 32),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1199 87),Z5359,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2155,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2155,Z2155⟩,⟨(R u49 Z2902 49),(R Z7307 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z489,Z4692,Z489,Z489⟩,⟨(R Z1513 u94 94),(R Z5646 u26 26),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2315 109),Z6674,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3224,(R Z7449 u92 92),Z3224,Z3224⟩⟩,⟨⟨Z773,Z4876,Z773,Z773⟩,⟨(R u107 Z1827 107),(R Z5757 u32 32),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2520 113),Z6869,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3641,Z7674,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,Z7833,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4931,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1884,(R (R Z5784 u32 32) u62 62),Z1884,Z1884⟩,⟨Z2574,(R Z6919 u16 16),Z2574,Z2574⟩⟩,⟨⟨Z187,Z4076,Z187,Z187⟩,⟨Z1042,(R Z5256 u62 62),Z1042,Z1042⟩,⟨Z2059,Z6088,Z2059,Z2059⟩,⟨(R Z2810 u23 23),Z7032,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4524 u29 29),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1275 u26 26) u29 29),(R Z5406 u62 62),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R u107 Z2226 107),Z6384,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z2988 124),(R Z7349 u16 16),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4789 u32 32),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u87 Z1612 87),(R Z5678 u62 62),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2356 109),Z6727,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3359,Z7507,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z933,Z4993,Z933,Z933⟩,⟨Z1955,(R Z5833 u62 62),Z1955,Z1955⟩,⟨(R Z2650 u60 60),Z6940,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4212 u29 29),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1111 22),(R Z5273 u32 32),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2080,(R (R Z6168 u64 64) u128 128),Z2080,Z2080⟩,⟨Z2843,(R (R Z7157 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z392,(R Z4572 u32 32),Z392,Z392⟩,⟨Z1342,(R (R Z5604 u26 26) u29 29),Z1342,Z1342⟩,⟨(R u43 Z2243 43),Z6464,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z602,(R Z4839 u32 32),Z602,Z602⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5711 u29 29) u32 32),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2457 u16 16),Z6780,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3462,Z7573,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z991,(R Z5017 u32 32),Z991,Z991⟩,⟨Z1984,(R Z5871 u62 62),Z1984,Z1984⟩,⟨(R u124 Z2672 124),Z6966,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4274 u32 32),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u87 Z1186 87),(R Z5340 u26 26),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2096,(R Z6264 u16 16),Z2096,Z2096⟩,⟨Z2873,(R (R Z7237 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z429,Z4636,Z429,Z429⟩,⟨(R Z1409 u92 92),(R Z5626 u26 26),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2299 45),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3150 109),Z7417,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4861 u32 32),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1778,(R (R Z5741 u29 29) u62 62),Z1778,Z1778⟩,⟨(R u113 Z2506 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3560,(R (R Z7626 u64 64) u128 128),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z165,(R Z4008 u29 29),Z165,Z165⟩,⟨Z1007,Z5196,Z1007,Z1007⟩,⟨Z2022,Z6032,Z2022,Z2022⟩,⟨(R u22 Z2750 22),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4456 u26 26),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u22 Z1214 22),(R Z5367 u29 29),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2178,Z6300,Z2178,Z2178⟩,⟨(R u113 Z2934 113),(R Z7317 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z501,(R Z4714 u62 62),Z501,Z501⟩,⟨(R Z1517 u94 94),(R (R Z5653 u29 29) u32 32),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2319 109),Z6694,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3234 u64 64),Z7468,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z808,(R Z4881 u62 62),Z808,Z808⟩,⟨Z1837,(R Z5762 u32 32),Z1837,Z1837⟩,⟨(R u49 Z2525 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3656,Z7683,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,(R (R Z7845 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4946,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1888,Z5791,Z1888,Z1888⟩,⟨(R u113 Z2602 113),(R Z6925 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z191,Z4092,Z191,Z191⟩,⟨(R Z1093 u86 86),(R Z5260 u29 29),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2063,(R Z6106 u16 16),Z2063,Z2063⟩,⟨(R u87 Z2820 87),Z7050,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z380,(R Z4536 u29 29),Z380,Z380⟩,⟨Z1283,(R (R Z5587 u26 26) u29 29),Z1283,Z1283⟩,⟨(R u107 Z2230 107),Z6404,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2999,(R (R Z7359 u16 16) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z557 107),(R Z4826 u26 26),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u87 Z1616 87),Z5689,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2361 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3403,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z960,(R Z5000 u62 62),Z960,Z960⟩,⟨Z1965,(R Z5841 u62 62),Z1965,Z1965⟩,⟨(R Z2654 u60 60),(R (R Z6945 u64 64) u128 128),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u22 (R u14 Z255 14) 22),Z4224,(R u22 (R u14 Z255 14) 22),(R u22 (R u14 Z255 14) 22)⟩,⟨(R u22 Z1118 22),(R Z5290 u62 62),(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨Z2084,Z6218,Z2084,Z2084⟩,⟨Z2850,(R (R Z7171 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z396,(R Z4586 u32 32),Z396,Z396⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5609 u26 26) u32 32),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2249 43),Z6476,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R (R Z7397 u16 16) u64 64) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4847 u62 62),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1742,(R (R Z5716 u29 29) u32 32),Z1742,Z1742⟩,⟨Z2474,Z6788,Z2474,Z2474⟩,⟨Z3467,(R (R Z7577 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z995,(R Z5027 u62 62),Z995,Z995⟩,⟨Z1989,(R Z5968 u16 16),Z1989,Z1989⟩,⟨Z2681,(R (R Z6970 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨Z307,Z4300,Z307,Z307⟩,⟨(R u87 Z1190 87),(R Z5345 u26 26),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2100,(R Z6272 u16 16),Z2100,Z2100⟩,⟨Z2882,(R (R Z7291 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z449 65),Z4656,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1421,(R Z5633 u26 26),Z1421,Z1421⟩,⟨(R u45 Z2307 45),Z6646,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3201,(R (R Z7422 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨Z724,(R (R Z4866 u32 32) u62 62),Z724,Z724⟩,⟨Z1782,(R Z5746 u29 29),Z1782,Z1782⟩,⟨(R u113 Z2510 113),Z6824,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3581,(R Z7646 u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z175,Z4020,Z175,Z175⟩,⟨Z1018,(R Z5206 u62 62),Z1018,Z1018⟩,⟨Z2047,Z6042,Z2047,Z2047⟩,⟨Z2771,Z7016,Z2771,Z2771⟩⟩,⟨⟨Z348,Z4480,Z348,Z348⟩,⟨(R u87 Z1232 87),(R Z5375 u32 32),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2204,Z6320,Z2204,Z2204⟩,⟨(R (R (R Z2968 u26 26) u60 60) u62 62),(R (R Z7322 u16 16) u92 92),(R (R (R Z2968 u26 26) u60 60) u62 62),(R (R (R Z2968 u26 26) u60 60) u62 62)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4740 u29 29),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1599,(R Z5658 u29 29),Z1599,Z1599⟩,⟨(R u109 Z2323 109),(R (R Z6710 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3258 u128 128),Z7475,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z812,Z4889,Z812,Z812⟩,⟨Z1853,(R Z5767 u32 32),Z1853,Z1853⟩,⟨(R u49 Z2530 49),Z6886,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3677,(R Z7742 u92 92),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3688,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u1 Z9 1)⟩,⟨Z823,Z4897,Z823,Z823⟩,⟨Z1863,(R Z5773 u32 32),Z1863,Z1863⟩,⟨(R u113 Z2552 113),(R Z6901 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z180,Z4034,Z180,Z180⟩,⟨Z1031,(R Z5242 u26 26),Z1031,Z1031⟩,⟨Z2052,Z6058,Z2052,Z2052⟩,⟨(R Z2782 u86 86),Z7023,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z359,Z4497,Z359,Z359⟩,⟨(R u87 Z1237 87),(R Z5381 u32 32),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u43 Z2214 43),Z6340,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z2976 124),(R Z7330 u16 16),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4771 u26 26),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1604,(R Z5664 u32 32),Z1604,Z1604⟩,⟨(R u109 Z2328 109),Z6717,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3317,Z7483,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z907 u26 26),(R Z4984 u26 26),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u109 Z1918 109),Z5807,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2613 113),(R Z6930 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4108,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1101 22),(R (R Z5266 u29 29) u62 62),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2068,Z6122,Z2068,Z2068⟩,⟨(R u87 Z2829 87),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z385,(R Z4552 u29 29),Z385,Z385⟩,⟨Z1293,(R (R Z5596 u26 26) u62 62),Z1293,Z1293⟩,⟨(R u107 Z2236 107),Z6434,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7380 u16 16),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4831 u26 26),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1672 u92 92) u94 94),Z5698,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6766 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3436,Z7554,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3831,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z970,(R (R Z5010 u29 29) u62 62),Z970,Z970⟩,⟨Z1973,Z5853,Z1973,Z1973⟩,⟨(R u124 Z2663 124),(R (R Z6958 u64 64) u128 128),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R Z4245 u62 62),(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨(R u87 Z1179 87),Z5299,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2089,(R Z6238 u16 16),Z2089,Z2089⟩,⟨(R Z2864 u64 64),(R Z7182 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z401,Z4604,Z401,Z401⟩,⟨Z1361,(R (R (R Z5615 u26 26) u32 32) u62 62),Z1361,Z1361⟩,⟨(R u107 Z2272 107),Z6486,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3134 109),Z7406,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z4853 u29 29),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1769,(R Z5732 u29 29),Z1769,Z1769⟩,⟨(R Z2484 u128 128),Z6801,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3505,Z7612,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z146,Z3885,Z146,Z146⟩,⟨Z1000,Z5043,Z1000,Z1000⟩,⟨Z1994,Z5984,Z1994,Z1994⟩,⟨(R u113 Z2718 113),Z6977,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z331,(R (R Z4429 u26 26) u32 32),Z331,Z331⟩,⟨(R u87 Z1196 87),(R Z5353 u32 32),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6282 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2890 u128 128),(R Z7302 u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u14 Z477 14),Z4680,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1507,(R Z5642 u26 26),Z1507,Z1507⟩,⟨(R u45 Z2312 45),Z6664,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3209 u94 94),(R (R Z7433 u64 64) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z750,Z4871,Z750,Z750⟩,⟨(R u107 Z1815 107),(R Z5754 u32 32),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2516 113),Z6863,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3635,Z7669,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,Z7823,(R u65 Z21 65)⟩,⟨(R Z827 u78 78),(R Z4926 u29 29),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1879,(R Z5779 u32 32),Z1879,Z1879⟩,⟨(R u113 Z2556 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z184,Z4056,Z184,Z184⟩,⟨(R Z1039 u92 92),Z5251,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2056,Z6078,Z2056,Z2056⟩,⟨(R Z2786 u86 86),Z7027,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨Z366,(R (R Z4514 u29 29) u32 32),Z366,Z366⟩,⟨Z1247,Z5385,Z1247,Z1247⟩,⟨(R u43 Z2223 43),Z6354,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z2985 124),(R Z7338 u16 16),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4782 u62 62),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1608,(R Z5668 u32 32),Z1608,Z1608⟩,⟨(R u45 Z2334 45),Z6724,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3351,(R (R Z7500 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z930 u86 86),(R Z4990 u26 26),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u109 Z1931 109),Z5819,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2626,Z6935,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z231 65),(R Z4204 u26 26),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 (R u22 Z1106 22) 30),(R Z5270 u32 32),(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨Z2077,Z6154,Z2077,Z2077⟩,⟨Z2834,Z7112,Z2834,Z2834⟩⟩,⟨⟨Z389,(R Z4564 u32 32),Z389,Z389⟩,⟨Z1305,(R (R Z5601 u26 26) u29 29),Z1305,Z1305⟩,⟨(R u107 Z2240 107),Z6450,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3044 107),(R Z7385 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4836 u26 26) u62 62),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5708 u29 29) u32 32),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6775 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3455,(R Z7568 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3847,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z986,(R Z5014 u32 32),Z986,Z986⟩,⟨Z1981,Z5859,Z1981,Z1981⟩,⟨(R u124 Z2669 124),Z6963,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z295 u78 78),Z4252,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1183 87),Z5306,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2093,(R Z6248 u16 16),Z2093,Z2093⟩,⟨Z2869,(R (R Z7201 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z405,Z4624,Z405,Z405⟩,⟨Z1386,(R Z5620 u26 26),Z1386,Z1386⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6552 u92 92),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u109 Z3143 109),Z7412,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4858 u29 29),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1774,(R Z5737 u29 29),Z1774,Z1774⟩,⟨(R u49 Z2496 49),Z6811,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3547,Z7619,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z160,Z3988,Z160,Z160⟩,⟨Z1004,Z5053,Z1004,Z1004⟩,⟨Z2018,Z6020,Z2018,Z2018⟩,⟨(R u113 Z2726 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z335,(R Z4444 u26 26),Z335,Z335⟩,⟨(R u87 Z1200 87),(R Z5361 u62 62),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2175,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2175,Z2175⟩,⟨(R u113 Z2921 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z495,Z4696,Z495,Z495⟩,⟨(R Z1514 u94 94),(R (R Z5648 u26 26) u62 62),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2316 109),Z6680,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3226,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3226,Z3226⟩⟩,⟨⟨Z774,Z4877,Z774,Z774⟩,⟨(R u107 Z1828 107),(R (R Z5759 u32 32) u62 62),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2521 113),Z6870,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3652,(R (R Z7677 u64 64) u128 128),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R (R Z7836 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4935 u62 62),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1885,(R Z5785 u32 32),Z1885,Z1885⟩,⟨(R u49 Z2576 49),(R Z6920 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z188,(R Z4080 u29 29),Z188,Z188⟩,⟨(R u87 Z1082 87),Z5257,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2060,Z6094,Z2060,Z2060⟩,⟨Z2815,(R (R Z7033 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R Z377 u16 16),(R Z4528 u29 29),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1276 u26 26) u29 29),(R Z5410 u62 62),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u107 Z2227 107),Z6386,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2990,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u107 Z551 107),Z4790,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1613 87),Z5683,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2357 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3392,(R (R Z7511 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z934 u86 86),Z4994,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1956,(R Z5837 u62 62),Z1956,Z1956⟩,⟨Z2651,Z6941,Z2651,Z2651⟩⟩,⟨⟨Z244,(R Z4214 u32 32),Z244,Z244⟩,⟨(R u30 (R u22 Z1112 22) 30),(R (R Z5275 u32 32) u62 62),(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨Z2081,(R Z6170 u16 16),Z2081,Z2081⟩,⟨Z2844,Z7159,Z2844,Z2844⟩⟩,⟨⟨Z393,(R Z4576 u32 32),Z393,Z393⟩,⟨Z1343,(R (R (R Z5606 u26 26) u29 29) u62 62),Z1343,Z1343⟩,⟨(R u43 Z2244 43),Z6466,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R Z7392 u16 16),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨Z604,Z4843,Z604,Z604⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5712 u29 29) u32 32),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6781,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3463,Z7574,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z992,(R (R Z5019 u32 32) u62 62),Z992,Z992⟩,⟨Z1985,Z5954,Z1985,Z1985⟩,⟨Z2673,Z6967,Z2673,Z2673⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z4276 u32 32),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u87 Z1187 87),(R (R Z5341 u26 26) u29 29),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2097,(R Z6266 u16 16),Z2097,Z2097⟩,⟨Z2876,Z7275,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z437 65),(R Z4644 u62 62),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1410 u92 92),(R Z5628 u26 26),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2300 45),Z6616,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3151 109),Z7418,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4862 u32 32),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1779,(R Z5742 u29 29),Z1779,Z1779⟩,⟨(R u113 Z2507 113),(R Z6819 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3572,(R (R Z7629 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z172,(R Z4010 u32 32),Z172,Z172⟩,⟨Z1008,(R Z5198 u32 32),Z1008,Z1008⟩,⟨Z2043,Z6034,Z2043,Z2043⟩,⟨Z2762,Z7010,Z2762,Z2762⟩⟩,⟨⟨(R u87 Z343 87),(R Z4468 u26 26),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u22 Z1217 22),(R (R Z5371 u29 29) u62 62),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2201,Z6302,Z2201,Z2201⟩,⟨(R u113 Z2937 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z505,(R Z4716 u62 62),Z505,Z505⟩,⟨Z1518,(R Z5654 u29 29),Z1518,Z1518⟩,⟨(R u109 Z2320 109),(R (R Z6698 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3235 u64 64),Z7469,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z809,Z4884,Z809,Z809⟩,⟨Z1841,(R Z5763 u32 32),Z1841,Z1841⟩,⟨(R u49 Z2526 49),Z6874,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3671,(R (R Z7684 u64 64) u128 128),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,(R (R Z7847 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4950 u62 62),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1889,Z5792,Z1889,Z1889⟩,⟨(R u113 Z2603 113),(R Z6926 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z192,Z4096,Z192,Z192⟩,⟨(R u30 (R u22 Z1097 22) 30),(R Z5261 u29 29),(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨Z2064,(R Z6108 u16 16),Z2064,Z2064⟩,⟨Z2821,(R (R Z7052 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z381,(R Z4538 u29 29),Z381,Z381⟩,⟨Z1284,(R (R Z5588 u26 26) u32 32),Z1284,Z1284⟩,⟨(R u107 Z2232 107),(R Z6412 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3018 43),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4827 u26 26) u29 29),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1617,(R Z5691 u62 62),Z1617,Z1617⟩,⟨(R u109 Z2363 109),Z6758,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3412,Z7540,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z962 u23 23),(R (R Z5002 u29 29) u32 32),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1966,Z5843,Z1966,Z1966⟩,⟨(R u124 Z2659 124),Z6946,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u14 Z258 14),Z4228,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u87 Z1175 87),Z5292,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2085,Z6226,Z2085,Z2085⟩,⟨Z2852,(R Z7174 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z397,(R Z4588 u32 32),Z397,Z397⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5610 u26 26) u32 32),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2251 43),Z6478,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),Z7398,(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩,⟨⟨(R Z615 u92 92),Z4848,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1754,(R Z5719 u29 29),Z1754,Z1754⟩,⟨Z2476,Z6789,Z2476,Z2476⟩,⟨Z3489,(R Z7593 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z996,(R Z5034 u62 62),Z996,Z996⟩,⟨Z1990,Z5972,Z1990,Z1990⟩,⟨(R u113 Z2708 113),Z6971,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z309,Z4312,Z309,Z309⟩,⟨(R u87 Z1192 87),(R Z5346 u26 26),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2101,(R Z6274 u16 16),Z2101,Z2101⟩,⟨Z2885,(R Z7294 u16 16),Z2885,Z2885⟩⟩,⟨⟨Z455,(R Z4668 u62 62),Z455,Z455⟩,⟨(R (R Z1434 u26 26) u32 32),(R (R Z5636 u26 26) u62 62),(R (R Z1434 u26 26) u32 32),(R (R Z1434 u26 26) u32 32)⟩,⟨(R u45 Z2308 45),(R (R Z6650 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3205 u128 128),(R Z7424 u92 92),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4867 u32 32),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1784,(R (R Z5748 u29 29) u62 62),Z1784,Z1784⟩,⟨(R u113 Z2511 113),Z6825,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3613,(R Z7647 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z176,Z4024,Z176,Z176⟩,⟨Z1019,(R (R Z5236 u26 26) u29 29),Z1019,Z1019⟩,⟨Z2048,Z6044,Z2048,Z2048⟩,⟨Z2772,Z7017,Z2772,Z2772⟩⟩,⟨⟨Z353,Z4484,Z353,Z353⟩,⟨(R u87 Z1233 87),(R Z5376 u32 32),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2205,Z6328,Z2205,Z2205⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z7325 u16 16),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4741 u32 32),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u87 Z1600 87),(R Z5659 u29 29),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2324 109),Z6713,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3260 u128 128),(R (R Z7478 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z813,Z4890,Z813,Z813⟩,⟨Z1856,(R Z5768 u32 32),Z1856,Z1856⟩,⟨(R u49 Z2532 49),Z6888,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3680,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R (R Z7814 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R Z824 u78 78),(R Z4899 u62 62),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1869,(R Z5775 u32 32),Z1869,Z1869⟩,⟨(R u113 Z2553 113),Z6904,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z181,Z4036,Z181,Z181⟩,⟨(R Z1036 u92 92),(R Z5243 u26 26),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2053,(R Z6062 u92 92),Z2053,Z2053⟩,⟨(R Z2783 u86 86),Z7024,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z360,Z4499,Z360,Z360⟩,⟨Z1244,Z5382,Z1244,Z1244⟩,⟨(R u43 Z2216 43),(R (R Z6346 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2979,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u43 Z521 43),(R Z4773 u29 29),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1605,(R Z5665 u32 32),Z1605,Z1605⟩,⟨(R u45 Z2330 45),Z6718,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3319,(R (R Z7485 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z35,Z35⟩,⟨Z923,(R Z4985 u26 26),Z923,Z923⟩,⟨(R u109 Z1924 109),(R Z5812 u62 62),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2614 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4116 u62 62),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 (R u22 Z1103 22) 30),(R Z5267 u29 29),(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨Z2069,Z6124,Z2069,Z2069⟩,⟨(R u87 Z2831 87),Z7077,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z386,(R Z4554 u32 32),Z386,Z386⟩,⟨Z1301,(R (R (R Z5598 u26 26) u29 29) u32 32),Z1301,Z1301⟩,⟨(R u107 Z2237 107),Z6440,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3037 107),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4832 u26 26),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z5701,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6767 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3451,(R (R Z7556 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3832,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,(R Z5011 u29 29),Z971,Z971⟩,⟨Z1975,(R Z5855 u62 62),Z1975,Z1975⟩,⟨Z2664,Z6959,Z2664,Z2664⟩⟩,⟨⟨Z277,(R Z4246 u62 62),Z277,Z277⟩,⟨(R u87 Z1180 87),(R Z5301 u62 62),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2090,(R Z6240 u16 16),Z2090,Z2090⟩,⟨(R Z2865 u64 64),(R Z7184 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z402,Z4608,Z402,Z402⟩,⟨Z1362,(R (R Z5616 u26 26) u32 32),Z1362,Z1362⟩,⟨(R u107 Z2273 107),(R (R Z6490 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3137 109),Z7407,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R Z4854 u29 29),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1770,(R Z5733 u29 29),Z1770,Z1770⟩,⟨(R Z2485 u128 128),(R (R Z6805 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3506,Z7613,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z152,Z3886,Z152,Z152⟩,⟨Z1001,(R Z5045 u62 62),Z1001,Z1001⟩,⟨Z1995,(R Z5992 u92 92),Z1995,Z1995⟩,⟨(R u113 Z2719 113),Z6978,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4430 u26 26) u32 32),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1197 87),Z5356,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6284 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2891 u128 128),(R Z7303 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4686 u62 62),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1509,(R Z5643 u26 26),Z1509,Z1509⟩,⟨(R u109 Z2313 109),(R (R Z6670 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z7447 u92 92),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨Z753,Z4872,Z753,Z753⟩,⟨(R u107 Z1818 107),(R Z5755 u32 32),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2517 113),Z6865,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3637,(R (R Z7672 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R (R Z7826 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z828,(R Z4927 u32 32),Z828,Z828⟩,⟨Z1880,(R (R Z5781 u32 32) u62 62),Z1880,Z1880⟩,⟨(R u113 Z2557 113),(R Z6917 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z185,Z4060,Z185,Z185⟩,⟨(R Z1040 u92 92),Z5253,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2057,Z6080,Z2057,Z2057⟩,⟨Z2787,(R (R Z7030 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z369,(R (R Z4516 u29 29) u32 32),Z369,Z369⟩,⟨(R Z1253 u86 86),(R Z5388 u62 62),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u43 Z2224 43),Z6356,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z2986 124),(R Z7339 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4786 u26 26),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u87 Z1609 87),(R (R Z5670 u32 32) u62 62),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6725,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3352,(R Z7502 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z931 u86 86),(R Z4991 u29 29),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1939,(R Z5826 u62 62),Z1939,Z1939⟩,⟨Z2628,(R Z6936 u92 92),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),Z4206,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 (R u22 Z1109 22) 30),(R Z5271 u32 32),(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨Z2078,Z6156,Z2078,Z2078⟩,⟨Z2840,(R (R Z7117 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z390,(R Z4566 u32 32),Z390,Z390⟩,⟨Z1306,(R (R Z5602 u26 26) u29 29),Z1306,Z1306⟩,⟨(R u107 Z2241 107),(R Z6454 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3045 107),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z592,(R Z4837 u26 26),Z592,Z592⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R Z5709 u29 29) u32 32),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨Z2435,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2435,Z2435⟩,⟨Z3458,Z7571,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3848,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z989,(R Z5015 u32 32),Z989,Z989⟩,⟨Z1982,(R Z5862 u62 62),Z1982,Z1982⟩,⟨Z2670,Z6964,Z2670,Z2670⟩⟩,⟨⟨(R Z296 u86 86),Z4268,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u87 Z1184 87),(R Z5308 u62 62),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2094,(R Z6252 u16 16),Z2094,Z2094⟩,⟨Z2870,Z7215,Z2870,Z2870⟩⟩,⟨⟨Z406,Z4628,Z406,Z406⟩,⟨(R Z1407 u92 92),(R Z5621 u26 26),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2277 107),(R Z6554 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3145 109),(R Z7413 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4859 u32 32),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1775,(R Z5738 u29 29),Z1775,Z1775⟩,⟨(R u49 Z2503 49),Z6812,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3553,(R (R Z7622 u64 64) u128 128),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z161,(R Z4000 u26 26),Z161,Z161⟩,⟨Z1005,(R Z5056 u62 62),Z1005,Z1005⟩,⟨Z2020,(R (R Z6025 u64 64) u128 128),Z2020,Z2020⟩,⟨Z2731,(R (R Z6991 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u87 Z336 87),(R Z4448 u26 26),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1201,Z5362,Z1201,Z1201⟩,⟨Z2176,Z6296,Z2176,Z2176⟩,⟨(R u113 Z2924 113),(R Z7315 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z499,(R Z4704 u62 62),Z499,Z499⟩,⟨(R Z1515 u94 94),(R Z5649 u26 26),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2317 109),(R (R Z6688 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3229,Z7462,Z3229,Z3229⟩⟩,⟨⟨Z775,Z4878,Z775,Z775⟩,⟨(R u107 Z1830 107),(R Z5760 u32 32),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2523 49),Z6871,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3653,Z7678,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R (R Z7839 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4939 u26 26),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1886,(R (R Z5788 u32 32) u62 62),Z1886,Z1886⟩,⟨(R u49 Z2579 49),(R (R Z6922 u16 16) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z189,(R Z4084 u32 32),Z189,Z189⟩,⟨(R u87 Z1083 87),(R (R Z5258 u29 29) u32 32),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2061,(R (R Z6098 u64 64) u128 128),Z2061,Z2061⟩,⟨(R u87 Z2817 87),(R (R Z7035 u64 64) u128 128),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4530 u29 29),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1278 u26 26),(R Z5413 u62 62),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2228 107),Z6392,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2991,(R (R Z7357 u16 16) u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u107 Z554 107),Z4793,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1614,(R Z5685 u62 62),Z1614,Z1614⟩,⟨(R u109 Z2358 109),(R Z6732 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3395,(R Z7525 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,Z4996,Z936,Z936⟩,⟨Z1962,Z5838,Z1962,Z1962⟩,⟨(R Z2652 u60 60),Z6942,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z247,(R Z4216 u32 32),Z247,Z247⟩,⟨(R u30 (R u22 Z1113 22) 30),(R Z5276 u32 32),(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨Z2082,(R Z6172 u16 16),Z2082,Z2082⟩,⟨Z2846,(R (R Z7162 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z394,(R (R Z4582 u32 32) u62 62),Z394,Z394⟩,⟨Z1353,(R (R Z5607 u26 26) u29 29),Z1353,Z1353⟩,⟨(R u43 Z2246 43),Z6470,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩,⟨⟨(R Z612 u92 92),Z4844,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5713 u29 29) u32 32),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6783 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3464,Z7575,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z993,(R Z5020 u32 32),Z993,Z993⟩,⟨Z1986,Z5956,Z1986,Z1986⟩,⟨(R u124 Z2674 124),Z6968,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z300,Z4280,Z300,Z300⟩,⟨(R u87 Z1188 87),(R (R Z5342 u26 26) u32 32),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2098,(R Z6268 u16 16),Z2098,Z2098⟩,⟨Z2878,(R (R Z7277 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z440 65),Z4648,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1411 u92 92),(R (R Z5630 u26 26) u62 62),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2301 45),(R (R Z6628 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3153,Z7419,Z3153,Z3153⟩⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R Z4863 u32 32),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1780,(R Z5743 u29 29),Z1780,Z1780⟩,⟨(R u113 Z2508 113),Z6822,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3575,(R (R Z7631 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z173,(R Z4012 u32 32),Z173,Z173⟩,⟨Z1009,Z5199,Z1009,Z1009⟩,⟨Z2044,(R Z6038 u16 16),Z2044,Z2044⟩,⟨Z2763,Z7012,Z2763,Z2763⟩⟩,⟨⟨(R u87 Z345 87),(R Z4472 u29 29),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1220,(R Z5373 u32 32),Z1220,Z1220⟩,⟨Z2202,Z6304,Z2202,Z2202⟩,⟨Z2942,(R Z7320 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z506 u78 78),(R Z4732 u62 62),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1572,(R Z5656 u29 29),Z1572,Z1572⟩,⟨(R u109 Z2321 109),(R (R Z6700 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3236 u64 64),(R (R Z7473 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z810,Z4885,Z810,Z810⟩,⟨Z1849,(R Z5764 u32 32),Z1849,Z1849⟩,⟨(R u49 Z2527 49),(R (R Z6880 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3672,(R (R Z7686 u64 64) u128 128),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3758,(R (R Z7850 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4980 u26 26) u29 29),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1890,Z5798,Z1890,Z1890⟩,⟨(R u113 Z2604 113),(R Z6927 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z193,Z4098,Z193,Z193⟩,⟨(R u22 Z1098 22),(R Z5262 u29 29),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2065,Z6112,Z2065,Z2065⟩,⟨(R u87 Z2822 87),(R Z7056 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z382,(R Z4540 u29 29),Z382,Z382⟩,⟨Z1286,(R Z5592 u26 26),Z1286,Z1286⟩,⟨(R u107 Z2233 107),Z6420,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7373 u16 16),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z559,(R (R Z4828 u26 26) u32 32),Z559,Z559⟩,⟨(R u87 Z1618 87),Z5693,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6761,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3432,(R (R Z7551 u64 64) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z967 87),(R Z5003 u29 29),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1967,Z5846,Z1967,Z1967⟩,⟨Z2660,Z6947,Z2660,Z2660⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z4232,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,⟨(R u87 Z1176 87),Z5293,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2086,(R (R Z6230 u64 64) u128 128),Z2086,Z2086⟩,⟨Z2853,(R Z7175 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z398,Z4592,Z398,Z398⟩,⟨(R Z1358 u94 94),(R (R Z5611 u26 26) u32 32),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2269 107),Z6480,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3105,Z7399,Z3105,Z3105⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4849 u29 29) u32 32),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1755,(R (R Z5723 u29 29) u62 62),Z1755,Z1755⟩,⟨Z2479,(R (R Z6792 u64 64) u128 128),Z2479,Z2479⟩,⟨Z3496,Z7605,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z997,Z5036,Z997,Z997⟩,⟨Z1991,Z5976,Z1991,Z1991⟩,⟨(R u113 Z2712 113),(R Z6972 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z328,(R Z4424 u26 26),Z328,Z328⟩,⟨(R u87 Z1193 87),(R Z5347 u26 26),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6276 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2887 u128 128),(R Z7295 u16 16),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z459,Z4672,Z459,Z459⟩,⟨(R (R (R Z1439 u26 26) u32 32) u60 60),(R Z5638 u26 26),(R (R (R Z1439 u26 26) u32 32) u60 60),(R (R (R Z1439 u26 26) u32 32) u60 60)⟩,⟨(R u45 Z2309 45),Z6658,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3206 u94 94) u128 128),Z7428,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4868,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z1789 43),(R Z5749 u29 29),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2512 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3620,(R (R (R Z7651 u64 64) u92 92) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z177,Z4026,Z177,Z177⟩,⟨Z1022,(R (R Z5237 u26 26) u32 32),Z1022,Z1022⟩,⟨Z2049,Z6046,Z2049,Z2049⟩,⟨Z2774,Z7018,Z2774,Z2774⟩⟩,⟨⟨Z354,Z4488,Z354,Z354⟩,⟨(R u87 Z1234 87),(R Z5377 u32 32),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2206,Z6332,Z2206,Z2206⟩,⟨(R (R (R Z2972 u26 26) u60 60) u62 62),(R Z7326 u16 16),(R (R (R Z2972 u26 26) u60 60) u62 62),(R (R (R Z2972 u26 26) u60 60) u62 62)⟩⟩,⟨⟨(R Z511 u78 78),Z4745,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1601,(R (R Z5661 u29 29) u62 62),Z1601,Z1601⟩,⟨(R u109 Z2325 109),Z6714,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3261 u128 128),Z7479,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z820,(R Z4892 u62 62),Z820,Z820⟩,⟨Z1858,(R Z5769 u32 32),Z1858,Z1858⟩,⟨(R u113 Z2549 113),Z6889,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3682,(R Z7755 u92 92),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3707,Z7819,(R u65 Z19 65)⟩,⟨(R Z825 u78 78),(R Z4903 u62 62),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1874,(R (R Z5777 u32 32) u62 62),Z1874,Z1874⟩,⟨(R u113 Z2554 113),Z6905,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z182,(R Z4044 u62 62),Z182,Z182⟩,⟨(R Z1037 u92 92),(R (R Z5245 u26 26) u62 62),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2054,Z6072,Z2054,Z2054⟩,⟨(R Z2784 u86 86),Z7025,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨Z363,(R Z4508 u62 62),Z363,Z363⟩,⟨Z1245,Z5383,Z1245,Z1245⟩,⟨(R u43 Z2217 43),(R (R Z6348 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z2983 124),(R Z7336 u16 16),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4774 u32 32),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u87 Z1606 87),(R Z5666 u32 32),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2331 45),Z6719,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3325,(R (R Z7487 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,(R Z4987 u26 26),Z924,Z924⟩,⟨(R u109 Z1925 109),(R Z5816 u62 62),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2616 113),Z6933,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4120,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 (R u22 Z1104 22) 30),(R Z5268 u32 32),(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨Z2072,(R Z6130 u92 92),Z2072,Z2072⟩,⟨(R u87 Z2832 87),(R (R Z7081 u64 64) u128 128),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z387,(R Z4556 u32 32),Z387,Z387⟩,⟨Z1302,(R (R Z5599 u26 26) u29 29),Z1302,Z1302⟩,⟨(R u107 Z2238 107),(R (R Z6446 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3041 107),(R Z7383 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4833 u26 26),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R Z5703 u62 62),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6769 u16 16) u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3452,Z7557,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3842,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z979 87),(R Z5012 u32 32),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1976,Z5856,Z1976,Z1976⟩,⟨(R u124 Z2665 124),Z6960,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z286,(R Z4247 u62 62),Z286,Z286⟩,⟨(R u87 Z1181 87),Z5302,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2091,(R Z6244 u16 16),Z2091,Z2091⟩,⟨(R Z2866 u64 64),(R Z7185 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z403,(R Z4616 u62 62),Z403,Z403⟩,⟨Z1365,(R Z5618 u26 26),Z1365,Z1365⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z6492 u64 64) u128 128),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u109 Z3139 109),(R (R Z7410 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R Z4855 u29 29),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1771,(R Z5734 u29 29),Z1771,Z1771⟩,⟨(R Z2486 u128 128),Z6806,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3528,(R (R Z7617 u64 64) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z158,Z3976,Z158,Z158⟩,⟨Z1002,Z5046,Z1002,Z1002⟩,⟨Z2006,Z6012,Z2006,Z2006⟩,⟨(R u113 Z2720 113),Z6979,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z333,(R (R Z4431 u26 26) u32 32),Z333,Z333⟩,⟨(R u87 Z1198 87),Z5357,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6288 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2892 u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z488,(R Z4688 u62 62),Z488,Z488⟩,⟨Z1510,(R (R Z5645 u26 26) u62 62),Z1510,Z1510⟩,⟨(R u109 Z2314 109),(R (R Z6672 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3211,(R Z7448 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z772,(R Z4874 u62 62),Z772,Z772⟩,⟨(R u107 Z1819 107),(R Z5756 u32 32),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2518 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3639,Z7673,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R (R Z7829 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R Z829 u78 78),Z4928,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1882,(R Z5782 u32 32),Z1882,Z1882⟩,⟨(R u113 Z2558 113),(R Z6918 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z186,(R Z4072 u26 26),Z186,Z186⟩,⟨(R Z1041 u92 92),Z5254,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2058,Z6086,Z2058,Z2058⟩,⟨Z2795,Z7031,Z2795,Z2795⟩⟩,⟨⟨Z372,(R Z4520 u29 29),Z372,Z372⟩,⟨Z1254,Z5404,Z1254,Z1254⟩,⟨(R u43 Z2225 43),(R Z6364 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z2987 124),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u107 Z547 107),Z4787,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1610,Z5676,Z1610,Z1610⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6726,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3357,Z7506,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z932 u86 86),(R Z4992 u32 32),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1943,Z5828,Z1943,Z1943⟩,⟨Z2647,Z6938,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z237 65),Z4208,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 (R u22 Z1110 22) 30),(R Z5272 u32 32),(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨Z2079,Z6160,Z2079,Z2079⟩,⟨Z2841,Z7152,Z2841,Z2841⟩⟩,⟨⟨Z391,(R Z4568 u32 32),Z391,Z391⟩,⟨Z1341,(R (R Z5603 u26 26) u29 29),Z1341,Z1341⟩,⟨Z2242,(R Z6456 u92 92),Z2242,Z2242⟩,⟨(R u124 Z3080 124),(R Z7388 u16 16),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z596,(R Z4838 u29 29),Z596,Z596⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5710 u29 29) u32 32),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2456 u64 64),Z6779,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3460,Z7572,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z990,(R Z5016 u32 32),Z990,Z990⟩,⟨Z1983,(R Z5864 u62 62),Z1983,Z1983⟩,⟨(R u124 Z2671 124),Z6965,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4272 u29 29),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u87 Z1185 87),(R Z5312 u62 62),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2095,(R (R Z6256 u16 16) u92 92),Z2095,Z2095⟩,⟨Z2872,Z7234,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z414 1),Z4632,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1408 u92 92),(R (R Z5623 u26 26) u62 62),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6560 u92 92),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u109 Z3147 109),Z7415,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4860 u32 32),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1777,(R Z5739 u29 29),Z1777,Z1777⟩,⟨(R u49 Z2505 49),Z6813,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3555,Z7623,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z164,Z4004,Z164,Z164⟩,⟨Z1006,(R Z5195 u26 26),Z1006,Z1006⟩,⟨Z2021,(R (R Z6028 u64 64) u128 128),Z2021,Z2021⟩,⟨Z2734,(R Z6996 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u87 Z340 87),(R Z4452 u26 26),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u22 Z1213 22),(R (R Z5363 u29 29) u32 32),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2177,Z6298,Z2177,Z2177⟩,⟨(R u113 Z2928 113),(R Z7316 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z500,Z4708,Z500,Z500⟩,⟨(R Z1516 u94 94),(R (R Z5652 u26 26) u62 62),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2318 109),Z6690,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3232 u64 64),Z7464,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z776,Z4879,Z776,Z776⟩,⟨Z1833,(R Z5761 u32 32),Z1833,Z1833⟩,⟨(R u49 Z2524 49),Z6872,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3654,(R (R Z7681 u64 64) u128 128),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,(R (R Z7841 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4942 u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1887,Z5789,Z1887,Z1887⟩,⟨(R u49 Z2588 49),(R Z6924 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z190,Z4088,Z190,Z190⟩,⟨(R u87 Z1084 87),(R Z5259 u29 29),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2062,(R (R Z6100 u64 64) u128 128),Z2062,Z2062⟩,⟨Z2818,(R (R Z7036 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R Z379 u16 16),(R Z4532 u29 29),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1281,(R Z5417 u62 62),Z1281,Z1281⟩,⟨(R u107 Z2229 107),(R (R Z6400 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2997,(R (R Z7358 u16 16) u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u107 Z556 107),(R Z4797 u62 62),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1615 87),Z5688,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2360 109),Z6736,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3399,(R Z7526 u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z959 u23 23),Z4998,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1964,Z5839,Z1964,Z1964⟩,⟨(R Z2653 u60 60),Z6943,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z251,Z4220,Z251,Z251⟩,⟨(R u30 (R u22 Z1115 22) 30),(R Z5283 u62 62),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨Z2083,Z6186,Z2083,Z2083⟩,⟨Z2847,(R (R Z7169 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z395,(R (R Z4584 u32 32) u62 62),Z395,Z395⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5608 u26 26) u32 32),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2247 43),Z6472,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z613,Z4845,Z613,Z613⟩,⟨Z1731,(R (R (R Z5715 u29 29) u32 32) u62 62),Z1731,Z1731⟩,⟨(R (R Z2460 u16 16) u64 64),Z6786,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3465,Z7576,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z994,Z5023,Z994,Z994⟩,⟨Z1988,(R Z5966 u16 16),Z1988,Z1988⟩,⟨Z2677,Z6969,Z2677,Z2677⟩⟩,⟨⟨Z304,Z4296,Z304,Z304⟩,⟨(R u87 Z1189 87),(R Z5344 u26 26),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2099,(R Z6270 u16 16),Z2099,Z2099⟩,⟨Z2879,(R (R Z7289 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z443 65),Z4652,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1412,(R Z5632 u26 26),Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z6638,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3189,Z7420,Z3189,Z3189⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R Z4864 u32 32),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1781,(R (R Z5745 u29 29) u62 62),Z1781,Z1781⟩,⟨(R u113 Z2509 113),Z6823,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3578,(R (R Z7642 u64 64) u128 128),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z174,Z4016,Z174,Z174⟩,⟨Z1016,Z5202,Z1016,Z1016⟩,⟨Z2046,(R Z6040 u16 16),Z2046,Z2046⟩,⟨Z2768,(R (R Z7015 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u87 Z346 87),(R Z4476 u32 32),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1226 u23 23) u32 32),(R Z5374 u32 32),(R (R Z1226 u23 23) u32 32),(R (R Z1226 u23 23) u32 32)⟩,⟨Z2203,(R Z6312 u92 92),Z2203,Z2203⟩,⟨Z2946,(R Z7321 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z507 u78 78),(R Z4738 u26 26),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1591,(R Z5657 u29 29),Z1591,Z1591⟩,⟨(R u109 Z2322 109),(R (R Z6708 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3237,Z7474,Z3237,Z3237⟩⟩,⟨⟨Z811,(R Z4887 u62 62),Z811,Z811⟩,⟨Z1850,(R (R Z5766 u32 32) u62 62),Z1850,Z1850⟩,⟨(R u49 Z2528 49),(R Z6885 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3675,Z7706,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4981 u26 26) u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1892 45),Z5802,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2605 113),(R Z6928 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4100,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u22 Z1099 22),(R Z5263 u29 29),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2066,Z6116,Z2066,Z2066⟩,⟨(R u87 Z2823 87),(R Z7062 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z383,(R (R Z4546 u29 29) u62 62),Z383,Z383⟩,⟨Z1287,(R Z5593 u26 26),Z1287,Z1287⟩,⟨(R u107 Z2234 107),Z6428,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7378 u16 16),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z565,(R Z4829 u26 26),Z565,Z565⟩,⟨Z1621,Z5694,Z1621,Z1621⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6763 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3433,Z7552,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z968 87),(R Z5006 u29 29),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1969,(R Z5848 u62 62),Z1969,Z1969⟩,⟨Z2661,Z6953,Z2661,Z2661⟩⟩,⟨⟨(R u14 Z262 14),Z4236,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u87 Z1177 87),(R Z5296 u62 62),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2087,(R Z6234 u16 16),Z2087,Z2087⟩,⟨Z2856,(R Z7176 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z399,Z4596,Z399,Z399⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5612 u26 26) u32 32),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2270 107),Z6482,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3117 45),(R Z7401 u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4851 u29 29),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1756,(R Z5726 u29 29),Z1756,Z1756⟩,⟨(R Z2482 u128 128),Z6794,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3498,Z7607,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3883,Z139,Z139⟩,⟨Z998,(R Z5040 u62 62),Z998,Z998⟩,⟨Z1992,Z5980,Z1992,Z1992⟩,⟨(R u113 Z2713 113),Z6975,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4426 u26 26) u29 29),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1194 87),(R (R Z5350 u26 26) u62 62),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6278 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2888 u128 128),(R Z7300 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u14 Z466 14),Z4674,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1503,(R Z5639 u26 26),Z1503,Z1503⟩,⟨(R u45 Z2310 45),Z6660,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7429,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4869,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1801 43),(R (R Z5752 u29 29) u62 62),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2513 113),(R Z6843 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3632,Z7667,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z178,Z4028,Z178,Z178⟩,⟨Z1027,(R Z5238 u26 26),Z1027,Z1027⟩,⟨Z2050,Z6054,Z2050,Z2050⟩,⟨Z2777,(R (R Z7021 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨Z356,Z4492,Z356,Z356⟩,⟨(R u87 Z1235 87),(R Z5378 u32 32),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u43 Z2212 43),Z6334,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z2973 124),(R Z7327 u16 16),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z512,Z4746,Z512,Z512⟩,⟨Z1602,(R Z5662 u29 29),Z1602,Z1602⟩,⟨(R u109 Z2326 109),(R Z6715 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3262 u128 128),Z7480,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z821,Z4893,Z821,Z821⟩,⟨Z1859,(R Z5770 u32 32),Z1859,Z1859⟩,⟨(R u113 Z2550 113),Z6895,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3683,(R Z7756 u92 92),Z3683,Z3683⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33569 ok33569)
