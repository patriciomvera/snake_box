import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s34535 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104664527069) (lf 8560226089090658467876) (lf 57349)) (node (lf 22542605918217) (lf 6442999872) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713432342661) (lf 819747495453573160) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 1062972120223285308) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261111943) (lf 3514795) (lf 846774590507515954) (lf 110512261111943)) (node (lf 100617462112403) (lf 102261024309264) (lf 100617462112403) (lf 100617462112403)) (node (lf 100344827939109294114897932) (lf 1080966172667019322) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7181262891) (lf 9445498652451324379144) (lf 7181262891) (lf 7181262891))) (node (node (lf 12013723795) (lf 3178821) (lf 9445831947411052724284) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 7379535382582227583000) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 114912791199944) (lf 1080977167783559246) (lf 114912791199944) (lf 114912791199944)) (node (lf 70926084153425) (lf 801717703244398604) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1302559) (lf 3457393) (lf 1302559) (lf 1302559)) (node (lf 4362575901) (lf 6442975260) (lf 4362575901) (lf 4362575901)) (node (lf 104576584825608356753915930) (lf 1153044109683851278) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023543) (lf 6936714443421567451156) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335435) (lf 141304358953199) (lf 1044926379994841126) (lf 1335435)) (node (lf 128104447385737) (lf 1144046257687216240) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893165191) (lf 918826689403387944) (lf 13893165191) (lf 13893165191)) (node (lf 7449927719) (lf 1098994320709419076) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403029131) (lf 3391773) (lf 882808885621522488) (lf 10403029131)) (node (lf 33538661834789) (lf 1144024264971190288) (lf 33538661834789) (lf 33538661834789)) (node (lf 8117504253868195217548) (lf 1144024264971190336) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194637) (lf 7674701293364533772296) (lf 7584194637) (lf 7584194637))) (node (node (lf 117110136283283) (lf 3490125) (lf 9445795929609149972560) (lf 117110136283283)) (node (lf 66524279119897) (lf 9298239960631389061144) (lf 66524279119897) (lf 66524279119897)) (node (lf 134704470204565) (lf 1144050653250650208) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248952553) (lf 8781496932788888633356) (lf 17248952553) (lf 17248952553))) (node (node (lf 6509813777) (lf 3219847) (lf 6509813777) (lf 6509813777)) (node (lf 35738356244535) (lf 1144026463994478620) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 1044957720103157796) (lf 6510321749) (lf 6510321749)) (node (lf 70926621122665) (lf 8707709960891962720276) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 10000343173) (lf 70927023808577) (lf 6936777505910978658346) (lf 10000343173)) (node (lf 7315218445) (lf 113254932381712) (lf 7315218445) (lf 7315218445)) (node (lf 128107132035269) (lf 837768493180338228) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642281) (lf 630578718380752904) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81000833945388945089052676) (lf 3522857) (lf 1062977062656868408) (lf 81000833945388945089052676)) (node (lf 103915996995749) (lf 1117024657037197328) (lf 103915996995749) (lf 103915996995749)) (node (lf 8781650092566125297862) (lf 131948912312384) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 6936615359831718608908) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 3359067) (lf 10268893319) (lf 10268893319)) (node (lf 67624193450027) (lf 927833887449874460) (lf 67624193450027) (lf 67624193450027)) (node (lf 1728711) (lf 950373879711924232) (lf 1728711) (lf 1728711)) (node (lf 66528306159669) (lf 6936642382528994508814) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1351843) (lf 4496523280) (lf 1351843) (lf 1351843)) (node (lf 12819325087) (lf 1135043453861691420) (lf 12819325087) (lf 12819325087)) (node (lf 1827023) (lf 1004406082405629994) (lf 1827023) (lf 1827023)) (node (lf 1153058410315284696) (lf 7010528450110397169700) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 13355786375) (lf 141304358969585) (lf 9002857878166480322602) (lf 13355786375)) (node (lf 11476983951) (lf 900812289282998288) (lf 11476983951) (lf 11476983951)) (node (lf 13893214411) (lf 9371783759039157452854) (lf 13893214411) (lf 13893214411)) (node (lf 132506789388489) (lf 6936714436824497684488) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13892706439) (lf 3277113) (lf 8781532987974186729532) (lf 13892706439)) (node (lf 34638441930803) (lf 711652310450946072) (lf 34638441930803) (lf 34638441930803)) (node (lf 53331750395977) (lf 1135017065582428232) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485263) (lf 8781388846397831544844) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 118757524684936) (lf 3228009) (lf 118757524684936) (lf 118757524684936)) (node (lf 9224218816401005428890) (lf 1080963973643681820) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8120967257) (lf 950373879980359692) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028069) (lf 7231970431693979353102) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1026919682161262724) (lf 112155286593564) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8657575993) (lf 9371783745845017919518) (lf 8657575993) (lf 8657575993)) (node (lf 1876163) (lf 1062965522482430002) (lf 1876163) (lf 1876163)) (node (lf 16846250171) (lf 1071946878650089508) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 90119) (lf 9445872513900345000124) (lf 8707908128071660404772) (lf 90119)) (node (lf 57727112241161) (lf 136350381572160) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747289221) (lf 918826688061112360) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 1153024867290472508) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261243017) (lf 3293449) (lf 1153019369732112434) (lf 110512261243017)) (node (lf 133602810945683) (lf 113254932676624) (lf 133602810945683) (lf 133602810945683)) (node (lf 112713566560397) (lf 7822338323837052616762) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 855758700152291336) (lf 15906726059) (lf 15906726059))) (node (node (lf 46731190509587) (lf 3293509) (lf 8781587032269226901566) (lf 46731190509587)) (node (lf 66524279136309) (lf 83569326686232) (lf 66524279136309) (lf 66524279136309)) (node (lf 696403) (lf 9150666037728258162766) (lf 696403) (lf 696403)) (node (lf 13577380161132188991568) (lf 882782497342423052) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 999903581552459926) (lf 3195253) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389107765) (lf 139646432968732) (lf 8389107765) (lf 8389107765)) (node (lf 2056413) (lf 950362885400789012) (lf 2056413) (lf 2056413)) (node (lf 8523800631) (lf 6936741465019331723284) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1089541) (lf 9445881521099734106334) (lf 7231970444888118886438) (lf 1089541)) (node (lf 3959775243) (lf 83567178874896) (lf 3959775243) (lf 3959775243)) (node (lf 57729259987013) (lf 8855392010868080934952) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 1062972121565462608) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3178789) (lf 1071960072789655608) (lf 11476787339)) (node (lf 64324987412517) (lf 1117004865827602448) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898083468) (lf 1117004865827602496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057873101) (lf 9445615746041636225032) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117110136283269) (lf 3490127) (lf 9445804952201567518828) (lf 117110136283269)) (node (lf 66524279021593) (lf 819741997224149020) (lf 66524279021593) (lf 66524279021593)) (node (lf 9002984002601856041108) (lf 9372081028500401651824) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1990771) (lf 8707718963693170966540) (lf 1990771) (lf 1990771))) (node (node (lf 6509797401) (lf 3441021) (lf 6509797401) (lf 6509797401)) (node (lf 69823350956087) (lf 1144027563506122780) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820749) (lf 1153037514090479652) (lf 6241820749) (lf 6241820749)) (node (lf 113643749955258445950943320) (lf 9445615752638705991700) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 11074117765) (lf 70926889590897) (lf 936842186350592042) (lf 11074117765)) (node (lf 7315365901) (lf 136347495137296) (lf 7315365901) (lf 7315365901)) (node (lf 128107132035209) (lf 1116991671687970868) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487820840) (lf 8707493781512778776584) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 112159649513604) (lf 3260715) (lf 1153051255569743928) (lf 112159649513604)) (node (lf 134702322573477) (lf 1144050653250650128) (lf 134702322573477) (lf 134702322573477)) (node (lf 8781650092016033906830) (lf 1117024657037197376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503584177088541573222) (lf 6936642381429482881036) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10671546503) (lf 3375457) (lf 10671546503) (lf 10671546503)) (node (lf 103916399648939) (lf 1144006672784883740) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023647) (lf 1004380791624548364) (lf 2023647) (lf 2023647)) (node (lf 66528305913909) (lf 7674584203072756809742) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1351717) (lf 4295254032) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 7379454321087469649950) (lf 17114325175) (lf 17114325175)) (node (lf 106390194929471084095537232) (lf 950373881993625642) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2056315) (lf 8781415881189735350308) (lf 2056315) (lf 2056315)))) (node (node (node (lf 22541666230281) (lf 141304291885296) (lf 7674728333653995716650) (lf 22541666230281)) (node (lf 16040386703) (lf 1080956277062172688) (lf 16040386703) (lf 16040386703)) (node (lf 13893197963) (lf 1116992771199598646) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803241) (lf 8707601867903835865096) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 44531361898509) (lf 3522875) (lf 8781587031169715273788) (lf 44531361898509)) (node (lf 31339772698647) (lf 7822176175558769311768) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750395921) (lf 9298276015816687157320) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718415) (lf 7674593209172499939340) (lf 17114718415) (lf 17114718415))) (node (node (lf 3959676955) (lf 3195245) (lf 3959676955) (lf 3959676955)) (node (lf 4362575931) (lf 102258876825628) (lf 4362575931) (lf 4362575931)) (node (lf 14564368585) (lf 1098994316951322636) (lf 14564368585) (lf 14564368585)) (node (lf 136905641205941) (lf 8781496933888400261134) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10847144912192706764834) (lf 89620801388574) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1614019) (lf 86867861569566) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 116011630624824) (lf 1892547) (lf 1892547)) (node (lf 70926889492541) (lf 7231970443788607258660) (lf 70926889492541) (lf 70926889492541))))) (node (node (node (node (lf 1138821) (lf 2089087) (lf 9003074047650059616292) (lf 1138821)) (node (lf 57728185999369) (lf 139651063988288) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670170696942895236) (lf 1116985074618204200) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 1044957721847988286) (lf 16443613413) (lf 16443613413))) (node (node (lf 900812294652502150) (lf 3162383) (lf 8707709977384637136946) (lf 900812294652502150)) (node (lf 8929043885775664726162) (lf 136347495432208) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306960662733) (lf 9372080998813587701818) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846250155) (lf 7010609499510527197192) (lf 16846250155) (lf 16846250155))) (node (node (lf 46731190509573) (lf 3424585) (lf 8707800059272789360708) (lf 46731190509573)) (node (lf 31339772715033) (lf 9298059816646293913624) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728659) (lf 1135023662652194900) (lf 1728659) (lf 1728659)) (node (lf 16175194349) (lf 1071933684510556172) (lf 16175194349) (lf 16175194349))) (node (node (lf 2080612377) (lf 3252619) (lf 2080612377) (lf 2080612377)) (node (lf 139100906021045) (lf 109957605818396) (lf 139100906021045) (lf 139100906021045)) (node (lf 1826971) (lf 1098994317488193556) (lf 1826971) (lf 1826971)) (node (lf 16712130743) (lf 9445534687845413175316) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630585349) (lf 9408965512754617893054) (lf 8781496947082539794470) (lf 4630585349)) (node (lf 15772115115) (lf 86863432089616) (lf 15772115115) (lf 15772115115)) (node (lf 57729259970569) (lf 1144006672785342504) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 1099005866588143720) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 3309861) (lf 936853181466918968) (lf 1155085)) (node (lf 64325524332597) (lf 1080977167783411728) (lf 64325524332597) (lf 64325524332597)) (node (lf 100949364644900102929465414) (lf 1080977167783411776) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091597) (lf 9002947931467330224136) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7822230218758660702340) (lf 3424597) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 94300641405253634983526424) (lf 86867861291036) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 974919) (lf 950340894362599432) (lf 974919) (lf 974919)) (node (lf 16846332147) (lf 8707800028486463782924) (lf 16846332147) (lf 16846332147))) (node (node (lf 4362280977) (lf 3383707) (lf 4362280977) (lf 4362280977)) (node (lf 69823216705567) (lf 1135023662652096540) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241755165) (lf 950362886608748582) (lf 6241755165) (lf 6241755165)) (node (lf 113643749955258445145505848) (lf 6936723459416915230756) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 13221798021) (lf 70926889525313) (lf 1098971775351849002) (lf 13221798021)) (node (lf 1400975) (lf 819741997224149008) (lf 1400975) (lf 1400975)) (node (lf 8560262138234951729288) (lf 8855355988668131672116) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205353373736) (lf 7231763262812585050120) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9961376916589078724614) (lf 3227955) (lf 8560145037491505184828) (lf 9961376916589078724614)) (node (lf 134702859460757) (lf 810731499300290584) (lf 134702859460757) (lf 134702859460757)) (node (lf 62127843434573) (lf 1144050653250650176) (lf 62127843434573) (lf 62127843434573)) (node (lf 13503584176538450182222) (lf 6567779557548658819084) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 3825410069) (lf 3490145) (lf 3825410069) (lf 3825410069)) (node (lf 105015911211163) (lf 98962489376796) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023575) (lf 950352989259120652) (lf 2023575) (lf 2023575)) (node (lf 112434676543674628493180980) (lf 765690005736996878) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 88255274414891845003001860) (lf 10939531280) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738356260921) (lf 9150395795362336374814) (lf 35738356260921) (lf 35738356260921)) (node (lf 876647) (lf 1071972721200316458) (lf 876647) (lf 876647)) (node (lf 17114833147) (lf 9002812838871671652388) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 79790579942186610048679940) (lf 3187075) (lf 8707800044979138199594) (lf 79790579942186610048679940)) (node (lf 1466419) (lf 819754091852234768) (lf 1466419) (lf 1466419)) (node (lf 44535388921869) (lf 9298059833138968330294) (lf 44535388921869) (lf 44535388921869)) (node (lf 9150666052579048063144) (lf 8560036922513145774088) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1140957193) (lf 3244351) (lf 8781695117560772362300) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 810731502253277208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62127843385361) (lf 9371900864724097204300) (lf 62127843385361) (lf 62127843385361)) (node (lf 70926084202605) (lf 765688906225369100) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 12550627475) (lf 3211631) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504349) (lf 102261024309276) (lf 33539064504349) (lf 33539064504349)) (node (lf 14564270233) (lf 1004396184921784334) (lf 14564270233) (lf 14564270233)) (node (lf 139104664330421) (lf 8560226076996030562318) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282306727) (lf 92369916002344) (lf 12282306727) (lf 12282306727)) (node (lf 46734412161093) (lf 1144001175226941470) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 130856849883192) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 114852675792889672121417788) (lf 8781496945983028166692) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1138823) (lf 115457138711704186097745982) (lf 765703199876530214) (lf 1138823)) (node (lf 15637749927) (lf 136352529055840) (lf 15637749927) (lf 15637749927)) (node (lf 13893181639) (lf 7600959370658021179432) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 1153044112905076798) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885787659) (lf 3195157) (lf 7674728338052042227762) (lf 2885787659)) (node (lf 33538930286643) (lf 927851479636181008) (lf 33538930286643) (lf 33538930286643)) (node (lf 121509793800333) (lf 109957605818432) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501035) (lf 8707709954294892953608) (lf 8389501035) (lf 8389501035))) (node (node (lf 83418980840616371454885892) (lf 3244363) (lf 9445777908613570691140) (lf 83418980840616371454885892)) (node (lf 35737953542169) (lf 9371900836136794882072) (lf 35737953542169) (lf 35737953542169)) (node (lf 102762089264516544363790356) (lf 1117024657037197408) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175177961) (lf 7231970430594467725324) (lf 16175177961) (lf 16175177961))) (node (node (lf 2080579601) (lf 3449251) (lf 2080579601) (lf 2080579601)) (node (lf 16912982202) (lf 112156629106716) (lf 16912982202) (lf 16912982202)) (node (lf 2056395) (lf 122606552809508) (lf 2056395) (lf 2056395)) (node (lf 17114783927) (lf 1153002877057695764) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2483200005) (lf 70927023841377) (lf 8560226090190170095654) (lf 2483200005)) (node (lf 2885984269) (lf 102258473926672) (lf 2885984269) (lf 2885984269)) (node (lf 99135754527527676485877768) (lf 9372062974519473537064) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129454227529) (lf 1153051261139943532) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1946296333) (lf 3227943) (lf 1153029265336860728) (lf 1946296333)) (node (lf 33538661720085) (lf 131948912312336) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858267791) (lf 116554675683392) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080994218402152652) (lf 9445795890026731372552) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3691241495) (lf 3359063) (lf 3691241495) (lf 3691241495)) (node (lf 34638710399027) (lf 837761893560287260) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827033) (lf 950362884595482632) (lf 1827033) (lf 1827033)) (node (lf 9224480056519836713138) (lf 9003056020057410568204) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 303139) (lf 3506559) (lf 303139) (lf 303139)) (node (lf 11732696719620923899934) (lf 139646433230876) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 16980353229) (lf 950357389318963242) (lf 16980353229) (lf 16980353229)) (node (lf 141303956283625) (lf 9445480653445977653284) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 2617368583) (lf 70926620958785) (lf 7674692304856976687146) (lf 2617368583)) (node (lf 1958055) (lf 1116979577059786768) (lf 1958055) (lf 1958055)) (node (lf 5302231115) (lf 1144013269855109172) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 7674512142180183867400) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113810124955787) (lf 3424567) (lf 9445588753031174275132) (lf 113810124955787)) (node (lf 1098981675319574676) (lf 900803493189877784) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 44535523123217) (lf 8855355999663247949896) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203907735783) (lf 7231862344203410636812) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84122707067016) (lf 3228003) (lf 84122707067016) (lf 84122707067016)) (node (lf 7010609527555859234970) (lf 900819985864507420) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973385289) (lf 1004406080392364044) (lf 5973385289) (lf 5973385289)) (node (lf 136905641320629) (lf 846754799298215950) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 810740302977712260) (lf 107212584779800) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 70922862583865) (lf 9371765731446508404766) (lf 70922862583865) (lf 70922862583865)) (node (lf 106994141370981130044981282) (lf 1153044111562899498) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17114816755) (lf 882795691481956388) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 79791760605869320014209030) (lf 3285391) (lf 9445777894319919530026) (lf 79791760605869320014209030)) (node (lf 92484965266054652776169490) (lf 100062001020944) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 59928551661581) (lf 1135007169977778230) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 7231889363602151653384) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3440961) (lf 9003074060844199149628) (lf 1204243)) (node (lf 1107989974220161190) (lf 7527091320773662916632) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 132505178595533) (lf 1144026463994642508) (lf 132505178595533) (lf 132505178595533)) (node (lf 70926084202577) (lf 8560054939110678544396) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 4093878293) (lf 3342703) (lf 4093878293) (lf 4093878293)) (node (lf 68723570860061) (lf 109955995140124) (lf 68723570860061) (lf 68723570860061)) (node (lf 761883) (lf 1004417075643023374) (lf 761883) (lf 761883)) (node (lf 9298276040563618382004) (lf 9445795893325266255886) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 15503646887) (lf 1080963977066709046) (lf 15503646887) (lf 15503646887)) (node (lf 97926681115941660810297348) (lf 1116979577060327454) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 1004417078730031164) (lf 7047258181) (lf 7047258181)) (node (lf 141304224719085) (lf 8707718976887310499876) (lf 141304224719085) (lf 141304224719085)))))) (node (node (node (node (node (lf 90117) (lf 139104664527037) (lf 8707800041680603316260) (lf 90117)) (node (lf 57727112241189) (lf 13087014976) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377215173) (lf 9150404808059149271080) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 1071972722408276028) (lf 7852564549) (lf 7852564549))) (node (node (lf 92919001325701) (lf 3178761) (lf 855781789896474674) (lf 92919001325701)) (node (lf 133602945179827) (lf 1135009369000722448) (lf 133602945179827) (lf 133602945179827)) (node (lf 130306155323595) (lf 1116994970222854202) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040960235) (lf 6936777487219280986120) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013756563) (lf 3195205) (lf 7674728344649111994430) (lf 12013756563)) (node (lf 35737953558581) (lf 837753100017549336) (lf 35737953558581) (lf 35737953558581)) (node (lf 131955422773452) (lf 1117005965339394126) (lf 131955422773452) (lf 131955422773452)) (node (lf 111225898279995991999184976) (lf 6936777489418304241676) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 4228112399) (lf 3482023) (lf 4228112399) (lf 4228112399)) (node (lf 8389140541) (lf 131948912050204) (lf 8389140541) (lf 8389140541)) (node (lf 1827037) (lf 950350790772703252) (lf 1827037) (lf 1827037)) (node (lf 8523817079) (lf 9002749779680795328532) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597579) (lf 141304358953151) (lf 1062940778772758566) (lf 1597579)) (node (lf 15637749897) (lf 1144046259834699888) (lf 15637749897) (lf 15637749897)) (node (lf 15503777927) (lf 9150503887250951602216) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 1153037516237963332) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 3440925) (lf 936852081955274808) (lf 11476770955)) (node (lf 33538661834773) (lf 927853678659469328) (lf 33538661834773) (lf 33538661834773)) (node (lf 8707800064226900869260) (lf 927853678659469376) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501005) (lf 7674728314962298044424) (lf 8389501005) (lf 8389501005))) (node (node (lf 99516071190661) (lf 3359055) (lf 9445804936808404729936) (lf 99516071190661)) (node (lf 35737953443865) (lf 9372080980121890029592) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002018649834406084) (lf 1144052852273938528) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175145169) (lf 9002857861673805905932) (lf 16175145169) (lf 16175145169))) (node (node (lf 6510092319) (lf 3375485) (lf 6510092319) (lf 6510092319)) (node (lf 35738356244511) (lf 113256140750876) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321741) (lf 1062965521542905892) (lf 6510321741) (lf 6510321741)) (node (lf 70926621122617) (lf 8781496937186935144468) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 11074084997) (lf 70927023743073) (lf 8707664936990316838954) (lf 11074084997)) (node (lf 4093943821) (lf 116553869918224) (lf 4093943821) (lf 4093943821)) (node (lf 114912455598217) (lf 9297996781644673400884) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129453998121) (lf 6936606350433440595976) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9463480452) (lf 3162411) (lf 1153049056546455608) (lf 9463480452)) (node (lf 103915996995733) (lf 1135039055815114768) (lf 103915996995733) (lf 103915996995733)) (node (lf 8191291231262545068174) (lf 136347495694400) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574823) (lf 7674485122781442850828) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12282175639) (lf 3391835) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550665754) (lf 92365419511836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023635) (lf 936823495659749384) (lf 2023635) (lf 2023635)) (node (lf 68727597867093) (lf 6272631653468280750094) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1368227) (lf 13086457872) (lf 1368227) (lf 1368227)) (node (lf 17114325179) (lf 1144050653250650140) (lf 17114325179) (lf 17114325179)) (node (lf 2089183) (lf 950363986388828202) (lf 2089183) (lf 2089183)) (node (lf 1121531563521933528) (lf 7674611236765148987428) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13356032135) (lf 141304224751857) (lf 9445579735936314867754) (lf 13356032135)) (node (lf 12819193999) (lf 918826688060915728) (lf 12819193999) (lf 12819193999)) (node (lf 15772262603) (lf 927841584031465526) (lf 15772262603) (lf 15772262603)) (node (lf 136904835899593) (lf 7231862342004387381256) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13892837519) (lf 3359035) (lf 9445615774628938547260) (lf 13892837519)) (node (lf 31339772796967) (lf 6641584554839210524696) (lf 31339772796967) (lf 31339772796967)) (node (lf 62127843418185) (lf 1144024264971386952) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718443) (lf 9445471633052583362572) (lf 17114718443) (lf 17114718443))) (node (node (lf 118757524668552) (lf 3260777) (lf 118757524668552) (lf 118757524668552)) (node (lf 9224227823600260169882) (lf 1116992771199516700) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288921) (lf 1044951121422778380) (lf 6510288921) (lf 6510288921)) (node (lf 139104933028053) (lf 7674692289463813898254) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1368103) (lf 10939531292) (lf 1368103) (lf 1368103)) (node (lf 11806492703664705601592) (lf 900806791725056030) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876131) (lf 116011093688376) (lf 1876131) (lf 1876131)) (node (lf 9372081034555501134010) (lf 1098968476816965668) (lf 9372081034555501134010) (lf 9372081034555501134010))))) (node (node (node (node (lf 155655) (lf 9445872513899808129212) (lf 9003056033251550101540) (lf 155655)) (node (lf 31338833158153) (lf 136352529055808) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172896167502018) (lf 927833887450071080) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 1153037515701092412) (lf 16443580645) (lf 16443580645))) (node (node (lf 756688309476966532) (lf 3326217) (lf 7010609522600271380530) (lf 756688309476966532)) (node (lf 133603213631667) (lf 116553870213136) (lf 133603213631667) (lf 133603213631667)) (node (lf 130305886871693) (lf 9298086856935755857978) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846282987) (lf 936823494652919816) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801122323) (lf 3342661) (lf 9445795919713545322558) (lf 46732801122323)) (node (lf 35737953558569) (lf 1080947480969347096) (lf 35737953558569) (lf 35737953558569)) (node (lf 1745107) (lf 9372026966613175435342) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 936825693676175372) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 999903581552459918) (lf 3228021) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 68723570810909) (lf 918844280247222300) (lf 68723570810909) (lf 68723570810909)) (node (lf 1810587) (lf 950367283447365652) (lf 1810587) (lf 1810587)) (node (lf 16712130803) (lf 6936777493816350752788) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 872488965) (lf 9445881521099733975230) (lf 7674692302657953431590) (lf 872488965)) (node (lf 7181131819) (lf 83569326358544) (lf 7181131819) (lf 7181131819)) (node (lf 57729796874309) (lf 9150539916047970631720) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 1062977069569114216) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476885643) (lf 3195173) (lf 1098981670956531768) (lf 11476885643)) (node (lf 64324987412501) (lf 1135019264605519888) (lf 64324987412501) (lf 64324987412501)) (node (lf 1695823) (lf 1135019264605519936) (lf 1695823) (lf 1695823)) (node (lf 139104127639757) (lf 8560226073697495678984) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 810731505810817156) (lf 3244369) (lf 9445831973799331790956) (lf 810731505810817156)) (node (lf 94298575369917379513745432) (lf 86865713807388) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 9003002017000365523092) (lf 9372081032898448162936) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8255348851) (lf 7674728317161321299980) (lf 8255348851) (lf 8255348851))) (node (node (lf 4362313745) (lf 3506557) (lf 4362313745) (lf 4362313745)) (node (lf 69823350956063) (lf 116554675683356) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369941) (lf 1153044111160246308) (lf 8389369941) (lf 8389369941)) (node (lf 113643749955258445950943288) (lf 9003074038853966594068) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 13221601413) (lf 70926889590881) (lf 1044928579018096682) (lf 13221601413)) (node (lf 1351139265865875468) (lf 138546786828304) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 8560262142083443769540) (lf 1135006070465888308) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807456308923179341512744) (lf 9445363544462503018504) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13691363460) (lf 3506477) (lf 1153052355081388088) (lf 13691363460)) (node (lf 134702322573461) (lf 1144052852273938448) (lf 134702322573461) (lf 134702322573461)) (node (lf 1712209) (lf 1135039055815114816) (lf 1712209) (lf 1712209)) (node (lf 13503521126143666995278) (lf 7674512144379207122956) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12282224791) (lf 3408225) (lf 12282224791) (lf 12282224791)) (node (lf 103916399648923) (lf 819754091852234780) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826967) (lf 950340894631034892) (lf 1826967) (lf 1826967)) (node (lf 68727329169461) (lf 8707601871202370748430) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3557105701) (lf 10939269136) (lf 3557105701) (lf 3557105701)) (node (lf 140200551833759) (lf 756691605259616286) (lf 140200551833759) (lf 140200551833759)) (node (lf 843877) (lf 1004417077522071594) (lf 843877) (lf 843877)) (node (lf 8523849851) (lf 9445498667844487168036) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 40133852274697) (lf 141304291852528) (lf 8560172049193664806954) (lf 40133852274697)) (node (lf 1071961176328683662) (lf 1116985074618007568) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8634004080183119200394) (lf 1135007169977516086) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789159081) (lf 9445471630853560107016) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1140973577) (lf 3178813) (lf 9002947960054632546364) (lf 1140973577)) (node (lf 65424767508519) (lf 9150341748868272947224) (lf 65424767508519) (lf 65424767508519)) (node (lf 62127843418129) (lf 9372081006510169096264) (lf 62127843418129) (lf 62127843418129)) (node (lf 9372026984762366017742) (lf 8707610877302113878028) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671579283) (lf 3244397) (lf 10671579283) (lf 10671579283)) (node (lf 35738222026781) (lf 900822184887795740) (lf 35738222026781) (lf 35738222026781)) (node (lf 16711885013) (lf 1153037512479866892) (lf 16711885013) (lf 16711885013)) (node (lf 136905641074869) (lf 9002857862773317533710) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10847144904496058220550) (lf 86865915412510) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1630403) (lf 1080950779504230430) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 127557509644344) (lf 1892515) (lf 1892515)) (node (lf 68727329366077) (lf 7674692301558441803812) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1204357) (lf 70927023726655) (lf 9445795905419894161444) (lf 1204357)) (node (lf 10920940896786378440712) (lf 918844280247222307) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8412670172895966150788) (lf 1134999473396121640) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 1062965523287736382) (lf 15906676933) (lf 15906676933))) (node (node (lf 900812294652502148) (lf 3293455) (lf 9002857882564526833714) (lf 900812294652502148)) (node (lf 8929061900174174208146) (lf 138546787123216) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 121510062301325) (lf 918844280247222336) (lf 121510062301325) (lf 121510062301325)) (node (lf 15772246187) (lf 7231970428395444469768) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801187861) (lf 3457353) (lf 9002947964452679057476) (lf 46732801187861)) (node (lf 66524279136297) (lf 7822347312344609701912) (lf 66524279136297) (lf 66524279136297)) (node (lf 1744981) (lf 1144030862041153620) (lf 1744981) (lf 1744981)) (node (lf 16175194345) (lf 1098955282677432332) (lf 16175194345) (lf 16175194345))) (node (node (lf 2080612369) (lf 3375481) (lf 2080612369) (lf 2080612369)) (node (lf 12685099188) (lf 1080973869248479260) (lf 12685099188) (lf 12685099188)) (node (lf 1728715) (lf 1004393987374891044) (lf 1728715) (lf 1728715)) (node (lf 17114783987) (lf 846758097833099284) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1409392645) (lf 2105473) (lf 9445579733737291612198) (lf 1409392645)) (node (lf 15771984011) (lf 92361661317136) (lf 15771984011) (lf 15771984011)) (node (lf 57729796874249) (lf 9150666016837537234984) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 1153049062921994344) (lf 1908841) (lf 1908841))) (node (node (lf 1140957195) (lf 3326245) (lf 1062953972912341048) (lf 1140957195)) (node (lf 31339638464533) (lf 1135020364117164048) (lf 31339638464533) (lf 31339638464533)) (node (lf 100948774286038799349235726) (lf 1117005965339246656) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590605) (lf 9445669789237164769288) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954862087049461892) (lf 3473749) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94300641436780481776779288) (lf 1134993975837704220) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 974871) (lf 950352988990685192) (lf 974871) (lf 974871)) (node (lf 16443662515) (lf 9002947933666353479692) (lf 16443662515) (lf 16443662515))) (node (node (lf 6509764625) (lf 3408255) (lf 6509764625) (lf 6509764625)) (node (lf 69823216672799) (lf 131948912312348) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389369885) (lf 1004407181648838694) (lf 8389369885) (lf 8389369885)) (node (lf 113643749955257345633878072) (lf 7674593222366639472676) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 7231862348606289805445) (lf 70926889394241) (lf 1153014971685601322) (lf 7231862348606289805445)) (node (lf 1958059) (lf 86865713807376) (lf 1958059) (lf 1958059)) (node (lf 8560262142083443769480) (lf 9150503893848021368884) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803303) (lf 7674485120582419595272) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9961593089371192508422) (lf 3277107) (lf 8707718990081450033212) (lf 9961593089371192508422)) (node (lf 134702322458773) (lf 819738698689249304) (lf 134702322458773) (lf 134702322458773)) (node (lf 44535523155985) (lf 1144052852273938496) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203907735787) (lf 738667308461096972) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 31337759285257) (lf 3514795) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001528610987) (lf 1135006070465789980) (lf 138001528610987) (lf 138001528610987)) (node (lf 9076798002143725928598) (lf 950357387305697292) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 112434676557187076642734132) (lf 6936741461720796839950) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 99517145063557) (lf 6442999824) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592317) (lf 6863008537417445982238) (lf 4362592317) (lf 4362592317)) (node (lf 942183) (lf 1071979318270083114) (lf 942183) (lf 942183)) (node (lf 16980599027) (lf 9445534696641506197540) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 79791760533807327459983364) (lf 3195139) (lf 9445669807928862441514) (lf 79791760533807327459983364)) (node (lf 32439284441139) (lf 98960341893136) (lf 32439284441139) (lf 32439284441139)) (node (lf 59928820162629) (lf 9298077847537477845046) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855486620552901755048) (lf 8707610875103090622472) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 44531361882121) (lf 3277119) (lf 9003056046445689634876) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 9150395792063801491480) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 62128917192721) (lf 1080976068271931468) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946257) (lf 6936741460621285212172) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12550627467) (lf 3244399) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 1116994970222805020) (lf 68723570860085) (lf 68723570860085)) (node (lf 16711884953) (lf 950362884998135822) (lf 16711884953) (lf 16711884953)) (node (lf 134705544077493) (lf 8707800029585975410702) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 11342766215) (lf 92369916264488) (lf 11342766215) (lf 11342766215)) (node (lf 55531042054213) (lf 7822338308443889827870) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 140752454680632) (lf 1876069) (lf 1876069)) (node (lf 141304224768245) (lf 9002857874867945439268) (lf 141304224768245) (lf 141304224768245))))) (node (node (node (node (lf 1204359) (lf 115457101795695841518534718) (lf 6936741474914936373286) (lf 1204359)) (node (lf 128104447402121) (lf 138549404860512) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503794375) (lf 900812290893873192) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 950373883738456132) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885804043) (lf 3277077) (lf 9445777898717966041138) (lf 2885804043)) (node (lf 31339638579237) (lf 109957605818384) (lf 31339638579237) (lf 31339638579237)) (node (lf 130305886822541) (lf 1080973869248479296) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194661) (lf 8781496930589865377800) (lf 7584194661) (lf 7584194661))) (node (node (lf 83418980840616371656237060) (lf 3375437) (lf 9445795923012080205892) (lf 83418980840616371656237060)) (node (lf 66524816023605) (lf 1080947480969609240) (lf 66524816023605) (lf 66524816023605)) (node (lf 102762974726248130400632852) (lf 1135039055815114848) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347153) (lf 7674692288364302270476) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 4362330137) (lf 3473785) (lf 4362330137) (lf 4362330137)) (node (lf 138551150198964) (lf 1080976068271767580) (lf 138551150198964) (lf 138551150198964)) (node (lf 1663131) (lf 950362886474530852) (lf 1663131) (lf 1663131)) (node (lf 16577781943) (lf 7010609506107596963860) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630683653) (lf 70927023841345) (lf 9445669805729839185958) (lf 4630683653)) (node (lf 7315218469) (lf 4295196688) (lf 7315218469) (lf 7315218469)) (node (lf 110514274869385) (lf 9372080988917983051816) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500738633) (lf 1153052361456877678) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 42333143965709) (lf 3260711) (lf 1044949469739221048) (lf 42333143965709)) (node (lf 64325524299813) (lf 136347495694352) (lf 64325524299813) (lf 64325524299813)) (node (lf 131405666967695) (lf 1117009263874179136) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135039063399416012) (lf 6051171644292049518604) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 3691175943) (lf 3424599) (lf 3691175943) (lf 3691175943)) (node (lf 34638710399019) (lf 92363272028188) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777863) (lf 1004406080123928584) (lf 1777863) (lf 1777863)) (node (lf 2007157) (lf 9445777877827245113356) (lf 2007157) (lf 2007157))) (node (node (lf 319523) (lf 3539327) (lf 319523) (lf 319523)) (node (lf 12819325111) (lf 1117024657037197340) (lf 12819325111) (lf 12819325111)) (node (lf 794719) (lf 116009885696042) (lf 794719) (lf 794719)) (node (lf 136905641238745) (lf 6567806592340562624548) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 9597689991) (lf 70926084087873) (lf 8560136020396645777450) (lf 9597689991)) (node (lf 1564815) (lf 1134993975837704208) (lf 1564815) (lf 1564815)) (node (lf 7181279307) (lf 9372062981116543303732) (lf 7181279307) (lf 7181279307)) (node (lf 136904835915945) (lf 6125057697579801018376) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13892706443) (lf 3178809) (lf 7674728343549600366652) (lf 13892706443)) (node (lf 9002857884217955877012) (lf 83569326391320) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62128917192783) (lf 9371864833728054919240) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 7674584201973245181964) (lf 16175194343) (lf 16175194343))) (node (node (lf 972861642219094152) (lf 3309923) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224227824150620029098) (lf 918834384642424860) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901717) (lf 950363984375562252) (lf 8120901717) (lf 8120901717)) (node (lf 139104664576213) (lf 1062927584633225230) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1026919682362613922) (lf 107212585041944) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8657575999) (lf 837756396404949022) (lf 8657575999) (lf 8657575999)) (node (lf 1892581) (lf 950362887414054962) (lf 1892581) (lf 1892581)) (node (lf 17114816747) (lf 936838887815708708) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 79791760605869320014209028) (lf 3293443) (lf 8781713122063677227050) (lf 79791760605869320014209028)) (node (lf 92487031319406406334308386) (lf 1080963973643681808) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100344237589254090412032012) (lf 9298276005921082507318) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 7674611221371986198536) (lf 7449976939) (lf 7449976939))) (node (node (lf 3422724115) (lf 3506497) (lf 9445795918614033694780) (lf 3422724115)) (node (lf 1107989974220161174) (lf 819738701508034584) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 132505178595529) (lf 9298239989218691383372) (lf 132505178595529) (lf 132505178595529)) (node (lf 70926084186217) (lf 8707628891700623392780) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 4093878285) (lf 3375473) (lf 4093878285) (lf 4093878285)) (node (lf 4362575925) (lf 112155286831132) (lf 4362575925) (lf 4362575925)) (node (lf 680011) (lf 1062965520066510862) (lf 680011) (lf 680011)) (node (lf 9150688575524852891828) (lf 6272631656766815633428) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8486322021408760414342) (lf 1116992774085738550) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115943859833552900) (lf 1134993975838244894) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 1044951124644003900) (lf 7047258149) (lf 7047258149)) (node (lf 141304224719037) (lf 9445588739837034741796) (lf 141304224719037) (lf 141304224719037)))))) (node (node (node (node (node (lf 155653) (lf 9445872513900345131228) (lf 9002947946860493013028) (lf 155653)) (node (lf 31338833174537) (lf 131952334995520) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111478853765) (lf 837761893963087912) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 1071979319478042684) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187370117) (lf 3211529) (lf 1062947375842525234) (lf 110511187370117)) (node (lf 102816485367955) (lf 109955995140112) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912724082829) (lf 1135009369000771642) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846266603) (lf 7674647250169005228040) (lf 16846266603) (lf 16846266603))) (node (node (lf 7748434236364146507923) (lf 3227973) (lf 8560226103384309628990) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 900803493190172696) (lf 31339772813353) (lf 31339772813353)) (node (lf 131955422773448) (lf 1135020364117311566) (lf 131955422773448) (lf 131955422773448)) (node (lf 13577380161132323242064) (lf 846753699786588172) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 105014032031887) (lf 3506545) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311901) (lf 136347495432220) (lf 68723839311901) (lf 68723839311901)) (node (lf 1810643) (lf 950352989795991572) (lf 1810643) (lf 1810643)) (node (lf 8121147447) (lf 9445471637450629873684) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335443) (lf 141304358887615) (lf 1153012772662345766) (lf 1335443)) (node (lf 1044928033423917192) (lf 83564762955792) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8486430125394151096454) (lf 9371864816135868874792) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 1044957723055947856) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 3490077) (lf 1044938474622779448) (lf 13624254603)) (node (lf 64325524299827) (lf 112156629106704) (lf 64325524299827) (lf 64325524299827)) (node (lf 8707854109071898132620) (lf 112156629106752) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824881924623630630988) (lf 8707745983091911983112) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 117108257235077) (lf 3408207) (lf 9003074085033454960744) (lf 117108257235077)) (node (lf 66524816023593) (lf 756691601501437980) (lf 66524816023593) (lf 66524816023593)) (node (lf 8117540287063797563540) (lf 9298276037806919712880) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248952529) (lf 9445579719443640451084) (lf 17248952529) (lf 17248952529))) (node (node (lf 1946361873) (lf 3391869) (lf 1946361873) (lf 1946361873)) (node (lf 69823350956091) (lf 1080977167783411740) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389402717) (lf 1062972118612672548) (lf 8389402717) (lf 8389402717)) (node (lf 66528306077753) (lf 9002857866071852417044) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221568645) (lf 70927023743041) (lf 846770192461004842) (lf 13221568645)) (node (lf 7315365925) (lf 6442680336) (lf 7315365925) (lf 7315365925)) (node (lf 119310502109321) (lf 954862082686713908) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 7231754255613330292744) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112159649513604) (lf 3195179) (lf 1071986461069115448) (lf 112159649513604)) (node (lf 134702859460787) (lf 1144046255204073488) (lf 134702859460787) (lf 134702859460787)) (node (lf 8781650092566125297806) (lf 138546787385408) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574799) (lf 8707502790911056789516) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671546515) (lf 3490139) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558541550600218) (lf 1080956277062172700) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728663) (lf 1004417075240370184) (lf 1728663) (lf 1728663)) (node (lf 68727597867061) (lf 738668407972724750) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1400995) (lf 86865915133968) (lf 1400995) (lf 1400995)) (node (lf 140200551866527) (lf 1144052852273938460) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826975) (lf 1004407181917274154) (lf 1826975) (lf 1826975)) (node (lf 1153058410315186392) (lf 8560054952304818077732) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 7305658333200028598407) (lf 1157564759124410608) (lf 8560145027595900534826) (lf 7305658333200028598407)) (node (lf 16040583339) (lf 927833887449874448) (lf 16040583339) (lf 16040583339)) (node (lf 13758980235) (lf 100062001102902) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899561) (lf 7674584199774221926408) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9346855575561) (lf 3391803) (lf 8560226102284798001212) (lf 9346855575561)) (node (lf 34638441930791) (lf 6715371531134182948888) (lf 34638441930791) (lf 34638441930791)) (node (lf 44535388905489) (lf 9150666034429723279432) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114718439) (lf 747674507715854348) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269787) (lf 3309929) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 1135007169977434140) (lf 1548349) (lf 1548349)) (node (lf 8120901705) (lf 1062965519932293132) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028021) (lf 8560136005003482988558) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 30239321546759) (lf 13087014940) (lf 30239321546759) (lf 30239321546759)) (node (lf 565315) (lf 918821190502973470) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 122608163455032) (lf 1925351) (lf 1925351)) (node (lf 2072701) (lf 1153011673150717988) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9335178535360133824700) (lf 9445777891021384646692) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 138549404860480) (lf 57728185999397) (lf 57728185999397)) (node (lf 7822338331541218279556) (lf 92365419708456) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 1153044112770859068) (lf 15638241477) (lf 15638241477))) (node (node (lf 900803497552822404) (lf 3195149) (lf 7674692309255023198258) (lf 900803497552822404)) (node (lf 6863008549520194945170) (lf 6442975248) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 130306155323589) (lf 1135009369001033786) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 1044909887320424456) (lf 16040943819) (lf 16040943819))) (node (node (lf 29139004497941) (lf 3375433) (lf 9445804926912800079934) (lf 29139004497941)) (node (lf 35737953558553) (lf 1116976278525181976) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728707) (lf 9298276019115222040654) (lf 1728707) (lf 1728707)) (node (lf 141303419363565) (lf 1044912086343680012) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 999903581552427150) (lf 3277173) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8389107741) (lf 927851479636181020) (lf 8389107741) (lf 8389107741)) (node (lf 1827019) (lf 1044951121959649300) (lf 1827019) (lf 1827019)) (node (lf 17114800375) (lf 8707664924895688933396) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1409359877) (lf 9445881521099197104318) (lf 8560136018197622521894) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 1080947480969019408) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535120437257) (lf 1116985074618466344) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 1062977070374420584) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624500363) (lf 3227941) (lf 1153024867290284088) (lf 13624500363)) (node (lf 33538930286629) (lf 1144026463994478608) (lf 33538930286629) (lf 33538930286629)) (node (lf 44535523139655) (lf 1144026463994478656) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104396091621) (lf 8707800026287440527368) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 954846693886673028) (lf 3375445) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94300641436780481776877608) (lf 918821190502694940) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 974937) (lf 950336496316022792) (lf 974937) (lf 974937)) (node (lf 7852679219) (lf 8560172032700990390284) (lf 7852679219) (lf 7852679219))) (node (node (lf 6509797393) (lf 3539325) (lf 6509797393) (lf 6509797393)) (node (lf 34638576148511) (lf 1080980466318344220) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241820701) (lf 950352991003951142) (lf 6241820701) (lf 6241820701)) (node (lf 113643749955258445950812216) (lf 6272640672762163413028) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 11074183301) (lf 70926889590849) (lf 1062942977796014122) (lf 11074183301)) (node (lf 1400999) (lf 139646432673808) (lf 1400999) (lf 1400999)) (node (lf 7969930299079227113608) (lf 1144013269854847028) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751456828358694338600) (lf 6272532570977943535624) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1171471) (lf 3162419) (lf 7231979464182001549372) (lf 1171471)) (node (lf 103915996881045) (lf 711652306021744664) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535523156041) (lf 1144046255204073536) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503584177088541573198) (lf 6125057699778824273932) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 12282159239) (lf 3440993) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393267) (lf 837768490630152220) (lf 138001394393267) (lf 138001394393267)) (node (lf 2023623) (lf 1004392886252634124) (lf 2023623) (lf 2023623)) (node (lf 112434676557187077582389300) (lf 9445471634152094990350) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 2751766533) (lf 4496818192) (lf 2751766533) (lf 2751766533)) (node (lf 17114325151) (lf 810734798640676894) (lf 17114325151) (lf 17114325151)) (node (lf 876645) (lf 1044951123436044330) (lf 876645) (lf 876645)) (node (lf 8389615675) (lf 801730897383931940) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 40134926016521) (lf 141304157634800) (lf 9445615764733333897258) (lf 40134926016521)) (node (lf 1974441) (lf 1134999473395925008) (lf 1974441) (lf 1974441)) (node (lf 1679437) (lf 1144014369366474806) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 6936723444023752441864) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 44531361898505) (lf 3195197) (lf 9445669817824467091516) (lf 44531361898505)) (node (lf 34638307680295) (lf 810731500105793560) (lf 34638307680295) (lf 34638307680295)) (node (lf 62128917192777) (lf 8855365009061525962828) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 9445480640251838119948) (lf 1974385) (lf 1974385))) (node (node (lf 10671579275) (lf 3309933) (lf 10671579275) (lf 10671579275)) (node (lf 68723839311931) (lf 918836583665713180) (lf 68723839311931) (lf 68723839311931)) (node (lf 14564368537) (lf 1004392886386851854) (lf 14564368537) (lf 14564368537)) (node (lf 139104664461525) (lf 9445579720543152078862) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88859811120682653817520134) (lf 107212987432990) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 1116979577060065310) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 127558314950712) (lf 1990891) (lf 1990891)) (node (lf 114852675792889672658419804) (lf 8560136017098110894116) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 1335429) (lf 115457138711704186634747998) (lf 9445804912619148918820) (lf 1335429)) (node (lf 11342766245) (lf 131952334995552) (lf 11342766245) (lf 11342766245)) (node (lf 1630279) (lf 1144006672785080360) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 1062972120357503038) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 3326223) (lf 9445579740334361378866) (lf 1138699)) (node (lf 8929061901273685835922) (lf 139646432968720) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 130306155323533) (lf 927851479636181056) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 7674692286165279014920) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83417800140907063963435012) (lf 3490121) (lf 9445669822222513602628) (lf 83417800140907063963435012)) (node (lf 66524279136281) (lf 927825092565123096) (lf 66524279136281) (lf 66524279136281)) (node (lf 64327135043605) (lf 9372062998708729348180) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248952559) (lf 1152998479011184652) (lf 17248952559) (lf 17248952559))) (node (node (lf 4362330141) (lf 3408249) (lf 4362330141) (lf 4362330141)) (node (lf 138551150198964) (lf 1135017065582231580) (lf 138551150198964) (lf 138551150198964)) (node (lf 2056403) (lf 950352990869733412) (lf 2056403) (lf 2056403)) (node (lf 16577880247) (lf 1062930883168108564) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483134469) (lf 70927023841401) (lf 7674728331454972461094) (lf 2483134469)) (node (lf 1053944578863022218) (lf 98959536390160) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135754527527676485877828) (lf 9298239969427482083368) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500755017) (lf 1071986467847127148) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 42332338626571) (lf 3162407) (lf 936856480001851448) (lf 42332338626571)) (node (lf 64325255864357) (lf 1144027563506122768) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929465358) (lf 1135020364117164096) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368016167116) (lf 8707908112678497615880) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 954862087250813060) (lf 3490133) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 94300641436780481642561560) (lf 810740295393411100) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 103367511432038938879508502) (lf 950357387037261832) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880243) (lf 9445669791436188024844) (lf 16577880243) (lf 16577880243))) (node (node (lf 6510092313) (lf 3441023) (lf 6510092313) (lf 6510092313)) (node (lf 11732417495893935570974) (lf 136347495694364) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 14832804045) (lf 1044957720237375526) (lf 14832804045) (lf 14832804045)) (node (lf 141303956300021) (lf 8560036937906308562980) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 1006706695) (lf 70926621089889) (lf 7010609518202224869418) (lf 1006706695)) (node (lf 1564839) (lf 86867861291024) (lf 1564839) (lf 1564839)) (node (lf 8560262142083443753096) (lf 1116991671688233012) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404873) (lf 9445372551661757775880) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961593097067773902854) (lf 3359031) (lf 8781505966376422457404) (lf 9961593097067773902854)) (node (lf 846776247694688404) (lf 837753097467166744) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53331750412361) (lf 7600977402648716738632) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192090831) (lf 6936714439023520940044) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3825410057) (lf 3162467) (lf 3825410057) (lf 3825410057)) (node (lf 102816351084699) (lf 837769590141796380) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777753) (lf 116007872430092) (lf 1777753) (lf 1777753)) (node (lf 139104933028083) (lf 8707628892800135020558) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 125906229469349) (lf 13087014928) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862583869) (lf 819741997895434270) (lf 70922862583869) (lf 70922862583869)) (node (lf 942187) (lf 1098994318964588586) (lf 942187) (lf 942187)) (node (lf 16980599019) (lf 846766893926121508) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 8707908131370195288106) (lf 79791760605864921497911300)) (node (lf 32439284424723) (lf 98962489376784) (lf 32439284424723) (lf 32439284424723)) (node (lf 44535388872717) (lf 8855364996966898057270) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579047833768) (lf 765686707202113544) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5435957261) (lf 3350935) (lf 9445777904215524180028) (lf 5435957261)) (node (lf 135801968418983) (lf 819738699360550936) (lf 135801968418983) (lf 135801968418983)) (node (lf 101553901283135817486237712) (lf 1117004865827766348) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 70926084202601) (lf 7010528436916257636364) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 837756402512576650) (lf 3285391) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4094124061) (lf 1135009369000722460) (lf 4094124061) (lf 4094124061)) (node (lf 761931) (lf 1004406080526581774) (lf 761931) (lf 761931)) (node (lf 9298276040563618513108) (lf 8781587005880947834894) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15503532199) (lf 100066497396790) (lf 15503532199) (lf 15503532199)) (node (lf 97926681115943860034904130) (lf 8855355976573503766558) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 1004407183125233724) (lf 7315726437) (lf 7315726437)) (node (lf 141304224768237) (lf 9445579732637779984420) (lf 141304224768237) (lf 141304224768237))))) (node (node (node (node (lf 1335431) (lf 141304358985967) (lf 6936777503711955402790) (lf 1335431)) (node (lf 11342749833) (lf 139651063988320) (lf 11342749833) (lf 11342749833)) (node (lf 13490512007) (lf 9150485872852442087464) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 1004417079266902084) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033517067) (lf 3293461) (lf 9003074055346641010738) (lf 5033517067)) (node (lf 31339638579221) (lf 1080973869248479248) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306960629901) (lf 1117002666804314176) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930637) (lf 9002857859474782650376) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516071190675) (lf 3391821) (lf 8707908152260916215888) (lf 99516071190675)) (node (lf 31339638497305) (lf 1134990677303361560) (lf 31339638497305) (lf 31339638497305)) (node (lf 102762974726246480931749908) (lf 1144046255204073568) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17248952557) (lf 8560136003903971360780) (lf 17248952557) (lf 17248952557))) (node (node (lf 6509813785) (lf 3506553) (lf 6509813785) (lf 6509813785)) (node (lf 16912982196) (lf 1117004865827602460) (lf 16912982196) (lf 16912982196)) (node (lf 2056347) (lf 1004406082002976804) (lf 2056347) (lf 2056347)) (node (lf 9372063017957968363702) (lf 7674692292762348781588) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 4630814725) (lf 70927023808625) (lf 8707908129171172032550) (lf 4630814725)) (node (lf 4093992973) (lf 109955994845200) (lf 4093992973) (lf 4093992973)) (node (lf 114912455614601) (lf 7527091336166825705524) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500738601) (lf 1153055659991761012) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5167521805) (lf 3309863) (lf 1062963868517138488) (lf 5167521805)) (node (lf 64325524299797) (lf 138546787385360) (lf 64325524299797) (lf 64325524299797)) (node (lf 113813078204559) (lf 1135023662652096576) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135037413930598604) (lf 6272532573176966791180) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10268893331) (lf 3473751) (lf 10268893331) (lf 10268893331)) (node (lf 33539064487979) (lf 900812289282998300) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023641) (lf 1004407179635572744) (lf 2023641) (lf 2023641)) (node (lf 68727597867123) (lf 9445795892225754628108) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 352291) (lf 2349039632) (lf 352291) (lf 352291)) (node (lf 105015911309471) (lf 1135039055815114780) (lf 105015911309471) (lf 105015911309471)) (node (lf 778319) (lf 122606955462698) (lf 778319) (lf 778319)) (node (lf 9445854497302812360920) (lf 765702100364902436) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 10134560903) (lf 141304359002361) (lf 8707709972986590625834) (lf 10134560903)) (node (lf 1958079) (lf 810740295393411088) (lf 1958079) (lf 1958079)) (node (lf 5167996939) (lf 837769590544482358) (lf 5167996939) (lf 5167996939)) (node (lf 128108608430249) (lf 6272631650169745866760) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10671480967) (lf 3211577) (lf 8560172059089269456956) (lf 10671480967)) (node (lf 1098981675319459988) (lf 1080947480969052184) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53331750412305) (lf 8855365006862502707272) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114734831) (lf 8560027917512914272268) (lf 17114734831) (lf 17114734831))) (node (node (lf 118757524684948) (lf 3178857) (lf 118757524684948) (lf 118757524684948)) (node (lf 9224227824150620029082) (lf 954863182198259740) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973385241) (lf 1004407179904008204) (lf 5973385241) (lf 5973385241)) (node (lf 139104664576181) (lf 1152999578522812430) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1026913085091496068) (lf 10939269148) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 70922862567481) (lf 837756398552432670) (lf 70922862567481) (lf 70922862567481)) (node (lf 1925349) (lf 950367285460631602) (lf 1925349) (lf 1925349)) (node (lf 17114816699) (lf 1044925280483213348) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 92919001325703) (lf 3318163) (lf 9445795908718429044778) (lf 92919001325703)) (node (lf 92487031301390908245950482) (lf 102258876825616) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344827885064449117683724) (lf 954865381221597242) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315742763) (lf 8560054936911655288840) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403094675) (lf 3522881) (lf 9003083068043453907004) (lf 10403094675)) (node (lf 1107986125593821334) (lf 9150404799263056248856) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 132505178579145) (lf 9372026965513663807564) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695761) (lf 8781415867995595816972) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 33537050976269) (lf 3408241) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977629) (lf 113254932676636) (lf 35738221977629) (lf 35738221977629)) (node (lf 1007691) (lf 1062972117136277518) (lf 1007691) (lf 1007691)) (node (lf 9298262528114529304756) (lf 6567779561946705330196) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1384489) (lf 6442975267) (lf 1384489) (lf 1384489)) (node (lf 117111747322053) (lf 9150666011339979096094) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 1044957721713770556) (lf 7852630117) (lf 7852630117)) (node (lf 141304224653533) (lf 7674728330355460833316) (lf 141304224653533) (lf 141304224653533)))))) (node (node (node (node (node (lf 548869) (lf 9445872513900345131196) (lf 9445669804630327558180) (lf 548869)) (node (lf 57728185999399) (lf 131954482479168) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377247941) (lf 900812289283194920) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 1098994320172548156) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261111941) (lf 3227913) (lf 1098976173398360114) (lf 110512261111941)) (node (lf 133603213615283) (lf 112155286831120) (lf 133603213615283) (lf 133603213615283)) (node (lf 130305886871749) (lf 1144016568389730362) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726091) (lf 846751500763332616) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 3260741) (lf 8707800055974254477374) (lf 1220629)) (node (lf 31339772813337) (lf 954846689523925016) (lf 31339772813337) (lf 31339772813337)) (node (lf 131955422757064) (lf 1144027563506270286) (lf 131955422757064) (lf 131955422757064)) (node (lf 13577380161132323209296) (lf 855760899175546892) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 999886538786652302) (lf 3178869) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074909) (lf 138546787123228) (lf 4094074909) (lf 4094074909)) (node (lf 1810635) (lf 116008409301012) (lf 1810635) (lf 1810635)) (node (lf 8523800691) (lf 765693304271880212) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 7158066364012550996100) (lf 140204578824383) (lf 7010609516003201613862) (lf 7158066364012550996100)) (node (lf 1400875) (lf 711652306021711888) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 927833888658145320) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 1062965524495695952) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403045515) (lf 3522845) (lf 1062952873400696888) (lf 10403045515)) (node (lf 29140480991253) (lf 1080976068271767568) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854107422429315212) (lf 1080976068271767616) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091627) (lf 9002893888271801679880) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117110136316053) (lf 3440975) (lf 9445795942803289505896) (lf 117110136316053)) (node (lf 66524816023577) (lf 810734797835190300) (lf 66524816023577) (lf 66524816023577)) (node (lf 9003002018649834406036) (lf 9372063014101892137072) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445818464107210014928) (lf 7674701295563557027852) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 4362313753) (lf 3416479) (lf 4362313753) (lf 4362313753)) (node (lf 35738356211743) (lf 1135020364117164060) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321693) (lf 1071979317867429924) (lf 6510321693) (lf 6510321693)) (node (lf 70926621024313) (lf 9445579723841686962196) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 10000375941) (lf 70927023611969) (lf 882798990016839722) (lf 10000375941)) (node (lf 7315169293) (lf 131948911755280) (lf 7315169293) (lf 7315169293)) (node (lf 128106595131529) (lf 98962489475124) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487820872) (lf 7674476113383164837896) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13691363466) (lf 3244331) (lf 1099008059235991608) (lf 13691363466)) (node (lf 99517816152213) (lf 1135043453861691408) (lf 99517816152213) (lf 99517816152213)) (node (lf 8781650092566125265038) (lf 139646433230912) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110621361578709332567834702) (lf 666609714423037964) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 12282159251) (lf 3318163) (lf 12282159251) (lf 12282159251)) (node (lf 105016045559987) (lf 1116985074618007580) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827015) (lf 1062965519663857672) (lf 1827015) (lf 1827015)) (node (lf 66528306045013) (lf 6936714440123032567822) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1466531) (lf 92369915805712) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 756691603112132638) (lf 12819292319) (lf 12819292319)) (node (lf 8657838161) (lf 950367284923760682) (lf 8657838161) (lf 8657838161)) (node (lf 1153058410180968664) (lf 8707628904894762926116) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 1122313) (lf 141304291885304) (lf 8707718980185845383210) (lf 1122313)) (node (lf 16040419471) (lf 92365419511824) (lf 16040419471) (lf 16040419471)) (node (lf 15772278987) (lf 1080963973643763766) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803273) (lf 8560027915313891016712) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1140973581) (lf 3440955) (lf 8707800054874742849596) (lf 1140973581)) (node (lf 34638441930775) (lf 756688304577249304) (lf 34638441930775) (lf 34638441930775)) (node (lf 62128917192781) (lf 9372026963314640552008) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911055) (lf 6936723446222775697420) (lf 16040911055) (lf 16040911055))) (node (node (lf 3959660571) (lf 3342697) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026805) (lf 1144014369366392860) (lf 35738222026805) (lf 35738222026805)) (node (lf 8120901657) (lf 1062972117002059788) (lf 8120901657) (lf 8120901657)) (node (lf 136905641205973) (lf 8707709957593427836942) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10846928731713944436742) (lf 131952334995484) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 614467) (lf 927828389891932190) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 122608297689144) (lf 1990887) (lf 1990887)) (node (lf 70926889558077) (lf 7010609514903689986084) (lf 70926889558077) (lf 70926889558077))))) (node (node (node (node (lf 1106053) (lf 9445872510601273245884) (lf 8781713118765142343716) (lf 1106053)) (node (lf 57727112224777) (lf 139648916504640) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 1080956277062369320) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 1004417078864248894) (lf 15638241445) (lf 15638241445))) (node (node (lf 900812293645844612) (lf 3244301) (lf 8560136024794692288562) (lf 900812293645844612)) (node (lf 8929061901273753084066) (lf 131948912050192) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 114912724033677) (lf 9298276008120105762874) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 1062924286098341896) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801155093) (lf 3408201) (lf 8560226106682844512324) (lf 46732801155093)) (node (lf 66524816023607) (lf 7527172385566955733016) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990867) (lf 1117009263874277460) (lf 1990867) (lf 1990867)) (node (lf 132507192107217) (lf 1062926485121597452) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 8191210140077751713934) (lf 3309941) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 95509714830349899919687708) (lf 954873077803057180) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 2056415) (lf 1062965520469164052) (lf 2056415) (lf 2056415)) (node (lf 16712130791) (lf 9002812830075578630164) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483101701) (lf 9445881518900173848766) (lf 8707709970787567370278) (lf 2483101701)) (node (lf 12550758539) (lf 1134990677302771728) (lf 12550758539) (lf 12550758539)) (node (lf 57730333745221) (lf 1134999473396383784) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 1071984269629177960) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 3260709) (lf 882809985133166648) (lf 7453250302387237781643)) (node (lf 33538930286613) (lf 113256140750864) (lf 33538930286613) (lf 33538930286613)) (node (lf 61028331806735) (lf 113256140750912) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823949) (lf 8781587002582412951560) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 954862087250813074) (lf 3391829) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 94300641436780481776877592) (lf 927828389891653660) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 729111) (lf 1004379691844468744) (lf 729111) (lf 729111)) (node (lf 16577896691) (lf 8560226075896518934540) (lf 16577896691) (lf 16577896691))) (node (node (lf 6510092317) (lf 3359103) (lf 6510092317) (lf 6510092317)) (node (lf 69823216705591) (lf 1117009263874179100) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389369933) (lf 122606687027238) (lf 8389369933) (lf 8389369933)) (node (lf 113643491687329514818043960) (lf 747687701855387684) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 13221666949) (lf 70926889525345) (lf 1071950177184972842) (lf 13221666949)) (node (lf 1564843) (lf 810734797835190288) (lf 1564843) (lf 1564843)) (node (lf 8560226109437932765320) (lf 9150485879449511854132) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487591464) (lf 6936615357632695353352) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 43432789811215) (lf 3195187) (lf 7674701321951836094524) (lf 43432789811215)) (node (lf 134702859460773) (lf 756688302966538264) (lf 134702859460773) (lf 134702859460773)) (node (lf 53331750412365) (lf 1135043453861691456) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503584177088541540430) (lf 6272631652368769122316) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1253401) (lf 3473761) (lf 1253401) (lf 1253401)) (node (lf 105015911276715) (lf 98960341893148) (lf 105015911276715) (lf 105015911276715)) (node (lf 1630359) (lf 950350790235832332) (lf 1630359) (lf 1630359)) (node (lf 112434528969722038816768052) (lf 6936723447322287325198) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 6778429477) (lf 13086752784) (lf 6778429477) (lf 6778429477)) (node (lf 1144019321196298398) (lf 810734800788160542) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 827459) (lf 1062965521945559082) (lf 827459) (lf 827459)) (node (lf 8523833403) (lf 6936777502612443775012) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 40134926082057) (lf 3162371) (lf 8560226092389193351210) (lf 40134926082057)) (node (lf 1966248) (lf 1144006672784883728) (lf 1966248) (lf 1966248)) (node (lf 44535388921925) (lf 7527172402059630149686) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150666052579048063176) (lf 7674593206973476683784) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5435957263) (lf 3244349) (lf 8707908141265799938108) (lf 5435957263)) (node (lf 30239992635415) (lf 7822230218754297856024) (lf 30239992635415) (lf 30239992635415)) (node (lf 53331750363153) (lf 954875277631717452) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946281) (lf 6567806579146423091212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12550660251) (lf 3162479) (lf 12550660251) (lf 12550660251)) (node (lf 4094124085) (lf 927843783054671900) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 950352989393338382) (lf 16711885001) (lf 16711885001)) (node (lf 139104664461493) (lf 7674728318260832927758) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10847144912192639614982) (lf 107212987695134) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1613893) (lf 1134993975837982750) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 129756532932664) (lf 1925283) (lf 1925283)) (node (lf 114852675792889672658288700) (lf 8707709969688055742500) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1597573) (lf 115457138711704186634616894) (lf 9445831934216913190948) (lf 1597573)) (node (lf 11342766217) (lf 131954482479200) (lf 11342766217) (lf 11342766217)) (node (lf 5302198343) (lf 7527172394363048755240) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 1071979319612260414) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 3178773) (lf 8707718984583891894322) (lf 1006739467)) (node (lf 1482805) (lf 918844280247222288) (lf 1482805) (lf 1482805)) (node (lf 130306960629957) (lf 954873077803057216) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 8560136001704948105224) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840614172431630340) (lf 3539273) (lf 8707908145663846449220) (lf 83418980840614172431630340)) (node (lf 35737953542185) (lf 8855392002071987912728) (lf 35737953542185) (lf 35737953542185)) (node (lf 102762974726248130400632900) (lf 9372081013107238862932) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194321) (lf 7010609501709550452748) (lf 16175194321) (lf 16175194321))) (node (node (lf 6509813789) (lf 3424633) (lf 6509813789) (lf 6509813789)) (node (lf 138551150198964) (lf 954875276826345500) (lf 138551150198964) (lf 138551150198964)) (node (lf 1728667) (lf 116009483042852) (lf 1728667) (lf 1728667)) (node (lf 17114783975) (lf 1098959680723943444) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630618117) (lf 70927023841393) (lf 9445615762534310641702) (lf 4630618117)) (node (lf 4093992997) (lf 100059182235664) (lf 4093992997) (lf 4093992997)) (node (lf 99135164195684672269221896) (lf 9298275998224501112872) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500754985) (lf 1099008065611399276) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1140957189) (lf 3211559) (lf 1062957271447273528) (lf 1140957189)) (node (lf 64325255864341) (lf 116554675683344) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364644900102929432590) (lf 1144027563506122816) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135039063399416036) (lf 9445777875628221857800) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3691192343) (lf 3539285) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 819747494782369820) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 116007603994632) (lf 1777875) (lf 1777875)) (node (lf 16846315699) (lf 8707908114877520871436) (lf 16846315699) (lf 16846315699))) (node (node (lf 6510092305) (lf 3473791) (lf 6510092305) (lf 6510092305)) (node (lf 11732696719620923932726) (lf 138546787385372) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 16980353237) (lf 1062965521677123622) (lf 16980353237) (lf 16980353237)) (node (lf 136905775554793) (lf 8707610890496253411364) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 2617319431) (lf 70926621089857) (lf 7231970447087142141994) (lf 2617319431)) (node (lf 1368207) (lf 1080950779503951888) (lf 1368207) (lf 1368207)) (node (lf 1663051) (lf 1135006070466150452) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 6936642379230459625480) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10671480971) (lf 3408183) (lf 9002866895261339729980) (lf 10671480971)) (node (lf 1098981675319574692) (lf 83567178907672) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 62127843434569) (lf 918844281589432392) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194347) (lf 7010501415318493364236) (lf 16175194347) (lf 16175194347))) (node (node (lf 119307280490633) (lf 3195235) (lf 119307280490633) (lf 119307280490633)) (node (lf 138001260109995) (lf 100059853537308) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288981) (lf 950362884863918092) (lf 6510288981) (lf 6510288981)) (node (lf 136905641320661) (lf 6936777490517815869454) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 125906229436549) (lf 89620398735384) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592313) (lf 9150404802561591132190) (lf 4362592313) (lf 4362592313)) (node (lf 876611) (lf 1153037514493132842) (lf 876611) (lf 876611)) (node (lf 16980598971) (lf 855774093315080228) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 79791760605869319544422404) (lf 3252619) (lf 9003056036550084984874) (lf 79791760605869319544422404)) (node (lf 63225878470707) (lf 100059853537296) (lf 63225878470707) (lf 63225878470707)) (node (lf 59928820162573) (lf 1080963973644025910) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052578913616040) (lf 6936741458422261956616) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5435957257) (lf 3375425) (lf 8781713131959281877052) (lf 5435957257)) (node (lf 855784546461073558) (lf 7379517368183718068248) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 114912858317001) (lf 1135019264605683788) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913489) (lf 7674611223571009454092) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1946329101) (lf 3309935) (lf 1946329101) (lf 1946329101)) (node (lf 8389107771) (lf 1144016568389681180) (lf 8389107771) (lf 8389107771)) (node (lf 1007709) (lf 1004407180038225934) (lf 1007709) (lf 1007709)) (node (lf 9298276040563618513076) (lf 9445669792535699652622) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282290311) (lf 100066497658934) (lf 12282290311) (lf 12282290311)) (node (lf 97926681079912863791333380) (lf 1080950779504492574) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 950367286131720252) (lf 7852597349) (lf 7852597349)) (node (lf 139105067245805) (lf 7674701308757696561188) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 1204363) (lf 141304358985919) (lf 846767993437749286) (lf 1204363)) (node (lf 15637749925) (lf 1135039058432458864) (lf 15637749925) (lf 15637749925)) (node (lf 15503843527) (lf 9298059825442386935848) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 1062965523690389572) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3375389) (lf 855787287454646328) (lf 9597722763)) (node (lf 64325255864371) (lf 1135017065582231568) (lf 64325255864371) (lf 64325255864371)) (node (lf 8707854109071898132676) (lf 1135017065582231616) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389533805) (lf 9445579717244617195528) (lf 8389533805) (lf 8389533805))) (node (node (lf 117108257235091) (lf 3457357) (lf 9445777915210640457808) (lf 117108257235091)) (node (lf 66524279119913) (lf 1143997876692320280) (lf 66524279119913) (lf 66524279119913)) (node (lf 134704738771141) (lf 1135043453861691488) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175177937) (lf 8707709956493916209164) (lf 16175177937) (lf 16175177937))) (node (node (lf 4362330129) (lf 3187075) (lf 4362330129) (lf 4362330129)) (node (lf 1564735) (lf 1135019264605519900) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 1004407181514620964) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2039929) (lf 8560136008302017871892) (lf 2039929) (lf 2039929)))) (node (node (node (lf 9463472261) (lf 70927023808609) (lf 9445795906519405789222) (lf 9463472261)) (node (lf 7315365931) (lf 112155286536208) (lf 7315365931) (lf 7315365931)) (node (lf 128106595147913) (lf 837768491032854580) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642313) (lf 6051162634893771505672) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5167620109) (lf 3326247) (lf 1153035862406725688) (lf 5167620109)) (node (lf 64324987297813) (lf 139646433230864) (lf 64324987297813) (lf 64324987297813)) (node (lf 131405532684431) (lf 1144030862041055296) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135039063399366860) (lf 639588116658765836) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 10671562903) (lf 3490135) (lf 10671562903) (lf 10671562903)) (node (lf 34638576115755) (lf 918826688060915740) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777815) (lf 936823494854443016) (lf 1777815) (lf 1777815)) (node (lf 66528306159701) (lf 9445831921022773657612) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 417827) (lf 10938974224) (lf 417827) (lf 417827)) (node (lf 140200551866551) (lf 1144046255204073500) (lf 140200551866551) (lf 140200551866551)) (node (lf 1040479) (lf 950362886877184042) (lf 1040479) (lf 1040479)) (node (lf 1153058410315284712) (lf 6936741473815424745508) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 11208302727) (lf 141304359002353) (lf 8781496949281563050026) (lf 11208302727)) (node (lf 1958031) (lf 92363272028176) (lf 1958031) (lf 1958031)) (node (lf 99740291179273090748661770) (lf 837769592691966006) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803301) (lf 738665109437841416) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 113810124955783) (lf 3227961) (lf 8707746011679214305340) (lf 113810124955783)) (node (lf 1499191) (lf 711652308303462424) (lf 1499191) (lf 1499191)) (node (lf 62127843434513) (lf 1117002666804510792) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194319) (lf 8707601870102859120652) (lf 16175194319) (lf 16175194319))) (node (node (lf 972861642219094152) (lf 3211625) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224227824150619963546) (lf 100062001020956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288969) (lf 950367282910494732) (lf 6510288969) (lf 6510288969)) (node (lf 134706483601589) (lf 7010609502809062080526) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 8412526037914533249156) (lf 13086752796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8657575997) (lf 9150422816960100646942) (lf 8657575997) (lf 8657575997)) (node (lf 1990885) (lf 1044951123972915250) (lf 1990885) (lf 1990885)) (node (lf 16846315707) (lf 1062939679261130788) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 110511187370119) (lf 3449251) (lf 9445831937515448074282) (lf 110511187370119)) (node (lf 102816619602099) (lf 918836583665713168) (lf 102816619602099) (lf 102816619602099)) (node (lf 100344827939109294114947084) (lf 102261024358458) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960491) (lf 8707628889501600137224) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013707411) (lf 3547567) (lf 9445804925813288452156) (lf 12013707411)) (node (lf 1107989974220062870) (lf 837753097870065688) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1080978823360118984) (lf 9372081008709192351820) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 70926084186193) (lf 9445498654650347634700) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 85837127663780156267462668) (lf 3441009) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311925) (lf 116553870213148) (lf 68723839311925) (lf 68723839311925)) (node (lf 614427) (lf 1071979316391034894) (lf 614427) (lf 614427)) (node (lf 9298276040562678857908) (lf 738671706507608084) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 31338833174565) (lf 10939531328) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907840344261) (lf 810740296198815784) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 1062965523153518652) (lf 7315693637) (lf 7315693637)) (node (lf 141304224653501) (lf 9445615761434799013924) (lf 141304224653501) (lf 141304224653501)))))))
set_option maxRecDepth 524288 in
private def p34535 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23b61f480510c3610423a6ce8b0f4a17dc1728ea122f63a142fe8e59038225744af887110ea22d444c88ed13121d4c3a685130a2a1ca475183e900a2186c20981e105823a544b18ead230708fc8bcc24f1cf5258e74a82df0936391c0be8963071e0cdc11e82951cf6007c753c6890469258e74a817d00663a2c103861f03760c3408a800b03d5046673785fd1cb23a2c8c181fd043e3aac2fb87a50c3e046428985151d460fa4028861b0822109c326896310f223848bc41199cde460c10f8eab0c3e3a2c3d285f703fa45ec742873b037617f472c81c11a82461c75183e900a2186c0f082c11d2a0464324864d084e104420785b50a4e15ac753832d11b623744388875116a226422a80010016463a753c6ed1cde3aac30f8e8b0f4a17dc0dd8ea710da1f948c5875282331e942fb81bb12ba257c4b1887110ea21e445a88991312238422a8753065a000400583850231461e8c1821f1d56187c74587a50bee07f48bd8e85037617f472c803b230e1bb4324895d12be258c438887510f222d444c898911c211543a9832d00161f9408c83851d2a0b041ce51878bfa396401d9183043e3aac30f8e8b0f4a07f40dd9187231945e68bc8e8aa31b0f942fb890112ba261c1fd86490ea611b434e87e52329460e2fe8e591d1645bc75183e50c0600ec28a91831d561e9430f8207231a1d4c3f29193116a21c4480895d07f6192423686ed0d3a465635d8eaca3273a2c103861f232306ec0f4518fa25a045a8c6c2070c3e06ec8c5c987230f21c445a81e896bb17f472c8e4702fa185475185150e7607046a087e71d661c745ae5183a2f63a140e0860f03ba076c02482c11d2a460c8bfd17f1c8d460e8b78ea30bfa396401d85150c1e45ec74281c103b60b040ee80491c8e3a540be9183230e004439d8d4116bb2d7411e8e7aa313267c4614b5d8d121adc11a87fd04fe14ac5ae51879d2a180c1f28e8b1d661f9c3d18753131a21e448383fb049208f42368ead1cf6461634486b8a3073a54723871922ff0924756517b837617f472c8e8b01f61cb4171827d119a21c4480898722f645bc75183e50c0600ec28a874f07f21e7c3d287a3084e3aac75987210ce945ee74582e303761cb42fe8e5901f609f4466887111b607f410f8eab0f4a45e689683308bfb3a2c0e0804d0bfa3ab430a81dd03c207f410a821f052e0b3416382d31cde3aac74a8e851d6206ec30f82e30bee1cb48bc87e50fce3acc38e86b70d1239ec19e81e904f6342645b8c539342233a2fec04d1d1607046298e471a120a5c16682c705a63a547428eb10fd606fc39685fd22f207742ee860f1d561e943a6898710e222d4466917b1cde45fc13d8337067a39ec8c0c0a3046945fe170917d84aa3a828bdc1bf040e0b8c8bd51798e5a06fc8be8e8a9a13314c723804d0382078430d86970186032c00f80a5026616d424f4c538d2e01340e080b1048239ec8bf81e103b2458c2ef860f0c36186410a82491d46128c74a84791a123ac47458eab0f4a314c7378e8505c645e461e517f859a092474a517d83fa085410f8e6f1d560b8c3d2874d130e21c445a88cd22f71154005827ca2f31e4417e853f0f8512a629f82fe894712a42c384a2a2ef223c8bac991120945ce3998292a2e3013472c80491c8e00a400983e50382177c2f9860f0c2a18640eb8eab1d5a3ac423c851507f6240443888b512aa45c41208e7aa2e3094c128824d1d5e394c737867b0c3a01640dd85d903de1cb416f82911d0945be0e080510c3607728b6c049018502b634980ad046945a639983490525458e8b18e5922d23a2a8b5c3491d2945a6157829d056e3a547428eb10692459e30c91658e660a4c00981e0a2c701340f085df0c323a2c75882b1053e3a547428d09869203fc1494ced99ba394a4acc87712b2176235fc347051a0a3c00985df03c11aee35d85dd0d7d33760de805903d53356309880497fb2ff456080cf1a112ac639982c90ef52a8e882911f07aa439254cca9919da2a8c27184cd15612a6666a8aa3153a134454c4cd599aa33642698cdc99ab13ac26f8cd4a2c30c94187832715c90ca6189832915e93a9e74a8eb307ba3a2a676c4f109ca13646764aa395462a9c26b8a96986b015c30f81ea98670f9401e83fb07ee30cc21585151cb130ce758842b1d4d30a661a8c330e8630a2672c701086633928afc0ad0b3d45764cb899911f1244e4cd86779306244a33ac6770bb619d28adc5c1228d45660dd81b9037a3eb28abc0a30185356e6ad8d5d0aa545563f087df0be1454e89e818f0d1b05b401344558c3e07b2227c4550a76113a345c68d0d16167a8a8c57102bd453e2b88160925f252c328c9a7125d193e32885cb0c9d228e4988999114545364d3894a88f7116423d514b88d21322494c1c103860892440c881125145262e0841908c213dc26151478832131a8a2c7dd1059450e3eb880ca283118424f435b8ae605820b1c16706e20d0a0acc1630a7e05621acc35b0b3a0d6289fc61d0cfe1b2a89ec14502d6063a89dc60b0cdd44e635586b30be144de1c0836916e144d60b78188a26709cc178513181121142897c6f70de643ba52cd12f14b22fe40cf8aba94b3068c0db8a58a25f2fb466181a1152144b672c81511d153b6605080a50b3d398e07f82909c8b398c01a802f1c89398e76c802b1cc5) (ReplayFast.packedGroup 6 0x46d62b991b38f1a1f0a8d5c14f234e3a2c0198e6503fe0b948d591b18372236c470899f12ea22d445781e903ce172c00081d0a35b469c7508e8b006639940dc8601235e46b446d88e1133e25d445a88af03a204640008e6f05ca079a8d7c0331cca3a2c0ff8e6f023300cc732823b023146b6750814f006639948d38e8b047639ec1268e6f05ca46ae1eb832aa3533a2c3d387a51d663ac416287fb0729469e74580331cca0acc15a8e591d6246860e391a0a34b185c3bb51a3961206b456b51a181fe0b2c8b9519f837207fc0f4492780663994126824f1cde3a840ff8926a33b463c063519b806608dc732519984be394a8cbc5d103dd30ce6198ea2a32b251c48444298066399411c82430851464e3a688a8a31f122c24e859ea31b106c229518b840639ba8c3c0470255460e4098cd2a2ff090c11b82451c8e39ec7568ea781463a9a8bec41d004d45ee1f2851507f145e600d8294882718440198e65005200f401c80351d46396472383e90a42104a8b8c1ff1d1545ae2b48552a2d3182c3395167809e1484099516584f6458e1708e8a9a870a6c7454d3f841a3a2a3dfc7bf0a7a1f1a4b0c99112c133b634186b698a305cc0b88026911b26844464b5d8b7220224c7c8c70bfa33724c5c67f1d5d21be437800c931306ec171827a92d721cc00649638c2a1ada493c1bb05ca07a40f3862100b23abc1338e52920f26444b548f18a26145475188ef87d2104e24d841291d70f94301851507f523360e0804d059a0782461c5690a4d227624b84870b3d21fe4cf88cc901f16642524807900e1624407487d87d2104a43cc0630aa521de4838975131921d60e0804903b121c60e091668e9b267c45a472b8382014430d81de8bfb21dc45c4429a2d639ea1dbc6850d0e167a1c7c1c10c321ccc0f08013052100ce0e08e8b0bfa39640198297053a458c15782b7076e3a1473d8e951d6207f410a821f0e6606f430c8e6f1d56078430f8013009245cc1488e47066e0b7c0f486bf116e0b064d088c4806700cc8be8033085208541db82c1071d10a60de8118858308541db811906760cfc16043b7a2de3a8c0e081db22e207621c7c5fd1cb200cc10a916f1d4610a475885150c063a2c0e0838f002202540ee860f0c2a0edc7558ead049a1e9473d867d045a230c463887110ee261c46887530da21fac160ce8505823a521c7c5fd1cb200cc10a916f1d4610a475885150c063a2c0e0838f0092077430786151d563ab43d283b70e563a541608e850e5a1b443a788cd133e261a395ce590a2a180c74583d10fd61d4c4c4887511ba44b419743b78c2a3ab40198e8b05c23a1412682c11cf608fc74a438f80663a2c723838f05c23a1416083b6871f391c2fe8e59006608548b78ea308523ac428a86031d161cac1608e9507a245fc0be861516ba0e3c477887713161d4c3cf87a51d5618a438c86708e573964758851500763a1407d86d1119a21c444b918e885300cc10a81c10c3207740ed8049059e391c1dbce95047a04661268e7a806717f472c8e8b038239bc0dd80331d62186408c8ea105ca0edc74a82cf03b607840fe821f0022004c02480511d56391c30f842903d222dc43a88c5119e1afc73d86d122d23a12368c0fb04f11afe04c822d0cf219fc33e8eaf1d5a1c44347c8030d6d10a67518e47066e45cc742833f1cf608d4344868f04da3ab42518eaf08f21bbc62843b782323a840198eb10c3207041db833706723a141649164876f39bc08c8ea10d7e39ec74583d105ca00cc7588619037617f472c84291c8e05f412982511d5e394c310805903de22d445c887110ee23ac478838f076e09243f288131d5a3acc344871d0d6d10a67378e8b02323a8417280331d6218640dd85fd1cb2070421446bf9d1604647508e6f05ca00cc7588619037617f472c81c1067608f47238429809207740f081fd043e0b247558e850c3e03ec0f48d0904f104660198eb102323ab421491831d2910a6756861903820b3c0f080491c8e09048bc411980663ac408c8e95059e0ba6401839c823300cc75886190382093c73d823d1c8e01240ee81fd00663ac40e08619047a391c02481e105923a1419e8e6f03763a2c17185fd1cb203ec13c88cf10ea22dc0ee821f1d56187c12d8cec806739bc74581c122f63a1408c82df05ca3a841748e9500663aac10f860f03ba01248bf82eb8e3209ba019d17b1d0a0b7c74582e51d420ba474a81bb0c3e081c01987e50fd61f9c7568eb30c2a1c7435b86790d1239ec12d8e530136337445b8875118a0ddc11640339d16081c30f87a50bee45ec74282df05ca3a8417485fd1cb21d34326842712c61d4c4c38871116a00ca174c1c105821afa019ce8b0f4a17dc2fe8e59040e187c3a6864d084e258c3a9898f10fa22744c68879120e192417582e905ca1cec019842f08523a8a217c3e900a2186c20744298bfa396421389631d16081c2fb8d431a7e0f9401d842f08520fec29a893b10fe249c4da86d10d423ab2368c96f12aa1bb430f85f70376350c30a86b90cf21a0c34485d91d5e39ec39586f519ba205c3688459096500ce2fe8e5908da00cc75183e500760fea019ce951d160b9475085fd1cb235041f480510c3610442da85270ad6461c756849b1c8e00cc0be912d0235461e37686fb0dde3acc757882510d5258e28985151d46)) (q (ReplayFast.packedGroup 6 0x4592004c1e91cf6032c74280631d621cb40198e650552001c75081b905da09ec4698975117623241748e5304be3abc33f862100110ba604d8059232e08b20f4c0cb1d0a018c758872d0066399415480071d4206e4128824d04a6394c7378eaf05da0164310827b1a1207ba031c0331cca0ba40f485f30c0e18042fd8ea31d5a3aac38c80630d121ae435b849b1006391c1218e9480c739ec0198e6505d207a42fd8eab0c023ab42e5919b04723a540318e4685d319e41748eaf04a60d2473d8ead0c221c448cd868f1d290ba60658e85000e3a841a58e6f05da17442eb8679006639940dc867f0cf639ec75681c504a2104c729805903de22dc4d0887305d20cdc19c82351d2a025400680fb1cb20b4421442e9806639940dc834b1cde17440658e85000e3a84176867f1cf60944729805903de22dc4d088cf0cf63ab42ea827b052e0a841748e9488ab039c060434b849a09644c58e7a83d3001c75080cb1d0a07a48b180071d42032c74280331cca06e41a58eaf04a6096412f8e7b1cde394c19f8059013608b44638991117245c40f3434b8ba6001c75080cb1d0a00cc73281b90c4239bc12682571cf6394c19f809b045a231c4c888d11a8609ea0f4c1e91d5a0d241a58eae869300cc732825306910d2e0f48ead000e3a840658e85006639940dc834b1342233c11d8e7b04a209347298e6f00b20bb40f788b9132225cc22a8eb30d7e0cdc19c8e950ff60e6235fc0cb1d0a001c750824d1cde0bb40198e650372091474a87fb0d7e1b4472c82d10739115640986f10d910d2e45b81e91d5a3a2c0198e65124e0d2611d8e7a83d3001c75080cb1d0a00cc73281b9082618441a48eab06963a5440184551cf60cfc0f48e6f04ae394c04d822d118e26444568d3f1189237640986f50d9123160198e650372074435fc297073907a60038ea101963a1430883491d56104c1a58e951006115473d833f006639940dc82ed040607a445a88b7133e268445488c503a21afc11682a71c8e025472c87c7808e030a22ac0071d42032c74280331cca06e4128824d04a61a247298e6f1d5e1adc02c82ed04061bb438e84551d6622e4409899112e61b221a5c0071d42032c74280331cca06e415082371cf609441268e531cde0164176820308aa464c0e843498826001c75080cb1d0a00cc73281b90e320d2474a82a1046e39ec128824d1ca639bc02c82ed03de22d44cf88a903a207f413743498e3218440198e6510061adc3448e7b00c608e472340638e32184440186b70d0a1a242f785e50d76001c0658d411a8a126c24e8ed9069239bc8dd82190f6e1eec339844d0a9e018c17d81fa8693001c75080cb1d0a39ec19f80331cca06e417680c3008e396415386d111a625d445d88c9001307bc004822c800f0d2c1a480331cca093c73d800704763ab2003c7c71d2a093c73d80331cca06e4003833704b609747298eaf013619fc310898f04591f1e127919b1cf5001e1278e7b01963a140198e650372096c12e8e531d5e19fc3108cdd116a22dc4cf89a11152255c3e388dd1d62181439681d1000e176246ec80307311f1e0658e850066399414b82a9072a200c758442990060e521a6c2e50c42467a19ac0ab0b3d032e1a680cb1d16071c0198e650852469c1278e7b17fe08ec74a8ead07260b148d482c31d6222ac4d088dd22f23acc3d18e8b225a0f8419a4429819600cc732834f068e39ec11b8e94869b032c1a5ce8b006639940ff834984aa39ba08cc6111011032e08c84291c8e00cc7328d411a8a032c73d834906aa0d5c0518e95048a467475640cb823210a472380331cca35046a2823b046e3ab474a834d0696463c063c0c70022032a3a7c56f0aa50e6e2b9815e8233046452e8e948233469c3e3839b03fa00cc7328ea122fe3aac2fd91991162251c484822502323ab41268e7b0472391c3a7871d0ffe2cd435d82c5058611b424d8c328e9f00cc732839b1d4245fc11281191d5a093473d82391c8e3a847458eb307b2469c1cd917f1d561e9c0fe87c7006639942fd91991156268446e832d05be46e44578975131a46ac8d381c7051e0a342ef87290e66004c07f8eb11cb223c43a75199806639940dc91a903a200a401c8e5901fe04aa8bfc1fd1d16086473782e514ba3a548d3917f116a267c45491a9072545fe0198e65037207a40f3862100b246647574a5d838e2ffa1cdc1c714ba45fc74580331cca07fc737820d1d5618a417a91af1d5a46ec38c86090ce615bc1cd82c50f8245e63ff839885eb071c39a82f522f207ea1cdc1c7166a0e6c40187c10e6a0bd41474b358ffe0e5252ec7c7234e3a840e38bff1d2a46b45718a5d034a2cd28d6ce8b07ae0b0c8968ae6a3570b0c89651a9806639940dc82c505863ac472c8605007207423e3c1c70f8e45fe74a8bff806645fc73247c79d423a2c0198e65235a3ab48d58e6f0f8e07f41068eab0e3218243148673038e05648a780ff0586050c14647c79d1646ac73791b71d660f640a791a7237223844ba88af236e469c8d485730f8e08645ff82c505861f048dec55102bd1f1e0198e6503723aac3e385fb082607428d4d1a7006639940dc91bb1d5617ec8d481d1189200e41618e58a3771c643048629043219c28dcce8b07b20cd43cf87a70f463aac7588609058a1ccc4018776a36f1ffc1ca82c302b1) (q (ReplayFast.packedGroup 6 0x14a2235c3ed08d510361f4840c881f0fa420744c38b82130a212c3eb084908d60e28234898b170426244c18b821302263c5c1098d13262e084c89063170c41848298b8620a2416c5c3105939960198e648527071c1494295838e0a52148c1c705210a360e3828c851f071c1474e63838e398a93cc14306b506362e2818c830f17140c341898b8a0622415c5c3105520be2e1882ea3ef0ef48fb52078fa2481a8bcc79322f13a9e0e28ea6815b0714056513d8b8a44f293bc7c10f7e48343c591a8a4eb15bc33387c2a4e7052c1e3818f8b8a063a938c41b0aa510de1f88436a4df006c098526d88c21292935c56f10c649a633387bca4cf05bc1e0818b8b8a062a8e6d1cd0f59499601f808aa413142c3b6920891931e5c46452638eda1d6c6a252618d4e472a92fc55102b949762e084190aa5496e15b82bf1fa9496621f8552920f0ef40a582fa91ef1d2c47b4905920e241292bc13f229d489e3838911a44e2442490c953124123de28485b3071623da48ec9351355243e20b847b086e243c48e52558286057a47bc7ef022623da929c78d0f821f143ac88c4a4a3153c229524f86261e143d6524d8f0620d43e585b307161d144d287eea49726543d451e5824e4792924d15d07c5491e2768706a33f07048cf5245820e0572921c6d107c549063ea87d30be148fe2c5859d101948f64cc8910a4771ab491d52038eca480a453c8ff114d48ee35385f0a28f1b7c8a352398fa20f3490852378f62264c4d7c9b10b7e26bc40b52358eca1f02472c7cf0b7e0ebc3c4881691a3234447252338f221f120b1c7cf075e058a918c7650f7d48be189922d8f0a1ec2915c4fd0e4d470e2b691c283d317141e581e8a45317141e6882ca28f171407191468a33142428c45238a46453420186b8a44f26644bf519d8ad64672912c1c105ad488e42e878d0f81480e4319202a43f0b5c90f82d890f71cec293400d801a251c43d52218fae48828e1c7712385149e28585b70a4d05ce0b984650b3d48861e1921085d3170c174521f809a077290ec54f02b524d64a98934924726c4491521b8fae0e443b28808a43300fc0615217986625ea908c5c324214676285919ca42b14242ad81130e9216b428d514d8a164532209c50b0825484e322856500da105c26c8438a423217c36e882c9303260c4c0520f8b721ac4402520d8f1e194c3de520b8b722012904c4030a45481e2e1885d0f1a20aa461c50b0b6e1dc446145d7878a170c2eb5203900e480c3e0519d8ec64672902d02f08ee3b9a8e1c50b0b6e470a901c6ad0d4e4662900c5b9101547fe27d915aa3fb04fc89ac5c5078244d28fdc50b238526963d682f985f226928fcd1db0f5947de2e2814b02de063a8fac63f087147ce2db880ca3e311842cf51ef8dba21b28f6c43d0aa50be64d3899485ef0bdc2a882f8a3d722944a989aaa3d31f343a291e786e61fba8d6d1ad0f5147960a191e38ada05728f0c5890b160d728efc5090e86146a478c5c511e10ba61df82e8a3bb15b48b24d418b16160c6a051db8ca226528ecc31b0e921eb28ebc7830d1d47562b8815c85e30bc446bc34311ae474e4d388e4a3a300fc06248d5936223528e7c6e32395473661989929273105c4d889390a69472e3c987970be1149e2b6852691fb23fc47e51c98ee216dc40451c78e8a1eb2899c785061244ca0b1c27302c547162e283c52269470e0938526a38315948dfc63f0f6126368aa898ca373157c27685c8931b0eec1ae835f051626328dbc6290ce546be3e98808a35b14c421c51ab8f221f028d4c65f0be2469e35387d51009467e30781daa33b16dc293519b8b3a202246cc99911b146663c7878b0be1465e4d389a50fe11b4636889aea3031f6c3ec85f0a2ff007c06451798a1e1f6439c51718b861f741e28830a2cb142c2da8526a2c7142c293514d87fa148a896c6090d6d3ace285852292a3254c4a84eb181fe0a32049c5c3079a1b7441740918122003c04948c58cbe2312757c6c10e0d3a8e37186e50be11da63ac87690be13966430878d0b861d543b087d11cb13a8613f83589d0b1f341b687ee9cdf09cc8454e599052351636986d90be1350e2b9815c9a83052c0c44d3f8ae622e247dc95112a623ea684c56f0cce1f12619c9b1135d2ffe3eb8b358b721ac44054a5d84fe0bea4c7c5bf0f120ea440b498d846217c24c5c41908a524c64d389a491ef26a447b851a924f24c43f789991351243e4d3890e921309cc1a148f7933224c2478c3bd029644d2347c5bf0f9620ec347881711a72694468c9a71365233e09f815c9193188c41448c7a29a2692462c78d0b86194c2f887db0da620a245cc14302b922d628587670d1617c2456c7550ec217c2450c9a7114121ce4a8895313391b464d888f68d7f050c3cc82fa8d1f20ec317c7cb0fdd175e09f91348bab15ac3e0442982da0622209c5b507fa14921a5c075116a267c44143498c5e18b42a942e98fba07a63cc882a8197011c76c80c280c7182433840098c121ae2003c1c5230100160038ea101963a140198e650372018c75882a90c0a1cb4004833f1cf6094412682531ca639bc757805905da18840f788b5116e267c4d088a9119e09f4002917103a100260658e8500c63ac439680331cca0aa40038ea1037207a473d80091cde095c1a58e53013608b4463899111a2) (ReplayFast.packedGroup 6 0x1f343f75375a302473e41591cf10594dce3e789aea6e3166424f536f82de062a9b6c53f0a9e11429b5d36705194da61b7908ca6cf05ac0a2818897bf09cc5ef5315a62a0fda93fc16b24fd04e60b483730f9a04e29b2c64b00ea2346444896482c7058c46888e4a6c7212c88044bb8976140a9b0c4cf08b212d2945c7d706b9235e0a4928a827309cc1d688d70271246648c87b0927316f449c45358b7a105c29a51338f9a1a743f84139827244ca9afc5ed0d714d7613983ad06e6422a899c3ad22654d6e42585a5134916062c089aaa6b31a8c3f849a58e8a2692937c00f24dd4d5e02693558c3207829a9c04f10f9189631386250aa54d462d0851aa69f476c28d53358c164cd29a6c27314f126be4d785c8a69718540f053498b4247e29a3c3f10a314d1648e862ea39b1f2c8e68816a68725442e453418f5a2fe643985c8833306cc0cc8bf8934b26948f4533f883213ec229533d8112050c8a7533b8ede201a99cc6dd105d45063589140935f26bc4a441358ca61efa097c135002604ba99bc7430f5902a60548026a66b1824403533388c2038c26453318f9623da997c68912c54cb63b29325a64a201a995c6df265313e4262532780be4992992c7190f7d4c8e1f6859ea6431b748a2531f8c46460298ed18110514c6e02481e0a6331e0c3d651e78f9a479a4a1c943232a0fda2bfc66d0f8911fe2bf847ea62f08c41af5315921622ca989c613081d26760b680d9030d10962128552923324644ce53119e160ad476d530f8c1644ec2f38776935b185c20548e9868623a44d6530d8e621dda985c09f01854c263ee8830a60f153422953058c4e44ea981c41909814c0689c9241100949863569260a5ff116449f51bd8a7a46f297ec59b09494bee3349230a5f3185c20852f78ae619a43e249858b42155c27083f113094bd62088613094949de4319276a5e7063c978c0d701ba009a977c645245d450627c9140a35b01b432291aca5db21843c687c4a5d707cc03252e98d2e1c22973c85d0fa24b963c68828a5c70a2c39c521d8a764872970c789250d4b7e33285f0a5bb186c43e52db8aa2058296cc13f02c14b5e20c85028dc71b9437188aca5ab1a0c35c52d387de1cec75952b38ad216dc35884fd08260ff495952d1879606228fcd1f90a354b3e025840ea59b15440c452cb8b32129a964c04501194b1e3cc83cb10614b1602d808ca5870f14960c7dd10554afe920859ea57b1f0c31984388a6714cc3d652bba56e114295cc66d0f7d4ade2a687c4a56b012c20852b3893e128c23287c6a5630f1c8a952af8f2a0a0c39c52ad8afa2052955c22f06bd4aa676c80c48a6b14d433b8438a54f17c436ac4670daa1302952c9b3254724c48d452a186ae167a94fc16f031d4a7600f812aa537179c3ba52998032023294bc7cf0f0620fc40b522d862a48b2906d20d252b49044045293808a1032948c6110d6d24ce231859e8193027c0644147829a051a497c92f0a2d247e48f893291ab235489952818b421d24940528f879a481a4c2c5190ca2252c2e4488189621c0c4408984a51b105c8fa528b828a009a944c783250f1f2c40b52858b361322941c6330f851dfe23084c08ef31dfc2ef87788967116425952818b9224bc28d527f828a041293ec0cd0965498e3e8882ca37f21548df400d801a250a92dc7cf102d494e306840ea35316cc3e683790fdd454e0f882fe986b014430d81e093631f4441549a78fa220a24d0d2631051267e22c84b0933309fc17b499783e20bda4c8c4830b3d260e20c844a92f30104022852492eb05344b7c0610aa525ae2038eb2828f051c01349698ca646a245ac7571169148e285852292cf15cc92949538b8a454a462c8611189237630e88dc91ff0af492d4329864a0ca213ec2091869079e0dd81e6837f06fc13e427b837e09ea13cc1bf04f107ae0dd81ea83df06ec0f7422d837a08b21fbc3e507ed0fe61f283f887eb0f941fa43fb87ca0fea259c5bd0965146e284851a8a2f142428b451d8a1214722e4c5bb0b91205e2df8816903316fc40c48158b7e205240dc5bf103512de2de84b6896316f425844b58b7a12d20e8c1b903a123a647f88e8918323fc460458192a6160248cc953123122964a988a4922b254c48a48879322221a46fc99111bd25064d0894092b726844b549039342240a44cc9a1113122ae4d088aa92af26844b4491f9306247a49dc999127525564cc8996927b269c49e493f936224fa471c9b111c523d647a8978928f23d44b3490b91ea242a449c947112522264a3888891e725d447948e192ea238244dc975113517664cf85d890df267c4374945933e25ba448c99f112117664aa85d89287256c2ec494192ae17622c0c9450b0124fe4a08580927b250c2c04535927a14d249dc93b0a69246649f853488bf246422f527b8c3e07b60dd81eca37316ec8dc514d8ad216d48a65233827e0622904c5b7241123262e188c8a42315cc919514789f6451a758c7d1242110a62e284288c5b071c75842f58c5a0bd2475c03b11d52ac630c8ab0a2e7071c8b94871859221c21c7c2c9071d45162e19144a29717048a541e1838207820efc1c103bd102e1f4840a88230fa420847398a1e1ce2082c5110209076e0e081da83bb07040ee41d9838207620fdc1c303f514ae285852a8a4b142c29245298a16)))) (q (q (ReplayFast.packedGroup 6 0x17144f6825904ae09341af8d711ba635b44098d7d076237645f38725095e372a4f6c39f282e16442c78c6318ce50441ae835f050a09441179437282e17144f689e90a8e152ca228123058e009c032807d178e09bc0618da11a99319e1cf942698c70e7ca0b85490a960bfc1d9839f0b8216442c7941118c631941af825304a236946338a77019e13746bf8d7910261c946c04da58766170463186c5030635fa6b3c5c1276d32de2c8858f073e089c1af85490a96504417f94170b22163c1cf822706be359c2e085c504b2095c6a48d6d067638141378cb70762204c5f38e0d095e1c946fc4cb78b82170c2e28bf1196e033c54a4d7d8b8217141d88be70d8a2faa6b6c5c503062f6a6a4cd75046e08fc11e8d6d1afa51946a44d67873e15242a59153282135366d28d591a9a09146b35425a84a30eaa2cc1c7038a0d82a07c6950be127be0ca89ee84fb06ec13e5401a32607429dac35d049e0d826f6c05f011536d6a0794008e1b15242e185390e1a51626d7ce0d1bb208dc6d54da18e324ed46c9cdaf1b2636840ff8db49b27081c1068d929b5f36bc6f682031b31518ea318e151d4e371411b8d9f28cb01249da5463847e09146e28d9f014608d402485dd03b90f3e1e78e18a8c3183ca2fc04903b92b860d381af15c151763348868a85f183ca17545b8f8621aaa2cc86b281e1f0aa17c2211c03010c0ee421b843650ba6d2cda5048e090c70043cf8a92170c2a585c5079d515e4a2895ca8ab22c44448070a8a7179435c4da59b3a09246d254518446513e391826ea89b170c3928868a8971c7443454498b8a294c5469447832e28ea694cd29108e346aa22c54b0a720572a1ad43517d1510e4f6819713bd51065c08b85107e2e22a1fd437287a06765c0819d15ad50f60c88197161150ee31481faa87317149f954378b8a2fa4595943583522b7aa19c5c50b864fcaa08c5c30b8a5044a19940d075b0eb45f85433a822170c2e2943197aa31b4a16c3b118b94fee9fd942ca85f18a402f81faa85b17146628bef032e2e1aa15ccc503422fbaa13c5490a960bfa9fdc7e50b8650aca1393fb10a63472a13c5c310a2509aa15c7e5106e20ec9fd513f895e44faa14c041011d509e4278cc6a84b509441c88351859509661b883f185d508e072805500e130e661688391871508621384fea83f464c9fe4c978abe325aa0ed41d1702068451d541d832e064c546541b965650665f481ad14a5505e2e29413282e29560d781ab14a9505ea0985c5282b2cc40db8a30a827067c0ca81a3148950462e2941117a70eac1d483a517a550462e185c5282231841d18bd8a823170c2e283a1074e2f82a07c5c30ff221a25e5cb25035e2f2aa06c3b3075e2f6aa05c18301a1502602b93f4875b0eb464343cf879e095417e54078e5a09ea691c85b108a2144691540580ae07b2a01c859109a348aa00c58f0b86160c434886b0eca20329ffc61d0c954ff602c93f4a7f7170c6668ccb107233029fcc6230b82170c341870b0dd54fde0aa8070a7eb18840f553f3952a2fc40c98b88a7e310ac54253ef978e065c60653ed80b2187c0f553eb8f8a1f0432987689d1b1dac74653e998260de460253e783d64f9632593e3928e22fa9f0c151159d4f7e2b987c4a7bb0abc1598ff2a7b70b5c29082d4a2ef00dc1fb917701814f66221842ea7af242c44553d58f0620f440a53d38e660a429e8c56b0b6e1d8c7595289906a4a2295fc5b9257d4f3e223860d008a1042746c573024e45947468528a79b182430887bca797157c26a85c8a04303f405380269f6b157c27689ae93131cb44c44e8d8f22050c738c7c302be103e022860d088e103a733ce711fba3ed41028e669ce33a340ff820b1ce13a36746820120414f264c0894ea78f16dc2dc887c9f77184c30b88069ddf16e4359880a9da33b447dd904104863bba7ddc23704723c0a768cfbb1f9e08f476853c5a78a3fac11c8f1aa78b08f411b8edaa787416477b82431f854f0616e93ab81fe0a527e3cfc727563bcc11d8ed4a75709049d54fc79e3e3fbc11c905c9df73bec11e82431f8d3bee77d82371dbd33963d38ce4a77f090487353bd8022007c09653bba0f208dc80653b9a7724eec833823d1e514eee11f82491de94ee6869905504823c5a9dbc4950a054ed630a81dca7673c143d38f24a0cb419419f833920b54196868833d20c94ec679293af8472418a9d6c61903b529fe9d680bf017229fa9d6ca39017a2db29d5c2471f7d335600a80c293f316dc3b68cd51d6527de4fc885513ed29ee0d68a7a97f32fe43d84bdf810601f40134bd7843a07625e8cbd117be2f5a9d4c429004d4e9e76c937f01854e9630a81daa747011c09953a1802a005c8e5539f8b6202fc0bf539d905a20bc3cb9180a67f19ac99f525b8f06496a9cdc5a30b914e662d184e70b914e5e06f80d9004d268602680510a4915ee40589a1101112c62bd84b0a72b15f425853938c221dda9c7ceb3271e458a9c8c7770c2e14929c7c04f02554e362c4858b06bd4e2e0fa8630a7131b74417882d0a7a1e5c2c4852522c6185c8c053878a0a104c281446988d2009a9c2c4c7098a153c2cd818e882715a420953838ad2114a9c0c5e50cdd4dfe023804b0a494df6920880a93431f4493089a082934d9c0c6818b02921a329bdd1cb105d4de6024934aa6ef) (ReplayFast.packedGroup 6 0x4b4c21a549d8f320f24418549b8f320f2499c47ad8f0a0c3c3d654998c1219ba9acc5af26b1525e13e80570695525616e86111bc9524e3a187eea87f1f4442f943f268d52463b7875d1d4547be41591ef1061523e3b691628847108c31851e7a1560ae47f148e991d2479aa46d36d02b517a61a481fa8bc317842f486708bd7178c2f5866ea917189433751f98ab647e2a44c21d28ed4b7602892dca90f3eec2055485809a077aa41c6a10e111b0e3618958a90301349a553c1a7820b5aa3fc0ff05254d7e2f185ef0d7115d62ef935e89031a2411a447d88fa15d4240547d8c7e447aa3dc53d0a7e0bf2929c44124a5477e2ad91de883b10740408450a8f317742f68774a8ef1864a2f547583ee0bfaa39c617009621f2a38c799105d1ad62ef85ed0d6951be267939aa8db18443ba546b88421322a34c7d11015519e2e084191bcd518e0708026a8b70c7c3d654498ac2168c3a4892ea6b31f349ac54458a7a12a29acc37726b1510e8769073047e4482a1fd261101550f62678cb0a5af114496b844ea87307e431854378f9626ba9a9c61326a550ce10b915f80be023a497c4e107e224bc2e44c61898a132420c850697c3170c3ee915f06bd2a762708a9c8a4715a42914bd98c3220321d3c97902b50e8e1d383a318c12f4e5e98bd917c1509e1bf87450fdd425e1dd8998a0871e143c18c6c988b410c3a287431889410e625874919793d567b38f4b046e3d5219dc33b20ce425c19e90d286770cec82e833920850cee19f833b2121505e3508704a82b270c0db89e480c7018c3049452a823504ca0a540d84b2095441853fb849e093417f4105850a04129fcc5370a8a056a082c13d02094f7629b854502b9497e29e925ea78b050403252eb883a4baa9e1c1c703860bf286bc5430a1e0a4c17e50cd9f36433428a90d697b30e8c5ec53b7807e023a9abc3c318c647bc98453478fa21b7442f8828a6874d0c0cf81b7179d4d0e53a81a3149d01ee4d991d3068501e603c800100f51eae3d5852d0f654c9e4c98c331be94bee1e487990286454a96fc2dd05aa1ccc14a52d181b6452a4fcc7d11056473c29e89f8a5831e643c9829096cf0e941d08b66a503052c1e3818ca45b0da41f152098b524d1a5ecc3a1074a2f628dfc1b122d706d452251338b5e44ca808c55f237d38f62b0928092cf21844b34e3b832a50f2719c3a92819262614f89889c5f05140c34e19856e4f7270bc5672459117e43192fa87cf0f9c22f4df5908237d26e2c5c31b8934f62d08d3c8a43185c2904cb78f9632da70ac217264d2f5e0218bd69c23052c9684e0f85a64d5a702c569241137d63e783a5098d20661439178902f1b149ca8818898f1e0c40b4469898e131421084689be726043844df18f2e1e4c8c08d451059379e285916a9bcb0b7416a87330ee937660b785c50fae16e42cf4dd382de061a6e2c50d07d615cc6dec78d0aa536d68538f0508f242826d9c765100d36be6d78db305620aec7ef4db3a14e43e415a8fee9b5f431c80882ad21f1369e9a189aa924f155c2d587431096249c28d4da5936624c43174da18f064dca6cfc0170bc2366610e81dc9b0316744054d7fa6da453a6bed3c52785008e00b8023018535e60e48fc7048a3bea1a8c3510b3d35de453817e943b1e6450e4d7185ae087c90f4a19843e51824edc9db1086216c2f88d4d143135b62b9850d07d61e4450ec1430aa528665058a111432170c286878d07d615cc2a9813f288528664ec81a913bd27be0a582fe93b717c46a68a191406211450e878d0b86280c28683eb13b615cc2a9813f13dd276e4ed81a713c935763b28573244527be4f789e49ab7087c3df4d4d90ae21545014d4990c24b9269ec5570b91260e27d898299cb07c41dd82fe8a4314842084cb79076263a631c3c3258127b632d92de91df0064061470d801e006406246d78096184c477454b89ca326229cc6db0dae17c21e7d4170b8a506c386824f04b60f3ca0b8d490b8214e406781a1195d14e6a0b9448879f1c3412e824f18c6505c2a485c30a9614e413683cf13da34f46d78db510d61f0c1118161287d319e6ec82371c1927b67028dd3046e369a1e7cc6704da1c3412e8c63282e170c10f8cb710d60f3c71d8e2f0f4e33244218cc2879f170c136821f196e21ac633870d049e318c4f694170b8216442c78d3d19ca38cc3d28e3d05920d841e74cb78a9214e43e28db50f85319e136870d04ba093c63185490b8614e46de8de51be208dc69e8d991be6087c6da945a8e1b27b46f3941713da1714386826d196e356c128824d1aee36cc6338bc7019e297a386d41718c627b42e085490b8614e43868e171a7a38646da886b0f8635343628caf1ab619b4544850509e6383a6add41713da170465b8d5b1815353629c89ed18c6505c3868e171a7a38646da85490b8621ac3e18d4d196e303c6adc24d18ce36ca6a6c5c1196233043368a8f0a0a13747074d3da82e17042c7858310664fec404876519ca20fc41e8cc099cb33243628cb28e1b37d42a385490a9614e41298dc5196e08fc11b823d1c2a367c6ad93f9043a359c3868e110f8a114c69e8e0f19ca386265bcdf50b22163c6e2835f28c632da6a4cd491ae132de11e8d5c98cf081c0ff82051c22367ca178d3c98c7505ca1949eda82e170ca1c8cb7073e505c2e085910b1e)) (q (ReplayFast.packedGroup 6 0x55ee2ce818eaaf320ec3f855778ae245f4013807f089955d65358c2d035a2d1aab9c0e3250155c6ab88a2b03562c22ab8c1ad035e28a2ab7c7190ce9422684481ab035a311a844ca73035e29d27cccf9905660a9c8444f999f320a6c7c8411581f604525e6d343179955b696b8506a69b2a049a68a74aad73a7c21890e2aad3106c22855678596398a693c56f0a0d119e23384c899a33344693884510b63482693cd19108e349aab2d563199a20fc66055639082215c42c8d1c99a333446614d779aee24da5fcc56117f155863a6887f280a174c0df40798bf210c403c93d707ed557eaac8188aabb158431f91b910e61ea2aadc53d2ab305840ae805b00824082aabc0430c1e077aaaac5110a1604ca1d3c56d024a0e9aaa9c733051d55463e8885f03d152161699484aa9f015401580e500e955362fa861f08661bf4325554b8bf209f4aa4c3f72a8f240c45b554580da139401951fb8ada47ea9c8c6910469421e9c88fd121260ab48435391a7223fcc14d90aaa7230a641508fe2a6d309cc9b444b5924630cc25a51658ada16d49c89164aa431e3c3c585f1115a5482aa1c6890d0a0d7a212c5730f810d261a48424aa8316f42d192feaa7f1e2442389aea55b142c287877c896f1e6441844b5896e12d429892acaa7b04fc0c64bcd969e311c0cb8bcc816b0f9445b88bd1206256c44483f7016a01d2a93c02b0bea11e47cbc43107ed3e4ea888c9909e233027bfcf931f2e0aec7bf54d182260e1c764468f8a5a1a3a9adc56126b527d64fa93c382861e449e154b79cb252da975c6630cb2460268bc8631a1133ae675884710a6345a675ccbd107232fa650cceb1072214c6504d2baa4e214c6954bd38b4a213ca68496b8ece15ac4b5408181024baa1d1c3a317a546fe0d391bea6a3155c9a845178aae145a971c79525c548262ac92089c5f05ac717553b89be1c1a9d3c50b274d46b62b291ac92d3218c4b44fb590863ed29a4c55b2691243e266890e895312a43e254d7a9ae1282a9cc4630d2954de3b1914caa6b1ccc3be52b78a764ada884ca9110b62b02883d107108e216c5625107952a210c5474ce5a212441c377910496470eec67282ff03ee023a590cb21164533ae64f884719d534ae66788471a5554ce1e19308aa631b746a452d1883e4b42a97c6590f8954b61a382fe8fe31f2c3f8552b8a22143c1484cc9999e213c6644cd199a2210c6645529aa52334c4278cccaa53210c41c8ccaaa4f334441c8cceaa4b107c2614b21908620e459054fba292097c27b4929a9f624a464d54fb89da53eaa91c56b22c9548632f87beaa3f0224a46551d8a9e0bfaa46c57129194d860669360a6471434991551b950a546626e8c94aa23544454284f31935545e27784d5151154561b78c84aa2701f492a551189de13b4547550f8d6213f424f545b8f06516aa86ca9323862a2aa85c461098944c62b891308a2f168428b54d18f9a1a7ca684c7589e6137463a550983e64f128e3c31b238d541e23084f909494ca62309328a3e317048f8440988121492a31d0ad219208fc829532b88c24caa06dc0db28c5541632583f72a07240c4af51db80d6001221cc06d087113de23084f726051eae3a4921523b61eaa494c4ed12513aae7559001040240e2a80c37518fd53fe1e4940d05fd53bea7789b2a9fb1f44a4e54fb89b63252a7cc19713b94d3e2b085a10e924d3c349543d89ce50f2955cc512556009aa7bc641245d53d609e811d02b553ce3628b7ca9e31f4442f8b349be337c441554efa3a60d12494c4d5196117ae2f5892890fb184c43e54ed8bbe0a4a89dc02f0c020742464c8c9227514860278520864f0c3c1938ad2a9d70fc45ad52db8a7a4b6aa74c8f5117d491e31f9246a46f1e0c91b54e7a2722032082c11d02092d2e187831b1695014e2b8812500a50c060e381c30601539612f949c87470eac1d154e382220032a70c6410e0d537e0e381c506b147ce3ad94c696df1dc48f94b6d96de133c5b654b790be1f4490743bf8f320efca5b82e8a49b0c7c92654dd87864512a6dc6130c223acaa6cc0470259535e30986b69233159c18a8785123153560cb8b78a9a7179435b45ef8bde1adaa68c3770fe1533e0e58fd4a99b1c7435d54cb80b6009a99bc55b266d4bbe2b292eea993156c3a1924e972b00bc0e8417197622e541f88b9e820b05c408252f5a5ea12828f7c0831d0b048c0ac49798e863a12295c799079247ba203c773080e14aa202c54f02c1014e202897926fe268402954c79d465272a62c1f10f320f2417f51df8b56477aa61c1a3176d066e0d1819aa983240c4b854bf8be21aa4a5ec46304621a52986c7790b32162498684070c22127a9a0c561268152ee36e949ca9730df45ba51a58a4a46948b145338a5e14ca3d9c63f0aca25543d985312381066e0cd8adaa96f1c549844693863e1a4aa16c3b3285952d6539830914ed4cfe044933ea9671e6c93854b18f320efc98454af9bea52b6368922ca957050c8a8c08922a152a62d78e84a94f1dbc3ae85f0886b15942d483f10a2e1e9421a54a587e242e2a51c8c90cdd52862fe888e97c31b7c26246938c821eaa235c7dd17c20d7c349846a88f7134c23d453392aa14caa4fd0db08f23c6a70bc63f1c2d4c861e19320a2fb0fac8be509783e2425a969c88d11091ece4aa923d0f66) (q (ReplayFast.packedGroup 6 0x4f42906c56b2419487e912921ea39b20d48e6562d8b7247c24cfc6c5133d12d626d86c5096958ae01392f12b554f5631f9236a2fb114c227840122f94e5620b84d70d8a4e549ea562981c64caa957c75d255d589e0c4859d0a5510fe21f87c2abbf049c29453498e921e141849348a9ff1e64a7f49ad824e577a306c9ad081618343df52b181120d6a2c0c5812265499e07192669343052c3c892b090f326849aa434990f20d22988d3111e6558960d68a42ac47468417e51418b724502ab3c7332acd05060a08160ac431e3c32987c4859f0b3c9d64b5d8fa62d742ba561f8bce1e6c14982faac3b16dc2b5876324ed3e5e0188f968d2b1b4c34a52eb8f1a15bc97587c4ac37479c736531f8f1a3f4498f882aac331e349ad93de921f0fc4487520da7a21d8c2db8fbb2419585e9d293ad100d39be1d08e6e8af716dc3e8857a8e17182438586b6ab0b0a7cac2561580b2337406888931179584e2fc842b0dee0fdca818646ac231a0c38886b8a4a7123c929560f891e031aae4c61f040e0164ae4560d82a600b403b53e38c3e4f8ab05c61d0c962574b04c74d04f94f8e32593e319b9581e3798621095e034c36588f51129581602580c707260e7406184990fae3b62adcc055006217fc216887701da56e2b01c56d1d655806392886cabff050c8ea53e584124f92afec03f261557ee3a6896511165014326831500ed4f9630f8431006217fcaa5827d0d424f92afcc72504dd45ee01d917aaac303ecab055f780ae187c10481eca7cf080c30f805927cd57d61118447054546de10c91b6920b241435255f39216222c03b55f18b8621aa004c719001157be30f95c89b33010c6cc55ed808a4c4aaf5c7bf130d533623a80f3152d1ffe3ff94cc973b19344688076930f261c05c80bd17392aa651a87451495261e55480bf149117664c3822b0bb157a61679354abcf2e840d78cf8a57715bc95d55e5834e2d42963ce110b3a4b1a8b4c7910ae648448b487c0abc71e6417f44b5896a34f262ac847108231528e6c7430f064732957c7d3255d57862db850b233a1d8c9e88805009e227498952a186aa4a82aefc76b2a45577633695d688f716c405d847aabb716740c34c778b6e167a53dca7b18ed47ae8f5817e96c3020c0af4a7b94f62d82371c6e325cd57663ab87671d4549762b7925cabaf15bc22954858c32521221fc553087e0582aeac1c703860bda7cbc5f91f2d574e0b787dd078a0d7aae8c5d303d9573e07893f6ab9b151c29d854f0a821894111843f0ce5572eae58fb304123aaaae5c1c9041e3aaaae4c1eb27c61922729cf711ca610c47b74e7ba0d210c473d55c788623ff2722c0311c8957161e29206ab8716d41fe849eab830f3407188310b321674264854f031d47e63a491f8a3af16ac3a191d6a8bb1754a2e87c295932b2441c8abaab7f2a3441c8a94ab7b20e452655bb8f2215cc90887c10c1654d2665c089229d332609e811d1a852696664884b10aa332a19ac0ad0d120cd411a491384e60c1c147908091cf071c0e2836291ab143c14945339226484a297c13f030d0bc63e6874506fe0c6c139878505e215e4a1389a5134614bc46a42f18f0a0d0c178853311cd56e6485888b00e556de2189176943b170c50e55b5828225baad9c2031f1d534e2ed94d2a52351e49484b958c0a2e52ad8c4950d751d3e33986710f221d3a8efd1df225e439437790e6a3bf43a487886fd21ed24763a191a9123a477aad7d0ad1fea07fc81955ad827a0a5292bc08924ad56ae0b68186ab53004c14a55a7ab4e1e9c3d190f2ab4f44043d290f4a3cf082c1028fb09eff40ac0ff8fea91ff3dfc47f91e6ab4b0aec7e642a5854a421a154c2a9053e0ad47e742a99faa0aa484055a3843e467a99dc6ad267515fe2b9857eab4300b42fb84310a2a0fe4a81864c9ba704fc6e9499f924630cc4cf853110292a2e0a182fa9487290c545559f9a7e49e4020813291a7234c899559d918e4e6a03dc27300f62392acdd2610e22269aaccc7cd06f2059c1a152038ae6480aacbc0e3031d56560f495938b3a3842ac8c9330be1557eaaf953c94bb1e4452e535b918a1f646a44ab78f0a4d6a521cab7035e290a474c7cd04e60dcc47444b5896a2522ac7c37f2b1b0c0c1f1558b828201fc8a746d18da22392ab1d0fb2a833fd4a94c23b20c5507e8e589a6a83b1abc2f854198c121efaa07c14b0311424e267939b2a8225224a1c3e512850e563ee87d107293f463c6882e9f8f143428785930b2a503a3a9c6030ea5342ea948cc1198e20dc6624d018c1a104243bc473085a0fda3a9c51522f621dc3a944f58de612bc27a4cd1996234044238d0a98b717943394c5999a2558cab28855107a331a626cc5b189a216462c4f8fa83e07422a5c54b15193e2e0618f7d8142061a77dcc9909b232ba15cc2b914ab504ca0e42b985720afe52a94188573504459542a38032004404742a185460ae415f82bb05423e3a15eca3516a2068459342a39df60a8c7f982ab1f9d0a8e15182bd1fa13bee7be8f81054a3e0a15fc2b91f160aa47d242b9857e0ae4153909295973bec41f884b15953bee55f88351579022e00c801101153b3e7e38efb049208fc76755898b8e2a32ac3c03f22ad561639681beab07181415f803903a156062fd81d0aac30b8cab0557f83fe0742abec14b096e) (ReplayFast.packedGroup 6 0x174c6dc8d011b0a05440bb81149a0301041689554801736fc6808d85252236e4171800b2b094a462878511068e0b0c1494d0182a205dc28a811a8ba7143c2888347058a0a4a206c1bf04f6371c01e88b1111207fc6808d3284f709ec6a8840d048636fa206c8b1111209ec6a885d31166251c00081ff0a1610349488d33279e110c9498dcd25f2123430f8dd51b9e1e9432486ef04ba3742948c03503fe340602b95ce8ba701140278d331b0a015c0789454881b09ec6a8803503fe37242068045009e34cc6c2805701e65152206cdc91aa222cc4a388b11112164c28585850ba6373430f8d01084e4bd42064d018c96193437687010dfa1bdc3d28dd71b9e37446ea87fb0c2233b22e9c50b279e3404699842700ae581a13dc8b3128e22c444481ff0a16012c2e98dc904f637349e78d011a66109c017805724f7055403b45d38096142c929848f1b9a51cc206861f1baa109c3d2864c84f7142c36b8dcf0096187c37e864b0c92109c3d292f91ba906fe2cb8545037e55fc01480351aa24c2c0c382b8837f078c28585430a8a17cc30386010c0a17ec6e38dcf1baa373436b8d51048636fc38c88030d764ab43859291091a0b146e887b91b920bf46dc8dd705c61be453d400183c6142c2a1854505fe370c17280010c0e180430285fb1b8e373c6ea8dcd0dae35441218dbf0e32200c53d86bb0e164a442468dd10f72372437c8dd68003000445d88e1116e22ac2a1854503c60bfc13c8dc305ca07fc28585112afe00a401c8d8507ae0cac0a7812c8003150c2a281e305fe09e46e182e503fe142c0df887f1152000493d81ed1b9a172cabf803d005e371c9e78d32800307fc285800100ae55fcac08d330c0e37349e78dc684f30a5c14d952b1b7106fe6e182e503fe464413c8dbf1b860b940ff85d304f636e40df800b8016079a13dc61f1b9a370c1a68dd105ca150c2a281e305fe07fc2878511038e0a5414882c3058a0e446c28dd50e16560c6e788b1232a079c285805900ae35bc69993cf2996371c6a8847911d509e66e182e50a8615140f182ff03fe165c2ca850f0a220d94156835f052a36e419c827904f6002cae854cb807e1434288809f2995368eb2e8da3047e3652b2ec245046e373ab2dcd8902a634e2a2ac201005e0acc0a994552afd13d607684f4925703a449544f588e613d2b2cc62127fa595ea7486caabcf558444155a5895e4ff445e889301a519ae216847514c619ac54b54cdabce32b2843c4791c353e9630892ac9c3311dc70f4cd989de13cc66c4cd38f3e334c1a9883f106a3312674cce910a6337a47fc42d29990d4e6698847108220ec68f42a991fe0d4c70c8f81056a3e92152c2a50552421a7c1c14305f90a9615295a486a723fc70c82ad05623e0a1a8c35306a15956015960781e601d2495c0592c0d13d643b842d22ea24ac27a5607812e581ab29cf211fe2091c87b565190d621a43dc880cac9f03fc096564da37e2c2454681a5170146fe8df957115b606dc5124ead820e26123a9c4311d590fe621883f889771c5c25d403b80761d4aacdc85f2b350bc642682f0aa9700c4aa54079806201e2aaec8552ab94c964319324a69f21549a754238056508a1f5c5b307d54836431920c8d2b1f6c34a550980fa5422a5bd415296d21de2ff8876956f0c2455b492f8b4624ba86bc51121ad543e303964ca4a3082c928470b8d061c2a722c0671c8925ae2da896a88d7161c235548389d6520a8e3c84d238d435e2a290d6a84f2134a13542d8b72543a1d5c3ab2859593601e83faac971e3c31493dea5c707e417f47df8fbe4b8ab24c15300ed4e0e02586d709364e0c9894fe39fca3f743d08fe2ac87072c72f8fdd04123eba58dd649036606945db4a2d945a2ae458d81a5176528b6b218a2d035a2b72b21c1b32c85592655e81a9149510262da8408ac8f421417690b2ac8b076c0ec85dd002208d2482c5ff120a0feab21cab90352291aa1ac57115c302140ad4acd8c023e3a0ced1b10655066e5668e3b03360672566cae116562b340da8b3095c32b84a1a55c18dd25702942c6e9027e0f3407195c1031e153494256418fa2217c416563f8ae64b62b1ec55711ed448e88f91210dde448a991c5b7264555e6abc9170a5874b0cabcc551238923ee47d939898c71e344308c628bc31e3463143eb870a55e21f4c57107d20fac225844d01121782af1c14b2bc64b1c134818caafb1f3c1d789ae92f325e417c9336943b06ac52149198ae2287209bc137123116063e685bd08b216024f2c9e52c79492e1e5957c8fdf1fbc498924aaa7718fca9d4ecf82960632497c557125d35e66bc8eceab4b421cb1f95a5055158fe84382b105515056a0a963d939e280c0d689dea82b50544f2c9e52c7706ac4ea563986160f8ab1bc1b7148550560d79414ac6b04fc6e255df8f1a2184049508384e60e8484153238fae4c8aaabc76b280514962b68524a64717140b79322a80715b4aef42218442555a6c0c1f104dd1b3e7698ef104763c3a366c58b1b01174636685d10d9d34860d68a9499a7334c6958d2099a7500c6694eb38b6e3acab19cf130f4e3ce2669ccd31096331ab03c67b2c0d0b3602682cd03b1494615a8b94a2f717dc218917aa29f453c2b89250ac6301340ee562f824e104a952c83525121d0c9525225824e478a906d20d07d2))))) (q (q (q (ReplayFast.packedGroup 6 0x6b451745d58b3a16242b585d50f8a188c45a4afb8fa22c6a568c013011d06560ca8ad115e3167462e4195832a4d0a568c19515f62b440d78af095f706540da95e495ab17d433d864928ae1b221bfc29d1f4d069e30c9180832b0654a0881950fba16740d38b71036a317456a41a78fba1f642ce8e11051e065458c837f0fa20e5c0d381b5079a39bc9198ad2834f1f743ec859d1c220a3c0ca8b190fa20e5c5898b5e832b065457d81a6832b1f740d7819515f62f720d3c1a70b3a1f740d78b0318bb0f349194b95972a40b257dcb1906fe1f443ee83970fb2167415c8e11051e069c0d783cd1cde48cc57d4c4f8ada4692615c5b302ce47ac8d44bf38b3a48ca5b2c7dd0fb215cc0a186bf28fe057258ccb6516321f440d7819517f52f9ea6b86ba96332d9458c87d10fba06bc6464b1996ca06bc3ee87d90b3a384414787d116320e5c5f3827318f12f9e2ce8e110fa231e41d083cd21152d963ee87d116320e5c3ec8b7517ce0a3c5b2830315e52f9eac987d129862cca312c7d90fb616542e181430ae64844975961913da18948b44b9d836e292a5cac20f1f612c661b394b8962f0e141b68b4c91ab144446a4a5d87762972589c30306da2bce139908095df0f0497947ff8ffe421c7134ae395c638aa574cd8f1c6e145470f4ae39c6e1e946f748cd8fd638c243fc32d10fb238445d47ff88ea38622e9c46d11d50d1ea81864a83db151429b816083c7142c2a0853708a2114c24792dc8263058409840018ba634cc0008d950b2e16542a2853703c6383c6c281ed059e51dc9d68dbf1aa20b240be83611b76057c0a98ad506d22b5a0f6c5d31a6600046ca81e31c1e361401681fd042a087c6d68dbb1b9a015c30f83471b8e10c4b2488830e9a07b416f82e3071e36e21a3c057000236547078d85005a142c4768c35084e0a5c16496492bce36e20f1c5d30002365428585410a8614dc6ea834703c607f410a821f1b5a36ec6e687c30bee1e943ff92dd11da186c22988cd091a123c6df8dcf049235423ffcdcd0c3e34cc02b80011b2a150429b8dc708a200c4218864d12ba25943a6888903da01dc18382e3189e0b1c6dc41e3800236540268dd51a6615042a1853722de07746e38dbb0c1e37343e184510f4a08440f143479b76174c6998d85005a00046ca850b0a8a14dc0a9815f068e07f410a821f1b5a373402b861f0bee1e94ad08dc711da109c5ce43478ba634cc0a980011b2a07042ca85930a1615042a1916f1b8e14545748205042236b46e6860f04ae18a412c940d068e37442648b19162e1b1458945d39b7600046ca821d0b2e16542a185850a6e174ca428dd51b322f5ca1782cd0c2a0b1c6e687c31b7e20346e783610f4a1fac6478369199d174e6c28dbb00023654021821d0a16150c29b8d99285e45bc30c8dcd1b8e37543e185150f4a30ac1038dad27ba37b22e7c04510f914362fd82030c3e192a1a9c8b1232a23aa1a3c7190e263f1a000c0011b750b4666983531a56330a13dc5c7181907c6218954a837f0a8c0614151a5020ae2057c155068d002e22493b68003002c6df80011b5a09546e183d10b2e16541af854504ae063c6b785410b2609642648dd10a8650342878511015e0a540f88183178e2f9c5f8820d10261b146e68dd70e422faa057cdc307a2150c2a28db905f60ce41708c5c801700046d685970b2a150c2a281bf001602bc16180471b724c2ca0682551b860bec1b1818f05c20e8ca1840af801600046d68d8527ba054470a8d330b2e151412b82551ade061c6e180eb0306289a005c0af1a66082c6a88035037e002c0008dad04ae35bc02a809704f60b160aa942284f706e44418885115607445ca85cf1baa21bc16282d11b7203ec6c240af837e00046d681c30b2e16542c9850d0a1614442a185450b0a14dc02f827b041a373412b93cf043602bc6e394ff04aa009c6e1818f05f60104162827f1b0a375428a85d323761c6430487c1236e1ffc22484a08ba7371c6a885930a1616146e784a708f2322467883b117e509ee0008dad042e017c0e185970b261434288827b0082009c12b80ae881b1e94aba427b9aa236149ee817727c1078e2188c1c837f09ec6c2815104f64f740008dad03c634cc13d8d850016142c57782171c2a2b8c6a8820d1b9a4f3c6e38515037e37520f1c27b1b0a002c0008dad0a8a14dc033820b02a6057c57181e3043237542a185371b9a1f0c3d28af283c7002c13d8d8502a6082c01c80011b5a078c6e7913b1162222412b8d6f00aa0d1e075807084f7142c09785450a6e1444099804102c1002e14b82ad05660ad46df8d851baa09e40058d5084f3011caaa400b8016078e4018fa4837f182c95688030017091c6e7400183c600040058297055a0a6c13c90d71b7e0d1c6dc400b83fe142c0df88b11112002c30386010c0a17ec6e38dcf1baa373436b93cf1aa234cc01a805701e201d4038842702a614846c2400b837e22c4444800103fe143c288827b1b8e00f40058d51081a0b7c1718db9038e0a541a38dbf10fe532c69980570ba6055407b80771b92109c2188dcd0e46597424a850690ff07fc0df827b1b8e00f46b78f8f1ba2097400045d383fe4fda206c1bf11521d3400081ff04ba46443108dd0801706fc13d8dc7007a22bc44d88a910fe1d3400081ff081a090c6df800b1baa) (ReplayFast.packedGroup 6 0x14fc0c64c5786fa0e1462b52f989ce1c12975c99d01be009a6a8c6b11aa14a3668788411a25287650e84b0a4531f4443644b1a45232e218ac3c526dd04de2de8785062a18fc26b91c1082e264c09b89230961159e2b3806b25194a763ca82fa99e333c44d94f918c823e4294dc03f08a14a4e2728004a5233184281526b8b32166c1ae52698992161c2cc88088efb1efc3c5877c9be3115c52d46258c4a37c291ac0e303190a668568fa705320adc8b99100a4535894b1b8b7e9a2b4d9c978818c997f490459a4cbb9a2a32fc41f8cbaa417259c6a4c1391a9147ae354941ca3a316e48ddc76524ed469630786190f850ba641982e918b134564238cbe99df1e344184cbf997e216468a4b9799de58945cb4c438dba48a25a9c14327f502360468b531fda092476e4b53848a091c78e408d9e6e402412190ee803b005400e85730ade023258bd1a5162e2d4c1b58c42a357080c80f51a5987e312c1bc8b4ea2d33b247d082411f11458674f8ff5041e43d2845cf2521f6421e120906298ab2ee441d8bb6989b55d4843908a9893313462a8c47107e3122572c2411d1d0c668b0831906062b928b0cc01060e2b9a86bcceb1971313e60a883918191b3e627904d0d9e08e47ef508b9822303441f8c14a10f21644208c30a107321c63f883f19053e463c28bf886ff142c9bf92a885333e4414c837e9f2342541578f90a0a31ab435893d12332013c93593129fa74d2c9aa88069f8f015c30f93649f4b14ec29e86309f331f5c1b04f8b81463a9c9c8880a9f0b179c329877a9cb3028c8e84e31807a38663038f8e9bdb16dc3e9875b1011375ea0a8538826b1d9409a4c778a1631da012c015004a04ca6eac5732c4222b4a9084249aef044c2d68d772429374697881489b9f15b443c447d89c60fc423e4dcd807e57f47c54dc98ac2172243cc5b7186a21e47594dc78286057c29e82fa9b874c6c6dd94ec9b7f1ac406343739f320dcc7c24c2589d230926ddc01f0026030a6dcc619263536b602181d89b4b15cc8d54d958bb64a6a6c2c7852ab935be37287972a65354639d920a9a672224a114d2b824e0562397c7d90e5e20c2590c84f1641234e41b88d2898f1f2c6d284c683bf0134a3f85df03bd34062ed85e526f5234e472837911a523a61cf88e899e3474cacc4cdb9686068c59d4735851e554c39a842499af1d0c4974cd39cb22f8a5efcbdf02b1324e1d4953e99130c0c8414c7985360a7c80b4c5d966e0c945b14afd861a458457e4c4f8d9e09041238fbc97f7414482987a120952bf6191830b15f92fce2db948e97c715bc3c6886124d12f760a583c725e5228e451920897b715cc91a4b95aae206a4b264aeb8bfe00dc1fb430d861a2b9c8b08aea861b0c34600831518210c36186916118052d96418871510552c6e40983d918d92c1e30a8d99091a2c1a58cc29702652c1e476916f043e114a57fc239047a366a57dc5db28a52bce1048a4e95e353545f14aed9926335c4238cda94b716e42524a4f8056525a517c56b08212766144873893af183c10f86728ce3183c10f8670922716e425048c5a82a4dd4375434b80ae09f4219802d069506564278194916b4e3c09748279d2239dc19f8e82903f1f643ed8ea326f52076154947f0549175686c85d5212918963ec87db1a8a4dea2eac33f20c50dce7f2829d1fa50656273959d226506260d68a4e8273175409c4145972a39b209cc145032a167409c8a2f15e904e60a28139032a16740cd81a91c2231920a2c373104e1f743ec82df051e18943c687d1072e04e445a8379032a1f6c2ce87c90b12244c40e881f118a09cc1bc935d106606a4b1e89d913ae2b7c58381890ad6153c0a2938f0f721d9c84085f1060a18c40fa8ae692271f743ec82df051e04e445a837306f21f441cb882704e618943c68195212a066c48981a9109e024c585491386f223165798b08904f04e40ca88268c4b04e40ca85d50c4a209e57681a9188d189631285d50fa21f741cb8139116a0dcc1bc81950b3a209c1398af321020c2458648278336384457a81a918c91afe008929c8bab2bc415c437382721f740ca8c7f0352065c0ca87dd0b3a2f6c62e8afe8273244c45a81950fba16745b48b4f15ae17545c28373103e1afc5ab813914b51afe0ca83730c4a207c48986bf15ad18963ee87d90b3a0a3c70882b886e706545a788b50baa2e143a287dd16d20dcc4898ad70fa20e5c3ec85890c4a51fc6278b810ef24d8a312c19512262b5c5a787dd16d21f4445a85d50c4a09cc5ab83c90d7d18965a78b8516d20dcc1cb909510962e022eac19512262b5c4ef89dd0fb215cc57d85d5104e2e0c46292ec8bab1e343ec87d10fba170c14795bb0baa1892413cafb032a2d3c45a87dd16d20dcc4898ad70fa20e5c58d88270d7e2c6258dcafb032a244c56b8b4f116a1f745b4837313be27743e883970c4a2c665ab8273212a2c0e4278b8095f706544898ad7169e22d43ee8b690fa20e5c2ce881f15f61f743ec8b65051d2bee35f8b5726ba296e9198b2a9227296c45a87dd032a2da41b987d1072e053c3ec859d033638444898b5695e70c1c5794a5b832a2d3a517ce110335231e46387ec916b22d43e88195170d22d651783cd145e2fcc45a4a2f945e296c3e881931579296e3e88bfa945f065c3e881ad14b522d657d87d1163a)) (q (ReplayFast.packedGroup 6 0x15b42db93eb22c50c0697d897505f604e429594bb060228740d58a7514ce2ae418d86410f550c061e6813f0f320c04a0a89690ada207a4bcc975061e1e144e8813f12f2290c68a92330b160e9a66ac1eb29d21b22010c02119a9315e05c8c56a74f031c2da93a685e329d41788a78a8231e64a084d339a6622c2a61c857109a346a178ca8105e22af2644c28d191152fe57b83f115f125ee31f897aa97b088c96c54b98ab61d0c9a2515d90ae53dc8ae9638a96b0c3c92487aca91f47ac24f51f98b5a044c8fc497b8d8a1c1c4bd892318664e52040c081275125e62d5897880f71f3c03d446b8b3611aa538ca71296911a6a0a8468a8b31f84a5e4f858bb63e125a9c79116a504d64318134a7130f2caf144f5806213d21fcc5f907f1473614e9388a27f1bdc89f4d238ab64732685cd231a15494e104954c83bf0b1c0ef4aeb88f22baa43bc03110ed10262b684088db3012c92942fb8f3e0bea369d2e70da61b64a11d415115902d601580b4a557537c9554979909a25e29f3c2092c1501ee1d7807a88d7164c2355389840a5582996c09b2c294a9e2fd93e696bb2d74403522590c64cb28f9c0672b950bc61d082f0a3b73e7c0bb8f1c8a73455429c94bea39f15343ca92a6a34f12bcb2c519d802a1892538c30f063629c28cbc13f244938461e6876282430f3436e938902424e3a142c28524fd35263ee83c3073a0d723efc7df1a2135162ce8bdc86930d24b114975835e06ac4ba4b1384b64caa4fcc143078e34524bec6b109fa1194ae1497585f62aea232c46508260ff427e811f2aed15eea0a959a8253217c2bd4121825204849784881879a27e240fc7d10b6e2fcc8f991628ec7207c8e742fb91020bec8df82b90356290c3b381af035647f44be89d114ea2754540876302c625d453c4969a7d64a023b1c1ab035e27544e8897d106620eca118763233a16dc8d393eb12d125f6aef8abe8e0721843c687030ed61d5c6a28d4891030bec0d591bf14860ae42e28881278635b44bacd3f024a047ca2e488191021d9c0d781ab14f22ae453a884502c647f454048818b8a142c2b981af035622043c893c31ada34fc93c8125023e25d455f802702da3842440c13f0ece06bc0d58abf14f229d46a185d725fe18b45409423072e2c4a3dec1392a611d9e2b9876b024e26b4aab815924be5162381c56b0ece197c3de4409824a10222bec703110225f42be91969a272064688cea32a6533ae6898ceb10763442828c4f123b525a682889691009517609f8791078e52e417f5179a2f23a8a738c56b0ed6049c7389556a8b3103c3e14e71935a39c2a0ed1552b214fae08f812525e124ce3c7919922aa24ca99fc7910ad65172291d19d0ec616dc28585c502de1f5c99f8805076e41442914d1399d6344a9aec051089d4d36b239022a5f31a7497c533f8b8a05bc3eb95e0a5ff15ac3b192228ce74534339513d876e1ada2decc33250d13362de92fe85f706bc17d84cca10315c499f4bdb90c62f6a17dc2fb0571317e3eb88630eca2f6c91883912436197c403858b0d4e516439ad41523310e168cc93ea85f750748df838503560bea1f5c3f11e110df61d483a518bd0bee8fe83eb10c604fc2b985c506fa1e441e38da51a2e0bec17f917311aa0d24071913c86fb06bc39a934d14f229d41be83030726420262bc0bf15490fae2b98765027e06bc6648d43024627544e8949724ed0e1662b94ed07d606bc0d58abd157e2a041d2838514e94bae09f85c5133a4baca47802687d75484a7691bf035e508c2e294c3035620ec3e5935d027e16b45408167074a350c0838a7911ca26cc45091d3126205fc1a2824107d5530ea6181231a7d54ae2cb818eaa4306bc62b9430a9db47f48df54d7a1ca3fac101902a92d3218c2ce87d3030e25a429f85510f79535624280c695171e4454554cb820e350a980c5b9260150760d5941d035e2ae2a0ec1ab2839530e09f8791278635b4a61541d98ae5074422885b157d50768df8c57283a532c0d7851305722a0453a8abf02c629e4620d59f02d6503a1bec36b06fa3102a65d41d29960dac0d78a80a99746fca0e857318ae06bc6648abf05722a044ea89d1027e4b641d28d430246345497883c7030e29e40b686d1004e01f453354c3878e0bec17f8281297307dc9d454978b164bc40c3548fa68656d2a39c35b199201f4b155453ab56009a52ec14314b94a0e9418708a86306ac55f541da83a46faa11c1ab035e2af2a0fc0e31ba550768fe82b88da31b44b1c540f878e503a347c89301a10e1641d83850b5a1d2c3479330a68b4d1428d4d298c1246da691cd231a52214c41d8d1c899b06ac55d44b3882e133449184b2a8230f2c5b2540d8fa2050ca7f53fb8b721f44777880b10121aaca48941e98af315c0d581af15752d860918b60a7c34b0c38a957893df08643cc83cb13dd4f761e68dd1a6ce50546e853ad879a5704071855103194a7e3cc83cb245145c694f9170a45320bc9148830a71f20bc41685512af54a7e1e28551253d4dee30e96129d4750547515365a3024b9262bc1af172a4d9415c928f079a315c2eb839726f606ac8449367150229e41468e6ea6f704e409f94fea6eb420480f82ed213d4d965ca82b9027e58d40d58d4313a2048c9b1c3cd1a294d761b5838519194d0e2cb8186a63740b437d902ea627) (q (ReplayFast.packedGroup 6 0x31c79290fb18fa1c8c943844122a54ec606392b39e4a4acc87d4887910e01ca66cd3c927311c3e38792d488931c8c2248506952f2a5c2748cd8a7271bbc9ff537f9e4a184c21388d19fea3a7c11c961120c643fc3448251230a00247b686ed21ea45842fd861d2a9e2344325536b8c2a36629abc09725c703a450952cda5323a7c1f7842721da113c9608719043e568c30186bb00c61d9488052c181e611d48bb4aa784ae3db254ec42b07ed2a5e55384e71539284e21584750bf245da363c6ed1d3e2a5c87687230e2e43fc36384ab0a0125b62fa84792b6d1b1e87a8e9f18fa4b0433d861d0bea00ac23c84312a4e284c4809195128625144b689650d8e1a9432586470f061694108873d26812a5e0798477259a2a5a967c20521594b3621692c1a1c610bc959c2471fe94a6604c80971cde418a943c50721da03cc23b8aa7954e13b454b527f8c264b3a921c47708ea43ecaf690e2a40f1c6487a51f981ce3db28e7c0f5147d37b66f68f24a2cb095c8194acf94662b3c0358b3ca2a7438c23c80f1147d35be10e821f1add424617c94269cdf09447b64e63994a32e41f88c989bdb03c474f4b77879a1b749c74b67a9e62e225aacded16ce2ddc1d48b549bdb2da45c483af16ad2c162c58589079a2c126b7d56b21e92c16966882a95cf28a4582806d15cd35269d88ff49a8b08e47924d1b84b240ca68ad2e704ba481a678ca55166131f65cc8a45018e02f47924c418b5e1fc2603c2592b5d1eae3d58d1b0d4233da5f9c5f52bdd2aae05c80bf15551f8e2ef85ed0d6d1a4634887e2932f303c4cb8a7a950323941d78cf0940731f46418743190925ee87d8807048e25ea4cccf051faa08e482249799e0a24de7ea8247214d229e128928090f34a6406147ab8d3e1a8c6794745a9b644f235fc6bf0f8d0e764bc839c8c5f36b40ec804d02b114b63cd92e28a3b072c125439d8572147406381af194a02fc6238b0913320e743a28cb90a5a330c8fe83930c5e3c94a68948110c63c7c3508cc08e8b0e740d78b090a3a15b443c91fd0c5f031c0d78ca5017e311c1c98ed51e0a0a6c15982b51e063b248d08a80873b147406381af194a02fc662839d0d463c94a258f1e8a3b0ae40d78b09133214740d78c4719722a3405c852d198647f463f816700f63104632452d822616b40d78783242a155449b8c65114e23c40bf816718fd14760d78b09081215b428e8879027e280c4ff8a8d180e02e429693d12a6e18bc29183931e4918be0d78a8d017204fc50189ff10c63e4c3178f1b091a34541278d788a5b06bc584856d0a3a16e44cc874523fa14b23a2c1af151a02e42b68409027e301c2dc886b25661ac464c9507195e13645f9862fa3fa0e4a296c1af151a02e46238a0313fe31fc1c9816700f63c943d58c648a3b0ae44cc81af198a1f2c2d98c47140627fc584813f0e8a32e408993310c5e1d2ca5c852d0ab2268c4d58cc3193230cc49a9287102a14741cf86c107de13dc65786c5198213f4333844f010a34523a2c1af161210242b6813f073a311c4cc8a8d01721d14433886912d607846038ed50396315e1368c0c980f17149d3930b2bb52fce3928f1a8e8b06bc54680b90b6a10242b6850b027e17141ce8cc5188e280c4ff8f25274e030c985859d0146063c831839f0e8a330c4b581e11fea072c11d8c0d21f644f41db919925ed2bbe7f7829b21212a6e07f93a294eb06bc53a4a81835e031c7918a75817202fc54349d59fe23c8411c905e933306bc663497b9c1e3fd24bcc14f2c99241e4838a5f00de2a12483c06b00d2301a3cac7950516241a4bacded051e425227dc4fb239e519a473c4f112f522060b18a76903f1f3447b47b1878e04fc6a083a713f118be3a585b30c5d16f629685bd13451d163a284c78b66131a2aac30923f10e06025849e86d71e1418787b085f71cec3a191fb14390bc609c852a835f0ae40d7897505e22e541b5838105f60c94473963b060304fc1e391530a7a2d84aea8301103d0bee1b583c707025754180813f2c761fec2aa82fb22a515561c0897510820dac44083c72baa04fc3fd81ab117227e4a1a8a8114ce155454d87cf074a191491b438192ea0e0418d9088903f1fec40f48e78356299a440c3c71ba6095c4cc438186d625d43c18841078e04fc4ba81ab21124a049b38d4113aa27448fc92f1074e290a1bec10724390dae8fe837d06d622021bec97506fa0c3c0d58a7886fb47f41be8975108206ac1c08a80910306ac540446b86360e069218df486030474140927e85e306bc17842fb8a7a2202178cb95027e50c40d582fb0fa20bc4a7f8a7885e325d417d92391572215c17891c31486156c1c0813f0f0a0c3c8fe8a81074248b48ae88f914ce25548e08ccb15350beea0a83cd027e0bec55e88e714f225e489a8a8085e30e044ba82f124722ae442b830112ea48e455c885714ea0c6c1e68a790f0a47e4521846b15020e4c9b58e6e85e325d453a831b02720e0417d839d157a14ac426874514f20bc43c2816f1a924d5c8fc87932582290c7318dbb22ca315c5528f230d464e4c78f48e7879a04fcb13488196c2207ea8993a88ff7048c4fc47ab8b8a36ec9d3937f1a891d6e0b78aee88d70f040b787dd11ce35bca0f94151ba61714285856d0b6e22049f587ab17e6167c3ad87fb283a11aa3d5d4151ba6) (ReplayFast.packedGroup 6 0xb04481822d11d60cdc2ea81df1f4d1a961a88ff508da0964819888721da1a94856488788da123c0f890e28d4b015c30f9253086625744af89650e9a240c44494051f2e583417190e31f4e42541638c3488ab03ec22a8f2521f61a6612990868a1b094c8314455a1f628647fa835184a654a21a3c0f727ed086e12c80fb806e11b487f86a504364dac74f80fb21ea0d448198209068e3c9494c802b03e2502487188b7091a223487680f301810d1e30e8e9f08da125424d90ed21c655ac37b85f9068e3e5a1a8c0fb21ea1a9410d936b1d3e00dc236821528ca45bc79290e32ad64a642fc917701ca2a9a07dc6a504364dac74f861521fe00dc2368a19043e3c940ee916f253200ac02690e31f4e0d44831867f08aa40cc02b80fb116e4b3ca0440fb837a0f94160890312b608b447580fb066e4404438909488ab086c3528615043e07740268fa726d63a7c50c8f2500564a6438c803708da095c8db8f6d084e015407390ad0182054c443888e86a3086c3528615043e07740088a191e4a467c38c936b1d3e00dc2368251049a4cbc2408f6d206616e490d80e72ade109c85682050d31086e35290ff006e3fd410d90f506a240cc22a8f6d04a2418c11c8f25092a126c44890ed21c6465437b842b12ca143222acff5043643d41a8903304061a9487f803708da4ff445b888d120622447929299006a1152448c5fb08da125424d90ed21c600f454e4351a1fe086c87a8ff50bf61a9401b846d049a418c11c8f25092a126c87690e3007a10ac1fb8901128a44fc553421b9fea1a9487f803708da1c64304821b20660d4483182391e4a125424d90ed21c61d3c74f95cd04461dfcad795fd1eda12bc5a0474f8c0e00f41008057085a55249fa4351806e1a947fa821b20661c6487f846d0d1209448968f6d06a23c9494c803501ce030444785fd2b5e4ff21a8c0370b721a941288f6d21fe382c706849509163a9c876950b1bb20d4425790d903062cba10dc6090e3243fc2368e0b1c1a095c10c8629236e3db4213824d20c608e404d8f25092a126c87690e3095e00f430383f71202224439e8e9f2b9a086c70a81430e9d1cf602a80ed01a51a9687f803721f6284c39e9063048208ec7928ff500922864a4481c1043a367c5eb8d9921ea45bc2ed85f30d4a23444abcc7d2065234687d90ff21ea1bbc02f82571c2a023c0fd8f6d04aa13dc9088143215a254cad3922b17f91a9687183e521f643fc87a86ef100e4404236895720661a9402c88d092af017c70a808f03f64844a01922b18511cf687d846d1bda0874a178d99049a45bc87a85f30c3240cc871825122020f947b6805918fa1a960dd86ef0c3a19ec9fa95ef116e255c4a0873d0d4937b687d8ff5048e561c7924a13a1fe43ec01b846d1d3e37b4509906304823c9450c90f50bea1bbc8fc9287087947e650c90f522de123c10a90ed2066473e21993e694273a7c87d867b006e11b41269033239e43d42fa86ef041210f48fc8f25005609447b680e5012e284a8e7c24d206600dc2368a191e4a00ac1288f6d01ca025c060888f0bfa4b3c9fe4ded9d3e3fd46f691cf206547e6247915321da469c7b651cfa1fe080487d823b20c6091c792802f0c0209447b691659f1e028c85682b30f8e3e9a8a9c04b261537b687d8ded1fe910f674f843d21c537b611d824d20c531f610390ac952f10ac9534a13a7fa528406048d1abfa3db234cc02b012e553c96980c089774784250443daad63e5ca819392806f00dc25d936b006e031c79292991fea10f4876869911a243d411c906304a23db407492e321c6184cb0890ff22b612bc52048d19fea00dc0638f250e3218248c293ae8d3300dc25d80c71e4a31f4af6924321c62e2c276842b240e2e6a21ecff5006e12ec0638f2518fa132c38f85070a0610f435d8699148e28fc11c906304a246143088e05148634f44a78981282e1b0493446999fea031c792823920c609448fc44bb806e3a7c46880c71e4a1a6487680f30976109c96690e322de087c10a90f515e640ca4f0d2dd239230d234cc0370e3e234430a96110a061ae43438c610d32109c35d8afb128643d40638f251d3e2784579916493c3031c6f649438fca087c4eb95a30ce207748b78427052e1e7c3b2804d21c6440401d8fa691a33a7c01b8c7d1fea250c87680c71e4a4a6446890f513c2109c9bf90e30c0e4b02468ce9f128643b40638f2501e600dc94c84331426438c30988d093c31c6454b49439d3e3fd401b80c71e4a1a64213823911a2418c308860904a244048b08f6d2a9e2214455925121591a6601b871f0a0d12ee21790e308ea10b45c54037818e43ec792803721da11dc8e74037818e3c9487d84bb089243d42fa91531fea087402193d921c600dc23c89e1147e4ec42138aeb232a09044b28d9920c618641269101100e40cc5cf861f0d3e1a64323873d12854ec6047805b23f1454e06386c79e4a091c87d44bba762031c7928e9f21f61b1c21384bb1eda039451f847921c6110487a92870bea03940158a33042a40cc3508fc689773a7c8a990f509764a1e10890ac897712ec87f915321ea187487d85f50d8e109c9d88e9f018e3c949c9895d12be25943a6890311122bac871861b00a207840ee8215206642b402b94052c1a0b8c7d382c721291b1e0638f2521f61b1c28351539d3e)))) (q (q (ReplayFast.packedGroup 6 0x1c8ca0a941d1a0a53c44438b13109a1984813930b04b64672589cb130efe153499c4d058e46507406382d122ee313459a85b9035e166424f804b2616030c9958d0d2bea3414a1384af01da2a22a76c25904aa3f4267dd64b0f8a15bc0484b2199fa33cc41c8cfa88eb39dc74c82411c85112667491e70892103c23a8f7e963f09bc10c825929d12c765908b1d106e2c7aa74d3f7263d5346b2d8de2a63f43bc37890f08ccb505432d8665263e09749b253f78dea1bec87b515f807e457a875c1ff214d3dfe7bf90a29a3f171c55c4a219f123e0411d8fa094374114853823b1fa92696a688e94909326944248cc310a2347a424c85710912836506885110b6286a506c9ff109e283250aca15140a211c51042b5856a43aa8f3d1e72c36407a8f3d3f70402479c7ea53f79cc207fc7434d05a0623fc41008e9a99c3338487386fb21c9338637f870121dd287e50f8a1510a62812659ccb321d21bc48734cb38df21bfc87b4ca18f7e0b4264ac83b1fa22342426c887192a13bc26c8cb31a0a21346574c9599c2325426e8c9898533284614502781de343222acc4f297250c42188f97232a2594325864f0c3a11520d3c1c1034d33a681393f7214a07fc7f64ce199d221644268ce0a9a33fac100902aa0bf3fc411d905ea9873a5472180e91c9d52ee0028e991256390aa0fc7a72b914c766279207283e4c742188e98a83f4f94a0f8e60a97348ac86f54a1a1de416c1208f1ca4a7527c86e84331d2511d692990df24a611d2a4fc42b085a3a5aa38d471240a510410184771fdd51c687784771e39519e934944101d2512e7b282031e8d510676a82031e3950c62fa85fb1fdd313e99790ee985f43947f5820f1d2920ee6178c4f10a620ec61854279cc23a64a0fc23b1ced4fde9fb9026a83b486c8735417a82e3fb473082111fa9505ea0b820b041a3a5aa0bd0a5041e3a1aa02c0eb01de00129ffd0551fce08ec86953f7840e080c7ea4ded81ce03c47274ac9a5a62b246f6902ea59b494c87392cd1e3d11d623a8f1ea7b3437c78c824120ad2b269698ac9041243bc23c8f1ca793406c81782411dcd4ec682292e39e0a090485341a78f1a4b943df92b70c62069a0a2d2e302894ebe7b38ec1048e3d1a9bfcfe721a64df61238f16a5834b048174d0198aa095468081faa40f481c817532f9fda08ec82d52e3a5c6080c1048e60a63b43dc8778fef1d3240bc2fd93e69a1b30ec7b34ca19942343441d8ce298773d1c11d8f52985f30bc61d884718254b8e7f68e97040240b2969d0dd1d2608248145027a05a3ec4106901e9a4b434481382091d2133ae69283f119d54b3623a90dea5833b9c1238fb0a50f439c7f582471e3549a677380e91e9d494ea4f847708e63c62921d02b1cda03b47a7522b9fd208ec82b521ba0b208ec7f552079f6208ec80d51f988624a9a8dbc847173125b604b80e512d9467e30f86489a1b32846704cb39a1a32cc4298d0296932cec5a18847169145dea208bc3a2ee21644238bc2a2ef2ed44208bb8a1af2e0c5c088431711421e5a38b3b10b22d0a581cb03170d38365de8b8310a62eca6f6c4791dcd2d065a08ded10b221345db4a1793b6285a4d2c85b134921264248cc49a4b30a41f890d699f3235c0c74c07981a06845e3488fab7e2a4a443c88f110d288e1ab87370529285e5038a23108e285a4abc95719f234644298d24828f051c17e4bfd980e2ff26f6cbb510a62f02468c8d1181a2344609884b182133563108cd49adf16e49be4cff948a56f45254ac5809201442534ac3958a2b0c41c8ab899f32164a614cf78a8616544144cab805601d262ac3c928e130de29d853d185b18c498e4c299942326254eca9d178b315442988471789301e6038cf9107633da603c853108e33fa5feccab195a20e46524b41970a2e044258b8695972efc5d9883917792b267218e9908f23a4a563cacb15922b1a597c8ad23322af63e2853b0c612a9e04780910ae656d254ecb81170e20e45c44a13a152429c80f8f59214619ec8d34957934a33024a1cac31572212c56048d18d4a30b44298c369123381c6fb85151b11223e4468ac710b22af2446c84d10a62aea443ca931522212c54646a5909a216461745d58b8e330222ac7a72151086e30e8621205904563109657281103ee0e29155272103060a98114806f03ec22a87110d06086c9b586151d3e1adc35290f5006e082468d403781f61154388821b0c2a1a0c35b86a521ea4dac74f803708da17547929299005609648198057110e123487680f3086603049698074910f00dc23680fb08aa086c9b58e9f0e22185434186b70d4a43d42ea8f252532438cab585f901e245da352c623128517569b58e9f08da126c50c946521c643d410a8d6f0bf200c47cb9033215a24048ca890b00ae187cafd421b81f6301c7fa845501f600dc10d8e9f0baa418c6a2825920663fd4afe8f6d0d4a43d430f88912a8e3372352c22305d51a6612993ae84373fd422a8037043640cc34c90ed0baa418c6a28057005e11b424d90e30c0e10b41fb890b111603dc03a46999fea115401b84951e4a4ebc2eac25301f5115601b80fb21f6115487a83510d323c921a8c35104b2255a1a8c3511fea094c831867d08da1a9474f82592066187c10e916f21c6522488082592066094c83195fd04ba3db404d8cdd116e) (ReplayFast.packedGroup 6 0x181c159957f11521d3412f940921ed02be0ce8f670126088c74c821f1fde00bc85381fd015e094c051915721ee1f1c02593fd1f42437c45b82b30c0e22acabf40af8baa1bb40ce8f670126088c74c8057043e3fbc01790a703fa10f487b93fd117a222405745d5833a3d9c04990a704463a6413682e887c30f8478d80e51ec50f8607980ed1d810ba607583e1151d0676049821f033a35e417486f104a6594a174c26d043e35e412882231a3230c20cec093043e067437882e904a2097c82f42e98126087c111819d0de20ba434d86a104da07f42ea81c504a6028c65994151fe242a436c94d5005e031c3e390e109263e8c0a982b3227622c48ca83f711d6109c87e85050c1613243139305243a03ec9b2880b16391756049821f0446067437882e904da07f450d905f087b008412e93ff07b210f43cf8d4d18b21afc99a876285d3509c1298e9a833b024c13680211b760674985809f008e005c5ef8a2c833b175436c809304da088c10f81fd12de06741298a1b1b76031c010825d27fe0f64172843d140e265c53d879f2aca0ba44ab93fb22e6201a0cec09303fa087c11185d50db225bc50980a322ae1f1c0148057049e28840ce8a63159a3d7a0cecff121aa3e8c1ec82e502a60acc0ce4acd94c63e6c7f382b3159928868548a63213d284e049826d043e34340758c3092df398474394271d26393c3008253014600f474d87c71f1e0acc72b45d58126088c10f81fd12de015c2ea930b0096011c1288a1b283a52e4510842d10ee4f5cb0645d5812607f410f822304da25bc2ea8253283a34340768d1e8bab024c0fe821f044609b44b78a1318fa015c0fe85d521d2298c12790ce8bab0f842ea4c7da83a343461cc0ed1863291c0d78a8e92df3a54a1382531d3619ec8d382511c9d017602e896e94d717d4a0f4a69a84a30e442588351861298e33d881319a91eee0d68a8e8f6f1edc3dd9259154d19ae66281bf835a2a4a049c66b18fa06fc0498a628cd729a463e8093037e3c9487d82471fea33f43354a6998fa024c0df8a6b14c737b479290fb006e45bc05c80bf14d2298c34f8a5b240229b2655c057195537b604981bf256529ae04990fb037e3c9463e82471fea00dc535866b285e00dc85695a7290a37b2335c6ed1e4a40cc87d80371d3e00ac33590f50bea45bc05c956b1f8d19ae79287231efe43b402880f321c6128c3354a6b817229aa7bfc60f03b931f60499033259e3a7c63e80932b5d31f6a178c7d21e937b60bb8fa69a3337b476080eb1c8534160d68d1899fb3664a1793c8964318646cc4acb959602fc5904ca189921412581d4411dcd2bb607b8e4295bb15ac2b788ec901f16244074ac98f1a4b9412e882a94b7162496549a5830e066a428c1af15b91b4e67e8ca7108e33ca23bc1590335103e581885110b62eda049c26f0126103c127825104a64e3c15c440f881e024c0df8a9d035e223c05c824f04a63c8478b8813297511262c592fc881f024c0e281bf100e103c30c916f2c2e36640ee87650022005c6508449049e1892224cc4d22ee06bc99c92cd0e462b22207c8070126071420784490da62c4c84344499a0a103e04981bf0892103c127964088931c4c38b94d714b651c42e381ab954a2e640d58ca4881f06fc20789a5035e11dc3938a5b0cce11247bf8aed150e13bc65249a588ee296c2248ba1236e2dea207c1bf081e11de3918ce8881f45dc0d7872714b64ce4966840f134a4814a8182011fde11dc76a55039d3211dc7214a5b966a166452d54f3827e063aa5dc1ad198d4f2630c87bea67332b4652883f19513eee7dd8ee71cda40ac079931d95222a5441f8a8c9f77476c1048e4302ee395a049c1bf1af20ae40498b1b0dba48e41e68c94963720ec6268501900e1d94b0b4093837e35e40e082b9282a4f247dd825b04be038c049804326ce4bc2049cd7903820ae4a0a916f27924f6458d931d1886024c70885890b3214f42a6860f094e11442808726a63b0b4454e81af111e02e478f8e4327ca01b4a50866718512c6e9dc8d792792201cb0b923905920bdc9d8820505ca2c6c74d4fbb9af23eeca178d990c321b6a7ddc2b916ee35e48b793d91f762a740d7888f01723c7c7218ec127ca03b4a5087231e353eee0e088072c2e18643ae8dd72762081c10294a11d36393c39194ba9cdf33040d78bb2943f4f7415c4a0d941a287a607c3cd057121265a481af181e30344218c148d7f21244ab41bf837e09ba21ec05705ca079c45d88e1065a0ccc14b814f02a61afc51041bf837e3eec819825321fe43ec05180c722da030c2368ff5009600fc30090e31d3e080421e90f50e4643b427a8e6ea33b093c64a4fbb837e028c06380c3007e45b41298ca1049e479c64a4ca1966a2ffc9c841bf837e3284819916f21c6286487a90fb018e45b4236835103e21c9c74f84fd054532860df804928ee4c2c50c86db900e32845bb82b8837f558c0df87170db61b7412f80c700425054686941d197e2a740d780ef111d32fe65f8b350b72177c7dd8599291d409e2e3964c9a0b2d24589c1af181a06b452f41bf837e558a426c23b1fe906fe01080c7037e1c8c42694150ca6197c333935b197e50746dd8a9d107630a40d7888f00da13bc26c942713fe32bc01f95fd08d106fe06386ed0e4e13f424794b9263a00fc0df484d818e)) (q (ReplayFast.packedGroup 6 0x16433f85fb2bde210466a43e18dda12bc1f08c27265647fc61084e518350f86257884710b213bc2e8897312c217f432793fd20590d464e38a6710a6211c536857b14dd0ba63768c0d14be06448158feb20b2439402c85fb2bde20fc874867f19a9064627484dd18124ca4605409380461c7c38c94d705d212bc0c881af0126519c2e38a448127008c38c871f29ae03bc0a2803f29ae0ba425785c713a2024c55742e9a06243c41018ff08323008c38c871f29ae0644a3395888323008c38c871f29ae051401f80ef13962a24049c469265645fa011c023049a024a068c19101a1008e0498023042a0ba2011c2e9004642b48318037035e43ec1208f25143251dc3df95a70c4d0bd60d68a9085d3008cab141df832e2faa011c093049a008a0bbc3e12985008e049825902ee417487b867f06a253a401180931af208548b793d921de0ba478f809904aa4ee446e897312e245d4160822d066e0cec17a887103be20bc40390f922d2174c5654351804635e417480930c5219c44eb856f02ee095c7b3860f1e3e0854a1781dd0a0253b474c800f009a0394a1d916924aa0d4458e8153214d0ba6049825902ee417487b867f0126008c6bc845521de3c7c04c825504ae0ae417493b91ece060474c88dd00aa0394347897688ab3c7c12b87231ece439c0748723042a45bc96684a314ea28fa0bbc09304b2024c0118d79042a05dc1374351958653b44a1417782ee008c0498d79042a528417486570572095c5bb8b1b04221752174c2150386017c0218d9f1b32176c2ee861905d21efc68082d082ef50540118d790c1e024c12b8215038645bca1782550ec6195c1378723259a128c1f08aa5155a211c5434095841a429a011c09304b2024c0118095018e11b458f826f1862095c0fe8219042a085c7b38e9901da1154b0790e68047024c12c80950046024c0bb821522da027c36d4177a1de031c236872721ee583c27e94b920ba19fc136825522be4ffc4268e988047031c04981c30c52095c3918713282a3d9c0bb802321ce3a640768350812b024c12c8094912b498c35f4095812a2254a7480d4912b0254a7480930e4e22540fe8215042e031cb07942708da115244ac09304ae02543938093018e583c23684fd04aa457c36d932f20be52e49ff94270cf621367cb94c111b91b6ea3b86da8e7b003c4774351910e4d6c13dc88f035e33fa04aca19012608640e1944f24361bfc12c941502ee509c04a8351035e09ea1a8d08716924d6c5a24177a82a086431481c322be031c13786670cc209543b18d6f05a1025650c809304ae30ec10c944f24361bfc82f84af012a3efc04d873d112a23d42e8881304aa4ffa04aca190416286a049c09506a23c94426809313b6281c87d90ad006e06bc34f81771f4e383c4bd87bf2b4e333a503c037017209b461849db812a4acc1a8c095109a43ec0498351043a00fc8ab954086a343d42fa903303fa0894024930b1eda276c50386ef21fe0d440634a078c3e4f8c325906312ba094c3a693fd21fd276e74f956b0866583c876484d812a43ec049821f1fea21341238f24932f13b4546484d812a40cc0498997109a0944831484d8126025487d821f1099265e10f8ff504463a7c01790fb0c0207f47b6823b20c6094c8b290fe8c4f189c54846fb8cf63352345c0a322d9189e0d68cc2835306a45144023804632fa174c807294e3f4a057c39b0aa24f7a04ac095132e02bc98d80d4858b41649df8f1a812b025405786fb04a653a204ac0af058a0ba404980951af208744cb80af2942189c78f8e99214e1e9c51680f10d15189ea508627145a4b6c9ef8957958234145dd46fb932e0352345cac125b64f7a162c093012a35e410e80af03fa0b1434590ef20ba3c7c7b38e990c3e039452a932c8d171beca5042c5812602546bc821d132e30c41628f1f1ece039474c42c5812602546bc821d015e07f416280572942189c5f94095812a265c05780d505d3097ca7440d5986239bc0db81ad170502564cb80af012602547b381fd20ba43bc30f8cdd116e240c06a821d1d32031c2368f9721be583c6708c3921cd03560fe905d21de187c66e88bf128e22f444980592862255c67080d5084e19343cf8c590d7e1f444058493018d035682e809b0a0a12ac52a80d4812b265c0578093140e08741628057142608741628057018e11b402480c30142029404a81c103fa37ec6fe905b214a19f41748ce129d21a6cb07849304ba1a2c86e859f21a200c417281e7116e0b04481822d07ee0cdc8328427211e14146e187370dce07544ed42e985d23d92162ce970df60b12503c0af140e024a509c6fb0bea255e0fe95ef018e1e7cab289570fa24802503cc4f0bea1bec0fe8c3b143601643d395ee932f09b4049496f910e02e45a045d58baa3c1232bce43048239da313c7a7276617561209044858b3a5c7278a6b1d0d02be16282510126087c0579206858b175404980af058a3d3c80f82231cda40bc12990310de20ba22eac093015e0b140e28223043e1c8c32b8669282a490c44392c1197e031a162c21f240d067644482c4815f024c10f80af1af2067478f90a704463a64128821f275e039410f8d7904a6093cb29937f07b20b944098a7718aa2a5221ec0f721cd02be0498223033a3a6410f8fef005e429c0fe80af2616012c02390df1f42) (q (ReplayFast.packedGroup 6 0x4d5c850462b915a1efa0d9c4d309d232ba00bc01703661c44011457b835e4fba049c09313c50bae0d78a5e8367008c00b868305d606cc35f440f835e103c70642eb8046005c175857b282a1f44372825d10561e4c33840f58cca03d4576457b85d61f4400b80230dd21b9468a825f04a609742e3882b0af61e643c985d10c5635f4934899907b20b9463a8c648c5750542819139038e3b444cc82e113ee27ea311c1af10ae216c5da45c78d1e171c42a91088b8f2a3442b8aba8b33330c0d78bb48af71a0c0e08615118911564238bbe85d7005c12f82ea811f46fc04791a285d719a417580170b3215ec68586db0232097412980230d0617f43df96111002171c31181c126d611540bb86e70a09188e01185fd02321a0c2e8899907b23e4c6be85050dce115450a8a0f108627fa22acd0b142e11522bdc59905d615ec08c82231a311666175857b1a1619a400b86230046166434185fd044a4adcb08803f091612542e384c30dd618ac9ef88788c471b6c01186230d4b5054338466985d63162332cf1b01e23a5232dd0e51d2a195e21890da8b8f15bca7d85c70f89175673b82391cc1173e7738f1d1c8607c478c45c78f1e1baa2bdc2eb04dd0f6e82d82391fd90bae0118711002d069e04892650ade01842254093835e27fa00bc1a70046005c174861501250ba6a0a81c5049e4e72049c017034e024c136824f0321024e0118017034e071413782eb0af6024c8ce41b38bfa1ada0d3c017004650540d981a70d12071462c8d0b0bfa0ba208cc119220e2a344228abe84f74ce4a668841108e33d20d9c26d00461c7c00b825103664daca3293a502ee161c912827a836709b401181b30d62069c049883a836709b401180170d1206cc35e82510e3e069c2fe8a69028a535c72c9467158d0d4652f8a6f108e299a0d9c0230d5a069c00b8689038a50540d982e9965e1efa049c01704a2024c17441b384da31340a28e5907b62c0a0d3c1a70366008c00b860906a2196c13743519a161a240e286b90db6285c89c41b380461c6462c41a78e32008a047c1b32c9900763348667011d005e1a8801d0046069c00b4599a4624de2260c1af108a216c5dc43e1a44a4e920d3c6150b8633dc97392e50b12167489e8719282a069a00bc3e1002e09b4685401786a200741f0821f256e1efc011936b0c2a07040e4876526f23f4c61a801725762cbc35386ab0d0e141c2608a991cca3c6c872902b21d2436c0f886f5017a04621f0c01d00464dac1a881c904de0bac8b793a50e3e113c9128c2910764b4ca4f8e65086243921edc2d122ee1ac40d780bf26710d462cc801d07b60f8410f802326d618540e08c590d7e498c3e889a704b614f42a687930f2e50541a8913908ce278435292d7153205dc87290e90dea1a3a2ccc3db04dd0f86011801d26f20f6c0e0941518b21afc9fd80c687b709b4011801d07c21664011936b0e3e1c6430a81dd009a50540e0825b273a313469283db1f7645da2ccc023003a0f8438f936b02ee0704443857b0b0f4c7425cc1af22ed0f86136946486a3472c61640258db619c200ec657003a096c01281919fa22252012c01d04b6064432b80231a16316436d802513aa174440983511afa0f8435583db141e333450889ed0ba90d4637c8119199a34741a884ef09ba339c27b8cd0804b195c0c88c59003a008c04f8025092a140c2838d27018a12e4336804b2535009600e865703220094a0a809f18b2342c36d8023018e11b424d86b30d560084afe86710f8e4664318921d204e40ac86d800503e24392012d41518b2342c36d882f0045007632b80230da600742c380250b863454564878d0b1216642ce8685227a2f9c9e6853b0ade32822c3c00115fe355a08cd1071571009632b81910da6342c36d801d13aa008c2e38d7d0b9e046424186b30d5612349e88d0b282a089495b87bf09921d945978505142a009404486f523b646fc86b4119a5221a942c381188b9f342ca0a82230c12196c68c86a5220e274489c45c78b8e173c37c8ab8803b1b4ca0a81910cae008c4268d15141a199400e41198b320462426c65703221b4c68586db282a008c42686710f1e2af2426d415105f196c33846db8eaa2d72369c26b0cae303c62c46a58d721a1c94845cf81de173a347ca8f1582216455c4671804244e4063465784da064200ec78d044a17f43e2801d186d18a693089a68bfb1844a0c45d58dea174e7f68f1d0472416a2e8cfe720aa08e478b45cf81ea3b02280c495018d1156456929486a3216c1a84191832209ba1f0c50301c60ae21a8c4e90da506460c8825b00461bb438c871f07c232543588eb1189a1e7c22a83510a0243946be902b1fd617ecaf795fd00ae3a52280c6b10a0227cc610920d09ca134c60d8c270832575c2b785cf130514064238c2488ab303452f8c09182a13a4867881321d10f86011871f0e32096c0a294d72bfa0f840d78b030b8e03d452243e19606008c1f084551fa225ba22acb0301ea223a1f0cb030d6229d407a8a3a85d3512c7a7419184de008c37687190e3e0ba47a78f691e8e3d8c7b286210bf6080c0c881af06a22d0c423885909ba1744a2b8648832330340c88a5e85d3008c38f87190dda024c174835107c240c48788ff121d201642fd92a72bde13bc27286a50d6230821f0c6ed07c240ac7f5905921ca) (ReplayFast.packedGroup 6 0x4ec1f7800d022214622e3c4d509c22a24b148a86858704fc1e3928104ae0b0a28bc13f0ae61d946648d4324ee048ca4b4119835204fc0d685a7132e0e443f288f513965434618855702322a442e38a4f2a222a142e48949129a248c619895514ae2a549ee851723de20ea52bd297272a0e7c91a8a88949f04fc665826e823306a44cb81ad0fca54342ab8c31139e272c1c888f5027e169c94785730eca33246a18119152a058450b81230f9e019c1cf92f1145a2884ac58a84945b13b48dc8fb5129a1e04298923d257928a63e787831f6927ee0d78b9c8d231a442cf4997857227ec4cb4a21827e3324a294a17827e557a50acc65035e2d7a4cbd64d0572265c8fe8a16932f28540d78997036e28e250bd1bf142b06a48fe899711e9284e26e8ca2942304fc6e687c702b10b0e17b82ff0586497a507ca55141b2fa40d78b30940f095c4fb49fb827e44d41cc49f7abaa556c17f49f3973a2e1a428c851161527b60d781b713d306d4512447b8ae211ec4fc49e381c629024f0c1b7146d276e0db8c3093af06b452b49d1848205fa4e3cd2117110bee2da82fa932f0cdc1cc4983836e29224bdd4f913d125de2ab8c9692df1e3468887591a25250e0d689ca923707140548952921f330c17a8b848b03213c2c047ef835259321d6d4150759145e9c48a7685f31e143e6884b0b4a15845218743124e0be4a4987ef020e0c4c4d5815914be254449a80891a7a4fc428b48f596d21a0e0d6882e8353023c0d48a3a85e706b453b41e58f0a0c4c0f282f28b0316945e984db1b4d101e09384068aab16bc2c044b78d0612da203c5b5080d14363c2855489673174185830f168d11ee0a1812315c102ee1f885590176143423d80eb0966246a32bc8f5159e01b456c40c1906e195a016c02d018123d60a78069159d23be3c88f82906b2f040d78cce8ec72e9c0d78cb48b572fbc0d78b32875b0f243b142f98e8616ac99b82f926ed0e8e1d183ac898f20d426348dda5124b8463448c58f9e0d1244ac6e7271521e631f8b5890af4c540e845cb94660c942e5484d94ee20eea7b8a5e905f29f40d78a389057294c0d78a3090032a140d78a3c8e8b15948fa4329860a31aa188c14f06520c4463446f98bba4e02375c7cf29dd0eb61d583ad18d919c6285874487570eac338469989be2df2347c56527a919c67198bd48cb706bc5a546578d3a3102315c9b3126231022e5c3a5295d14362d4890e89cb1f2c3c19091238d0f862d59344868f0ca418640d39c822b9473a40d18b56524a03cca91193a1394654403796fa28ec2698b7a8047008c137402589ce2a1a011c0171d3e009401180f721d9008e00b8023006e140405c8f24804b009412b8017006e06bc819807921da034487f80d31fea087c87a86f7151d034e00b8e9f03fa40cc06890ff281222f4444807921da015c01b81af005e01d44cb8a8e81a3097c0124079802e3a7c011802504a2418c01b85011e4a01e487a8af32ad6123453a4079802e008c2808f25043e08e47fa4025802e3a7c01b81af1eda0094819821921ea034487f807921da1bdc21984af1936456c6584079802e0094819821921ea08547fa8e9f215a07f401b80230a02172c7929063017e055403c90e30c2612348c240d1802e346c012c01703fa034487a80171d3e034c8768433002e293c01280c71e49034e00b80d31ed9034600b8e9f1eda01540fe821f215a3fd401780d121da0f8487f93fd117a22241a343e1802e3db4286801701a243b474f821f1fea00bc011860900aa07f411c8f252c22126c871842d07c201d2068c017043e3fd401181fd1d3e14040688f250d3243fa314ca6123fe29922e5c017004614046a240d3804614047929299002e3a7c072820900ae008c13e8a4f117a109cab58893091a034c25584fe81a3005c01180370a023c9401580e52532015ca0488bd1112224c068807087c3008c44188850e9a240c0f585cb07ee11b4b08402588da10cc02b8017004609f40f888bd21c6222424d96551e49005e00b825700490d462748a608323494c32d41778bb619c202fc1af1789009600b81c30d1e0964a0a802500be085c68081771a160b440c886eb1c29064600b82590386009410b941500be34040bb8d0b00461c7c168936b049a1a3c6be86eb204d05de00b82590386009410b941500be3404011936b049a09540bb862918b21c7c358827b018e02f462c8f1b0ba2275426984e909ca204c1a891ff1a0d05de0118025002e085ca0a868f0c56005c012821704dd009600b8259282a09540e1802302ee0094136819107c20b44680939d0d5e1c321f0c02302ee009413694650e3e1a3c00b825504b2064464a8c2f29da0f8424d844f24a630a21f0c0c702ed0d4666f8ce3108232620c8c177004636fc012c02302ee005c12c941504aa06441378c591a1607d40124177802e096412682550d1e070c01186f90e3e09b40bb862929da0d44400916f089e0f844478c2924a62a8c32b8032900305dc2e98d7d0baa17444ea820f0866204c7a38aa1095e47fc55a46f9802e096412a81911a320462314c5870b8e221c36e94150c511bae02f92110ae658840fd46db8bfa4664684462b8d4e070c2fe862b233233ea369cceb18511a3e011871904de086400b46718bca1af2334cf5304723d1a2eac5d51c850fe601883f88ccb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18741f547af801a4f023a8c00d25bd12d600692028647003490f41e5908612d209dc13b03c90c4619183108e8f00341ce472d8bea4e4a383c00d24491b7e00693da8da3085c8af46c3a386373a340c00d16dd19860068ea08cab003499d4395801a0e5231dc00d23910b6e00682da85b3003416c42dd801a0b7216bc00d05ad0b5600682d4872700341c94397801a0e5a31ac49b24fd09e600682788c1b00345eb45f7801a21d21e7c00d079d16fe2a1893285330a5c14c4567801a5812291c00d1ae11196204846489f310244be4121a82a0482266c3a50da112ce9e1945c88bf08247e3445790c637521f5c6ef15a90f9e00694948723265c6f2434ba646148a1a2c4f10acd0bbe58392dc858708241a5427786f230aa114c05728a9084e0d784b2833f48fcacb417fa82a4bc208cc7e1262d027642792f8802f20cc00b400d801a02746788119132e48e41094119813a0034678819f132e00341c8809d16e22e045dc83a502322e6452280c7017a17dc0bf8a1504522ed45e18df5061e52b2114c09d132e00348e18bab02322e645c0845f10c62d0c114830b172218341f5417f858617da08cc997042604643e8817e8233084c4cb800d072202745b88b8106ca2ee41d285f702322ed45e18df513760ae447e82c307c60c3c50a4213857202744cb800d0bee470c5d5819f1aba2ed42ad8a451cde0e445b88b81012627941b29285079a2e8c26f8213142a0e848ae830f1686020428290b0833f265c006809d170239bc1c88b71012627941b28bb9074a2114522819f1662593409f8213142a239436889bb168623f41f1830f23de51cc5da4213813a00345c08a45033e2cc4b2689e5060209ba05dc6b10b724cac27c914122a649b204ec997013a1f4405d817f90be310c15c40bb801a02742fb80930572145c137409d8572265c0d7800d0bee470c65c85ad0a120274663839118fe18d463287cf02ce0d9409f817f194a02ec64c8571228e32bc266889f248a4e7a05dc00d132e06bc663863518ca02742fb817f194a2a3409f91c31972024c4f280bb195e1b7c071899d030e166c0b584c90a761084013812302b905fe4cb81af001a2a3405c813f238632e413b8cc30ab616b42848789072231fc1d787cf0b7e059c04989e506ca16e435882130ae213f46658c0d062605fc4ca89b324b6206c41986c10e4e18cc32a86610f5e49046a8417f827e228449e817f08ae041c2528dcd02b5084e0d78997001a58a46578a8d238632e413b8cc30ab614243c4839118fe0ebc3e7816706ca326462b84d90626484c322806d121a245c29a88e311820d0c177821284ef265c0d7800d238632e41c88c7f02ce024c4f2836517b615cc431925f23a208a40838ca51932228c9cf409d835e265c0068cc70c6a31943c4839118fe0ebc3e785bf02ce27f450083651cde17dc8e18cb90a1216b431d8cc318b2156c52a88e517d226cc4da89b7027e474c49e895513020d141a18681013a53dc13b8c0d19963264546863f11ce13c43d494830e0e0f9c3a386c28c7717dc15c8cc90ae6003404989e5027e4b640ae812325e2288403e826e8c6b0034b2682c3057117de006964c8bb30e7c7584081827e454408e812325e202022e5c13f0a7a15345b092f12a124ea22e3c7850aae142480882e71271145e8f793dc895b210c5f84119932e218c08c427589c22a12114c667246104664cb94150d6216e48e185730eca48c48dd920f0cce197c00a80210822296a088ca0510aa2822006c2b9132e0e443f28365052e00340d781b7045248e408c91c3027e26fc51c89bd1382270c5218a4d0586145c2ab85a1108e0e943e78a371492324c47289bb11fa58e45198ccb100204442708a412c5228fa088c8470f9e263c4dc8951136a25544d991d3074a157c1b587ad0c7618d49e5857902221cb41a14229801a06dc0d78119027e08a4a0a89bf26c647bc1374229823204fc00681b7035e265c1c8822904ea12b45248801199628e42e58a4c895b09d44cb8119238600340db81af072228e45218c31149a29242d083a5145109d608c813f132e470c00681b7035e0e443b28cc91a86048c13a88012b1626fc4e18455a5e2288213ac13f0ae605840338229035e157c51c8a43186229342d083a50f9e28b2114c1af10b6115208cc9ed001b265c1c8800d13be27745b481a91476470c5bf85570b42046491c82c30a2e2e248bb8b55170a1f3c3c189af09ba13a45be962916f504664cb800d0352470c5bf85a10aae04fc51d8391170613cc08c8b8510aa17244a4894d129e30cc4aa898104ea2de46658b3b29c253dc3608229253e2d5a13ac997001a06a48e18b7f0b42155c51d84f302322e1442a85c9129e26044a6923d129230cc4ee8391248e08a49ee93ad23de2df49098b3a84532da45c48b67252e038c9408b548233265c00681a923862dfc2d08557027e0e445b489dd13be4a3c2b987651992350c5c48161142e048c42187cf00ce0e7c9788a21145a562c5bc41118af2168446285d90ea100364cb85bb07221f941b285a7035a06a409f8119247223d44e589c9139a273ca868a9502ce14242ab87cf0a2e2a442c38783058629dc1d788e5135e26cc4da91d30ca224f44aa88c50686115c34085c7045209d413b8a85228e332c5448a5f212612b4917924f150e24ec31b85f7285a) (ReplayFast.packedGroup 6 0x5860b08a90833f155c01281250cce06a42b8813f035e1e4497687c31a2e2a5439d8a9306f2532c1f04125835e250c0d682f5024a067c0128337035e273c5398a7705060d260b18ab7152a2a4c1c9812885eb06b40d782f50352273c3d842f5824a067c01281ad050715840b381af14e6200452183711aee512440f811301622a1c5498e3d0b721ac4a8382f4824b067c0128125035a08860d78a73152229dc0b187bd152904960d681af0b8a06a41108283004a0cdc548961d0f2215b4285813f0b8a34fc93c8a17023e049425983cb25d60d2499f4283833e009414189ed035a06bc4bb8a7315222004521881f02262a4c4c294b7150d0a0e0d681af12ee067c01281a9027e29cc5488a43103e1e4454988631a7e49e497b84b2833f06bc4a181a9033e15b409381bf919e06a20cfc025037e10fc0cf81ad001a06bc4008a43150e0a0c1f8885f290e0dd48714283835e20045218a8719ae2a4a0cfc43f037e06bc4bb819f208606b42d381af10022a5453b8a8709c255f20cfc1ad035206bc012843f282a06fc4bb800d02ce04fc4008a43152a2a1c49785090f9e1cec3a19093078e14b45498a89050648ec0cf443f837e06b40d4813f035e2a444008a43150e3ab46a14397939e259c54841bf801a00940df8397087e53c40d682f9835206bc17c443f804a58a40d783970b4e25dc17a85c9129230cc0d689c6872f06a4a0a87fb004a50540d48159027e0f1c4fc940f0a5a3504141803f008a166c8f584a685eb545ca8d41bf804a06a409f81bf145a37144b341bf837e28b4a0a81a9027e350c091857325b233240d78977004a0cdc2e285a7142e0e7c0bf8a21030e01f42c5859b096610fc3c0878f27560bd4a4784cb26e6348217ac8ed0a420b5a0dfc1bf035108866b68a0a837f04fca0a83c72502281ca0740df82725042029c337035e0e5c4f2879f188a1de44339100804b06bc3dd81ad05ea088422a81bf0b4e15840d781a90f3e00942e4894b01be24c48f489491866272c4e38a930b6e014c9ee41bf88aa06fc17a85c7943a06b40d78a730a1a29da22ac22103524cf42d382f50ac206bc0d4879f0442115450e80250b9225344aa894b1262037c8f485c7035a273c4e589688b8f06a40d781ad14be2a4c43d869281bf06bc0df81ad14e5009627980250826102408f80de88ab06b411081bf05ea06a40d78a7302264d3c99e8a5e87d30e5c4368022844306fc17a85610f3e0cdc0d485a7035e54442e4894d08aa299431f85c7143a15b4320862d044216dc3d981ad14e1088619b839713ca21b41f4909500464c3c110908918f242b2320c1a90b8e287409f91e28b8f0bd42d38561035e54442e4894b0ca206fc90a908888ab4e2422a43e9866e0e5c4f2886d21e90bce41d929e837f06bc3dd81a90b8e04fc66581a907d2047409182f50f3e171c2b085a7035e06b406f81bf0b9221cc42641bf83520fa408e8123020e0bd43cf81bf238628742e3800d0ac2169c0d789cf1396297c32080df0b92252c4a7865113024d44527873b10d6245c5ee40df9396136c01282f31512037c8a443e9835204fc8ea85c685e7132c27984db004a0fa4544802701b245220dfc5c7035204fc66582f5035206bc1798107024e06fc50e42f38b8e0bd42b085a7035e295c5318a1d082600942e4894d12aa24eca7b82f292770cdc0d78c1312760654604402589e60092531c1a9035e144c0d682f9952629dc1bc82f894af06a4aff85c7835e1eec17a81a90b8e049c50e8107001a06bca8885a70ac217244a5865126a21cec5318a65130a253c4c0863f08aa1f440d781ad14ae2a1a532c1af14c9298e2e3810705ea06a40938a1d035e06fe48e81be8b8f06bc3dd82f514d2171c39d81ad0b4e06bc4008d8514ed171e53482f50352298c8e18a1d0b4e15840d795110b9225344aa894908aa003416e837511da06b44008a77079a4a1486685c7151129a617a879f08aa169c2b081af2a2217244a78981253e1b042328a65835a2a12531c5a705ea15840d795110b92252c49887bb035e06b45e98a9294af16e4974880c949f3abc94f44558b4e0bd42b081af2a2217244a48c33124606a409f81ad151e2a5452b880085eb06bc22a82f4945b06bc17a445588aa06a409f8dc50ae606bc0d689cb079a285a0b0d58b02c128a609f8dc50ae60f2c9e18a1688ab11544f68a09835228069e189fd8b8a35b42b983c7142d27b60d781ad211222064408a9493cb0cdc1b88b1693bf071c0e082d6938f2a544728a76896701042e29429154e016c9a14455835204fc6a18cc90ece06bc25989c713be562c0d681618ae604fc0b08d43008233244e789cb08a9277e2d381af2a2225dc2e489491866239417949c7835e271a259c573027e058402085c51ada12ca4e1c53d04be20c2346c13f0d1926f67258f1504223cea346c187278a1a3221fc50f0f1610fc55349af999258fc020817e933f1e3c938443f8ae61d643c5843e835306bc0d4499d872626561c3801692fb13b431f8bf8927706bc9f44939908632b2499c3752105245e2c5919a921b210c64348f5835e0e341ba8c8485070a0c94e48e79e2a1e9479f48c1ab4e42b2451c375002d227e0e982dc908b0e3400b483b8d82119240dc4d1133d1f8637b91ce88cb215492343ed87da119227cd41509f1133642284cc87d7)) (q (ReplayFast.packedGroup 6 0x50540a34ac3a82a4d921c2d41507091ec6a0a87b0860350541804ac1a82a3842381d4150e0514e6a0a8538957b50549f54abba82a4ea255cd41527f516fea0a85be956f50548f54457a82a115a55ad41525e51d6ea0a875a8c4b50543124aafa82a48ea556d415260104a6a0a8128954b50549054aa3a82a5762550d415294d235ea0a88d6896b505425a4a93a82a4aaa548d4152ab12a16a0a957694fb5054a634a79a82a5242539d415287d29b6a0a92be94d750548104a69a82a31420a4d41502911b8ea0a86e292cf50544b34a65a82a49023b4d4150ed1298ea0a91ca94af50548c04a51a82a45524a9d41512a5293ea0a91388be350542f84027a82a009a516c99f20c63bfc1218fca9417055485345ef8bc617ba105c24504163a3c0ff8e728417082c100902294134694b184a07940e402411b9074940f091411f8fc4940b081c7664995841a080c772431f863e08348d5431f9f62081c7ea431da50e265412282491db50c16182831f18d10ad61c4837b170d0ac612282491da50ab615682b51fd50ab615682b120090c6618c8305062e0c7457a49f98b561a8c4f6cbe5035e2cb24f3c2d10d8d27961c4837b182524a64948c99195e135c66047efa37e1fba4e6c6112a6915ee2bd89cc93bb277459d830516ad277618b8303166d273ea888f931519273666d8b2492e345143c6886c8fc315cc3e147638e223f8438c8fdd0e3e3f6c38e89cd139e3f5411e8ed3018e122c24d8fd90bf21d8cafe82571cbe1f847d747638cfe3f6c5f08f45013644fc25789710ec60b041bb822c939f1c6438e8997139b1ac40638ed3047a3f544018fe32bd5272e64c81af1721272610a945e938f3f241218efc933f267c11b8d44933f3fd411e8ee28d8f1b1c7fa8ee30492404a363c6c7048a090c79e4995a006090c79842b7932a0adc84282ab218d0ade4ca82b7053a42724cacfab1f1a0a7c7ca498d94f61a8434f8c7292fb33cc012819717e925ee29e854d08a2123422948ada82a13e44564819903225a6049896912ef00944ee4969903225ec04944e58b4a1584272446b874a11aa40cc093035e2062235c84106ce11aa4a1c58926e102a6a0a81c5015124fe9dd90f4927b005c86c493b988e06bc5a8492f84863f12496c7af064656a40ee491985ee29ea04eccd90139245e00b8f2487bf0f7c00b48d98ac23682467c78323b11bae1dd852d131916ee2ab85a10b750ec61d886eb24b5231e43186b11b65228e39d87eb2505227e2d29436888b1e14808443b887611142a9487b840e467a439d56310e6404c11f8fca90e708dc122907c909b2fac0cb8cc09077320c0d78b72903306dc4df47fb940a06bc4f347ed878e0ae23ded03d04023ad23ddcc4706e231fa3c7c38706de0dec5b446f38dde1bcc88f478197962f1a3bed1f31d56462c732439d804a0e723bcd177132a31223a3d47b24a91a4e11f8f428ce719cc75d82491e9519ce12282431d8919c623184a4896f170c33894db0b3a12dc35b4641827253fa31ec96b0ce518de2da96028b93554c8d7828e8b8f28fc0128aa48b7b28dc0128a78832b29240128aba818303042de81948b771a7446393988b4f0a9431682a88abb1df43e2414180fa0502293c41f2295142616e80ff05ad13ee27d854f0842254a27dd14b0992166c67c44f98ade267a259c78f0ade54ba250c3650e8d101629d840488e33a8c418446f8aca48da22ec85512f9116e00b90f488ab005c84a443fa076082488f43ed8bbe0a421f0c55d0a350e5e00b839c86930e2c1ce42f989b613cc52042f58b5e1fb2110c291054906fe3af881883531cec951419f82be058e00d8ad082c316e4a73413b82460564021804105b904960b18a508213048c44f40dfac5e037a058c44b0a9a49d2012c1ad004a06a48fe882e804b0094029c3370726228a012c1af128606b4012816100a602c419b81af139e29cc084834914ed04260d785c50352009409281610f3e014c05880df150e29cc4e7850b0ac215c409f94b302122a4c702955109f62a54544946f129a25a44aa94ab0a4e297c39d945a821306bc0588a7300a6142c0b08561024a06a42d391e91356254499e946f14be2a24926841912322a5206fc57109f213f42da83fd229a0fb4250930d274d02c602981250352049c2b881be80a706bc4a181610212171c0848161004a02c40299551035a059c2d385bb035e290c5398a95150e14241b88113242a35dc3e78e3d125a11c449f405381be014a058c161024a009427e96250276554435881ad0a12059c2d385bb035e29cc54a8371242a35dc3e7892d016237c449f413bac4a15840d681af1526207c5394109835a08840cf8161024a00940d481af14860bd45438161035e049401281a9027e332c52f9239035e29dc18987850a1227244e6856102ce169c2dd8a95138e1f3c1d789b3136a24f49b992370ca2255446c845b08ba11bc31e8637249e04ec28c873f0212538a17aca77001a158409f86b129e2271c4da89551996297c927873b247e0a0e0c3825b246508860d48125035e06b44e7847a833f06b40b081a9024a15c40d78a431526247408388b905f105860d68025035206bc4e58a9102c2290c5048a7704420e5ca86876b024e2a5416c8271150105860d78a91033e155c4e589cf024a00940d4816114e627b440f8cd31525) (q (ReplayFast.packedGroup 6 0x8fc73e487d80ae0554172832b10fa079a5ccc433173242d2502c6f7179d0be650282f909be2e8a63ac2c728fd31b62b588ce98d7286c6358253048a42a2635ca1b04a63f82634c42101c2130a502c2f9148910366f1840d1c0d265618f8995048608f461b82071f5926566108995140931769b58c3f02b1315e50390ee98a337bc1038db6989f08d42ee85ed1259312e800824522392fd62a285410a222fd2032c53b0a7e0192196c2e523620cb2592cb2527fd30ee7aa8c3b048a1a4a624d41d189208fc1228fc2989341c411b9002988b397411f8e688d271a4c7aa4c299e6208f483846698cd230a2621c0c7018612740508ed918831fd489e4c3f8c2a58c261cc20f1ce9281e5038ef9049241d2503c23f047a3cda4bcd04b214a08f411b8f0d28ca3f72497c0c705630ac44bc45d38ba624bc11e8a06986f3ef477882432089267e4cf9052985f2aac05e8a4a985b3b7c0ff8eea985741ec87b8237201d30a675e8ebb046e3b02503c2371db924de5038c4e91cf239c79c8f0d0f463cea473c8e70f4258ca046c08d126d309e7878f111d7e3c2472084f51e150236363808d0f4e0ac61588f0f04863f7a49bc6c7011a4ecc3d38936984b08fc7874c219de208dc76948c19182569c85287a12155304ea699498969f28d45a74be5849a2f8a497c92f1df119ce33993ae96c715ccb1043ed83b2076c00983ec96a308fc7d64b25964a08fc11b8ff8964b3f041229066963f455c586c03f008e056248fca35123d2c0e0128c46923f42245a7447da412247c23e4a35835e28d40db8b5095fb0f7400b470d8e1a499246cc6f71649233e40c8ae08b77213c2dd489f907e236204ec84f013920f642088ce907320e444f481d852e20722d3c2970b4d1a3e41e868e8de700345f246f186362d8a1aec031163d05360a68b02856b0e1c15a428b8de21bca016c29d005904661dd94df14a20d7408c828b0be127de0e387330be117662ec8b5493bf050c4fb45bf8a9216fa291c9df0a452ae60068ab88f5b18543078726868f1eb451b43118096030a186c34715fa0c441864657920e06bc32b431186222c32605cf05214603cc7434be597ca02b2604c1af071a0e1c6254bf98e3a35e21a4c29706912fde727823f1c992fd6032802695cf0b1ca4048759db245b2395c72b10ea4e9425144a5894a02b46bc4907920e2b9a50dca1b17ea3ef4122904c97eb08dc11f8fde8cc30eec3304bc39b4600046ff823b1b3523362ca8593178623346fd4befa2b6058c2344be996f62de451d954516750c9e0d7832697cb09fc935406d94762dec5bc8b3b00da4a4a440c88114752f8e733831f17c6082c10482111f5d2f8e1058e671cbe081c72d4bdfa1c643b479288ff1d3d2f767838e89216223fc8574bdb82060b625ecc02516752f4e33f809b04592f3e0188b249797378414e8d8e96c706bc1818b62978b34b4697859e978738b4715859e978314bc15c4bbf997632e25a5c16f07251c0e3818be28f1f1e3c5a5837506d22d3a5ddc7910fc12ece18d8309175f31940128b56951b2a340128a3a975b2d8415c4ba7998600945c245e18bc2342a5cec78d154654ca5a1c1b716852e66218842b1d1526460d9888e92af218431244e389c63262311c6231cde21644ab454b8922264213ac54b09d209d2547ca8f151a13ac7374a8f89d2139c5474b8f94c654ca4f6c025032e27b25c6d413288d2dd65ba8caf09be2a325bac4f309b62a2226bc929035e135a5b9ce6f287a329a5b3cb6705712dbe09f87ee96cf0e4c5b0d1fd0fdd2d760ac87ee969b412c86082411e192c9ea9682fc92e31c7438c92108fbf1c747f247998f3252c455187de8dc71b8c911493b92e24c220c4c00d031224ea15ecd09007e2a9a0c4c1890302065c00682bc954b1b745524189831200940068a35001a00940db8b4e831300345e78189164d18ae41c862b11c92d2e5a681af187d2d2663f81af16e12d1e5c3884f17052cbe89b950117010de61bc8bb717020db45b848f591ea2cba1bcc1af18fe0de466247bb874a0ea43dd8b70968b185467648038fae05bc7cc82c910110ef60b788031f320d7c1de93d2968305bc1e0928a8f7747dc50a44d78f762e8c26b8b908f7713b426d8b8c8d8b2ee43628ba2872f06bc01287bb072d2cde2dc916f03ba17dc4a18bd8908b06bc0128cc480bf017c54e8025108a3312599c7190e3a1efa598cc35093d2cbe5978b6906ee2e1a597c38306d22dd2596c0171c152c962fc842b0c3a541258fc5f90862117a0a3d173028d2c7619a826a909b21345728aff95fe2e0a58dc01721592c5e00b90629617165c2c8859d0142032c90c8158960f0eec5498b03877651d257ac73d018629a4051835e93af2bd457f89d717ed2bfe0128e6e95eb2e0c572c1af15ca291a0a0c13f16c205740a0811d02fe2bb6ad5802695cb06bc0db8bb295c31cd43e14a1d943a2eb45d7863f171d2b6674f8e81047a392a56ad0a70f4a43ba568ce0f0c3238040ac4acd85ee511416388b88ea328dc1398a38851b040c1aa875105192b2e00b90fa876305a41d846eba82a1baa06dd41501b513eea0a84fa82c350540b04ac9a82a4e5a346d4150d1911eea0a847a81035054040491ba82a246a510d4151441172ea0a85ca93ef50544fb4a17a82a285a36dd4150db503eea0a80fa828f) (ReplayFast.packedGroup 6 0x23b428785110a8615146f7813115d20b248b982911b7205f45938215059d05f66c78dff055e05f45a741318a161444087c04d058e04ca031c0631bde3784087818917960a7c7078e36821f018c6f08def0a1600ec4768e1f0b26161413c84a70a8615146ff85150002093417e8db705c6043c0be94eb16b1043e1268db71bde383c22682e304a6094471a8d7b0c4201640f788b718a6262412783391c25018e13c8063042a0934000851503120b3416782411941018e28585110a8a14dc087804d00c60b4c006813085a7018c08785430a8a0bf42c985850a1600ec4768279094e165c2ca833d06c2103470782e3101a0b4c1248df71c0e34e423c829f18de31cc61e84310a462332169c50b007623b46af8ca918e60fc46384063821e150c2a282fd0b261614285803b11da09e425385950a6e183410e9485101a50bc2068a0900c6113412487eb05a5043e13c810f0c1a087417786191c010a7659f8b7b06162d6a087c5930b0a142c01d88ed04f2129c9fc85430a8a0bf4285803b11da1b4400681892b460a746f48d551a6e361c6f584790862043c587429d94060c1c14e8ae31aa50a7614e82e31b052b8e285803b11da377469a8ddf08f210c45874a038a1600ec4768a0315c6043c14e94bf1bb92b8e285803b11da362c6c68d3108f210c46374a038a1600ec4768d5f1a96043ca5f46d1a7f2150c2a282fd0b2e16542c98585067a0d8420682e30da253441248d4b02a62f12368c50b007623b45698af9297e02fc6af440d9aaa09246f143619bb609246a9433d9b6209246a742798382165c2ca8049067a09e45eb8b6706c20934051930b17e909e613c8b20867b2864285803b11da150c29b8bb100022bdc13c8e0f0f860cf411f8de31bee37ec70387a50da2103469c843127ca307410a8db0881b00ec13c8de3143237ec36885430a6e383c3e1821d08191b4610882071a721b446d8433d8a8614dc50c87c30b2a16144068bb10002142c6f08ae31bfe38dc19e8c8f0706280a57bcbb100022864024850b007623b45eb93f91846387c6f78d8f1bc22ba47158d472bd210c40a98af7067a2c02611cb67047e2bda5ebd48905b22f5a5d8c04903820934051800704a217746cc8bf495ef2864285803b11da150c2a28de3112237dc6ed8dfb0c3252244e493f91a72534417e8db108620b8c57b4b218b2e16549da42ef8b0a142c01d88ed0467164c0f1c4a7194500ee0f1916f0075078e01d80510a16186c0e085410a6e0854177821f043a078c4c6850f0a82150c28a800104a2094c5fa8631046617c228ac5151bfe09046ab498d801a30d2226cd69049238da169cd691aa6358c6a782e30f4a31ea031c5430a6e1f0c6fb8e071bc637ec6ab8db108f21e941038c228077327401d82c705a6150429b852308a24dac29b8541193a00ec16982c70a46114410e85430f860034617844d00c609241208df71c0e378c6fd800108f21e941268c23040e36c2031cc9d00760b4c163852300c600346ff898d0a2a093400045238c1e148a4c6cc9d007637bc1638de11b6e0b8c2a1854505fa0b4c2a0853708a21f0c5718e2b043a3144601444d993a00ec16985950b0a00344068063058e30bc2a185451ad2355c6a98d551abe359428a87eb0002093417e8d4f05c62634639927508e631ec6b087a50e46358a01dc03b0a6e15042268451043e513a28ac23f047a359201dcb210076018e61780c6807730bc2858515172e14dc2a08cb108a2183c2268c9d001a1c8c01d8e211ad2381c23c8cb31c6d00ee28a8c9d001a14dc2a08cb1089a11443918c2f052e109c5d88ca3043e183c35d8cb30fca018c6c4803b1bed2ec610f8d4b1abe2ec435d87e500c600ee3cf803a9763142c2c28595101a35946568bb1035e32f228ac5370a8232c4228860f089a32746178723197e14546178c9d0a6e150465884510c1e1134391800d196a224265fc00d112235a465acca31967461411e800099634dac64e800d185e328a656c50b195a1fac4488b9682fb35946ff817d1b1d32b665484791c421fac6fb4ca99aae1fac6b44ca38b2a16144068ca3195222445748cad049235a2654c50b172e2ec45bf86a3070637fa651c5950b0a20342858ca3195a32a45cb4cad91222ba412485159a9614546af4ca98a1606bc05f8cbd071a355a651cd911ad205f47034ca19a9635a41558d52993b150429b8bd72b461142617cc2f09fa164c2a085850a6e32742538ca126d61142650c21f04dd327650c8c2f09fa150429b8451043a09ba617c5410a6e1134a17844a984314dc15c92d90fdd2f6e04f87c6973f308411e8c3694d32e7c7e0824314d12e7e2e8823d14d12e2e5c58239047a3e025c5cf8904863dea555c4e709e628fa534c5d11dea08dc76b49d5985e2aac5cf49c79b5236ac2cf48e79182239c121877b9fc61dec80b87a720151dee3d287a32019142664a850901fe0a9448f44e185aa1dea16dc2db171613bc51f42db89d2138451e417585b6275207ec10301fa0b62053ca69014e29ac5ed817485b7271c11e82371dc10a8616d82a1123d326e3cd951d0c6131b654682b896634d2c59845e58bca176c6364c97824e149264ac2dd0552247a642c7fd093a1aea57ac7d715e930866108f0499073fe4794824321a531f6219842d1e5931e62188f97006257ca5e7ceb51d2e)))) (q (q (ReplayFast.packedGroup 6 0x9b400781a1018e0aac38a87250e3a1c84158801322de093c128824d057204fc5d78dd3031e591491f876f071e38049a693750492309a155c00f05560bf415c82d3060b09446e942fd801e068458d8b2f0572031c91c8a8d004a45dc5bd80bd1e290b4e1e0938c8557031c136800f03420aac16996170caa07747008e8485a7267c5cf80168557003c13681a1049e094415582af0d4e1ab438c824d04a2093c129800f14e6068413682350022007c0ee82d310120bbc1e78aa1163a150c2a0863085df1de43c790ac85a71fdc51185a705ae247a166c71f0e46004c155c2b11016201c30c81dd0fae00449c841a1801e09b40d0891f0e0e0aac16682cf84da042e0858a5e859b09b400781a1123e1c1c15582cd0626243a166c26d001e068448f870705560ade53b8b57035a3192155c26d042506860d081d983b20c5c18d83031805068618c886308ae27743ea86a7070e48040638a75122d003e1368189001e0e4c0d082b883b30c1460883091801068647891fd063101ce5ea81a118c9003e0398189001a09b437682b90b8a2d2c007899707261f943eb83c126de094412b825f01ae0d8c06981cb1fc2365c7de87630cfe1b3c7ef930b2432159c06380292c863f6423695390b721c8448288050a26182c7c289f6801f0ae45a5826d001a568c9d285f70556003c128825b281e2d2c00683ed132e0e4c3eb8362801f00340ed85db03b2003c5a5927303f60adc127936f2c890ade13583c107250aae129801285471e0c2d0883f26810a3e77d84ef2a31043e6268c11182a2f1c1d88c0480e7043c15b82ab031201cc18b81cb2826003416686dd072a54c4a4e82a30f26265c42f92211fca0a3c42c8bd11f990a8e36e9533268e0e62087c2ab0546043a166c2ab021f06bc0db810f14990ade006826d0bee4e94ad1818900e60c5c009824f04a25914157d36f05710aaea098a0d05460aac0d88393035e47f456d42ab821e2afa151d23927c20e62039c26d00e604360868a6680e701cc12d82a3169648cc136810d053f06d40964073854601cc15183cd053d0a8e136857a853f09b4086810f14dd043608581af1685042e60380d397b2303205acfb72012082473440739696062a009c6cf169a02d400980d30c1a01cc778823f1e0901ce12082492089004e05a810b0d9e00c4218829f0026090457582492032242c8228215111606241668f8704ae3d44072805512da043403940139dca3bc410a823f1e0a00340c482cf059a076c0ec8f131d8e177c00982ab22f6095c780890104b23afc14991891e220cdc5e9429f816a4f94085c6cf021609041249047131a4112085c6cf1e123bc44c6823f25c502d6367904d1e1e06f411e90a7031218344c680d3216e10c42fc829f218e0b3c70781fd042a3e54811805704fa22dc05a890302160fe214fc23d214e263485b85f90312003439d829f059a076c0ec8f95056e177c009917b05260fb4480833705be1d348c495f72046095c12c8f5b17a6431214fc431047a429c0c481fd042a408c30f829f0c9a1d241fc960912010a7e218895f12ca240c4448f97017a32aa148cfed21ba43cc7cf83532b0509e6051824f105a45149c841ed9182078c11f8bfb20ee1e8c83c41e383c6518c86387a12181078e0f1912b0f4a449a0f1c7a70f4644920bec3892a29033e5308bc9019e30620b4c377147104b6512812d144e065c515412d94560094512412580b6009a058c1a3035e04c43f7882b024a28dc1d48cb7137623f4058958f146902c60589197148502c60d78a37196e26e44a889b30ca20ea42d280b114920c3c69140b1826234f42658557027e06bc4df85731a86332496c81070246146c28c873b07de02c40c38a210b36562c6348a3d27962902058c4cb035e26fc0988ac900b6290417c93cb01aa200400e80b0824b06bc4df88f114720db41d2812d23ca290c8eb8124825b06bc4df8a3509ca04964fe8a48821f078c0be8025147605f40f1802513d205f40928025021d049651d817d024a068c8fe882a824b07b4096818906ca04c44088169024a16f447283af137623f4ac6888082d307b4096817d03120d940988169032e01ec51b41258262049451841ed82fa1a0c51c412d905e07b40be812d282620ac0d7817d036a28045124233878e285a0f7d327107907b60f1817d004a0624546846b1491078e4158b8d02fb04c440884a1148904c663681af108e2912096ca8d1476043e0cb882a80c7018c4e981971381018e4e289d3004a2702000c03b0002018c10e82a322d9018e0f680010a161444a6c810f000300ec28588ed00c600042c98585094e2e5c09685070a16164c2c284a7172e04b42ca85430a6e1c5c392872310521f14098817d19764a345df417d9c7211e471141318a6e150c3e2850b1aaa35ac6b18cbb0f4e343a096c7ff1abe35942398d6080c74dac610400180c600049b593f90fdd043e9fc85970a8a012498589a480c70004026936b0a1614440f6812c8003142c2888063021e018c285803b11da164c2c28b6702fa0b240f18b670a1600ec476806302fa0b244488131047e0004051824d00920704128921917e905f65b380630b2a143c28885430a8a2354148817d00922c1a0bec5110a1e018c14888d516ce142c01d88ed0382165c2a2817d0c321baa0bec585046504c6031850b0076) (ReplayFast.packedGroup 6 0x4122143d05f1855089e13680130202247c113800f002e206418c8aa513ba0e7415c422786f60e2419489e4842718c43b4405d97862fe402e84f9276d076639387bf0eb2375a0cfc835071a2e12080c26d0202042e70081dd009a2d72080c10100c2004c007826d021635e41278251049a19cc0af818307ae067c5b7818c833f294c3c089f901ce30b20afcc8302be09241228ed682bf4df47f3410b818e0406030810b020202bc3f74157815a1a42057c0af04da517c3ac80211bae0ae40ab858b1615055e0078b1f178600844b3873d1b7615cc1e7801304da04fc02f85e910e61ed42a9815704b62f020abc13f04d62ad4afe8047243902be009800f015e35e40e2824f04a2255c3f782b900be53cc3638725089102be136916f1c02383c25187230e4a02ba080c10b00c2004c007826d061a055c5688013001e09b403c8d7902021b740e2824f0e5e20b441887750e4a298c2da867082af0c341e7945f0202055c1c8856d274d055e0ab830c820316243988775024e15b420985250dbe043c14a8101033d043e3ee835710ce0b44439410b80c2004c007826d10320c8c0858737125a14e43ee835702be219c168810f28be21ca0afc59d0b1220640b185bf0ca61794407894324ea4ad2085c26d06462064030800f02160764a2f815f192a1424129824d0146011c627802728b20a1c39a85f10ca6108a0ecc10b02c654c440c80610026003c13684a3089245bc64a85091af2013c129825108d207643908213082215ac2da87c30b7e1292109c26d0ade49d4467878b046224b20ecc31d0d8e1c9c57e888f0cce0a3a0b1c7230e4a1efa0afc26d06460f3c007945f192a2f0c0af8047019616d4b27415f808e2f0c1e780cb2616162c5e0410b80c2003c136830d0216043ca2f8c9502af048c166410f861a0c8c0878d78821709b41918013001e01b40858079021f380416381588217093c129881904da20c43c987970a7224b203cc86713cd01b6a2f80a30f8e3252030c01304da01b40e2824d0d12042c0ec830d123e0f3c0ab853b0a9e150403086bd02be043a030c15704da01b40e2824d0d12042c0ec891f061a093c38f87190e3a003c2ef86110c2618543578c950a120b5c3d78123144608bc10980c7150a2a4c473807900c21df4608415784da01b40e2824d0d12042c0ec891f079e0c34128824f0e3e1c4438c871d001e058c2ed85df0c22184c30a86af192a142416b87af0246288ca6e822f0426031c5428a930f3a239c03c93c5130e35840ab805c82c709b403681c5049a1a2408581d9123e0f3c18687110e32004c35e810f0c6214f42a8854302bf057c6ca822682bf049c20984090b6a057c0ee852502c60b541468a231139089e08785e700da1a2413681c5049a042c0ec891f061a094449681a19ba60ae2087c26d00da0714126868902161c4438e82e900261af416881d9123e0c3438c800f156e043c1918287000e084c0bb88f511ce56bc608410f80da071434480130d7a2adc287826d049a042c0ec891f079e27dc398875f021e519424e80cb05a9043e136806d038a0934344810b0e221c7417480130d7a0b440ec891f061a093c113871f001e084c0bb82d5023a048c0d088f52b5e30345ec810e83434784549926b2b164bd20bbc26d18b9042e38887190e3a2ccc2fe92b70e6a042c3188769123d01b638e871905a617f40d0806d0026003c13681770d521cd49ef87ee82ef1c7438c92b70bfa1c7c38881770d7a2b0c36a831319fa30fc057c0af0fdd0c4e6be8a2d15fa26445fe42d384da0c340d0871d0026003c1518c5d14590a8e007801705a24c8447a41a184da0a8c18680130e3a1c6403681a128ca031c24e849b192e0f9c02382cd8f8e4c2c0508bc0854709b4009871d0e3201b40d085fd018e1aa405d87ee8343247c18c81d90bfa15cc9ef810b0aba152434293a682170c640ec873527bd02ee2b9838480db1c6438e800f04da00840e081c30ba628b44ca8afd13e1004e40c800f04da068400993250eca218cb0b810b125e004c007932504da0684431810b0eca247c38f86a708ae1b6c58d809106f60e1c036401383420a8c00980bb018e1c74007826d059a0abe128824f055d0b3615593a505720b4c40140bb80261ab438f8719054602ec0d781a1001e09b406385d9059a45bc9b581dd089e00445ee848104b625e418283691e0a428c3328f58860b20ec59c864516d50b36155824f213e3c1c1218fd685572e7c4cc40138546031c0d082a305560b34007826d060a201c3908013049e591462780190022007c15c87ef027e246a182c1a105460aac13686191c020bf67078b5c859b003c06382cd071e2d0415c42cd801e201c39082b90fde0c1400942ab801e24ba151c1a1001e09b42dc86b10546042c39283131436093c12882ab059a0ae2177d09f216609147eb42cd84da003c15186b102161c941898a1b01462842155ca1b0146066c0c688d70096127c9b780ac82170a8c35885b917fe042c40342a38d6216e417e8725059902ee05d87ee821751dc7c58a1a817709b400781a1055602ec5ff8339021502ee15c86b10176003ca78826d01a62a345d383391636201c1778b2f0e76470c0128b8916fe2df426e82a286731ac4007826d0e4a1c8417e831314360934051921917c50c4e0248b3685fb0ac48b784a28557)) (q (ReplayFast.packedGroup 6 0x35c11a908b0e4a128c141858b0b3605acb0182d5031a2f8412a92d9015e010c1668a8502e206bc53a828f1e3505c614e86a313aa05c478c42d5850604fc2b98a90850704fc14140d782da035c0c3417b8c2a177443382d102f604fc8fe88f5059e422c127842904690b3e024916d26163df20bdc2d110ce0c340bd868b28c5076e0ed806884431424110891e859b40bc7b395c921dd084e7b28f4f17ee4f947b041db8d5e031a080d4f30d9a017a05dc235015653cc15c406d838a08c45c7406980da094412780692a7a0ae2036c06d00c2003c1368d7903b6040405d420b86d20e0c5418c8b09ba3232036c20b00d21c94166885f0e2a09b4a2f806100da003c01080c71b761cf4167821314c60ae41e6813f15762d940258942842736ec06385ed08c60a5434a80a322ae1f1c2048212859f51645c742cd841601b40098866854700fc025844f051e06bc1828369028a494c59e428f851e2a3213ac0c722ae02b41c0420b80da003c10582750543031c00b82d122ee12e45ff893284eb003c06394f10545084ea3c82a0841709b4a2f806100d2053c00786ed10e6094c128824d0146031c8ab921908da012c0ec87230416084c8099129207e446c890874f1d71089e105821320263ae48948f79207e446c89080ed085a12bc1008628842709147ff90071e9a56e4735420ba1f643b48718f6d2b723a7a0ecc1d90416091475c8f79207e449c8fc911a841743ec22d90e320664f9474f41d9a01a3ffc7dc8e6b27ca404a0e6c4d309d206cc68188411a0d05de11e907311fe41b20b1cf25145a3fd4128824d006a17ec7b695b320650186007871d00c22c6c03680690026058c1518f15048605dc16b41638e321c74007826d28be073458d82a303b1042e48f837b02f901a6036800f04da0c3400981630e3a2c6c007826d00da0c34009806928be042c0b181cd059a25e4063871d03b21c44376846d09360b44468881104163ef47f08fd9037a19fc30e83e5085617e4364897312c245d44ac864707ea1ca43bd851328d9082e1018237041e406470a8e7483b3414c11b8fe4839b09b4a2f871f0e221c743768251049a0ba434486bd09360b4485c90bf1eba40948618a971fc901a60b1871f0e221c74085800f04da2c6c034825105d21a2435e932b05a242fc78a90cb1eba03a42578a8907062aca034c2ab12f245bc700844f039a2e644838383183e2c440348a9e839b390411e8e7482c7042c007826d0dda02ec128824d02c60ac48b78e01034f07340d3901f214a36d474381f12141073678790231eb6430474790b701ca0d720d3c2491c823b9478693e51e1105ee1688b1b2192092478a416384da003c05d8251049e094c0e2810b28be0bbc0bd87250c4a058a0bdc0bb01461c9c0cd8867031a45c42a8939116c9042e007826d0e421c6438987230176071412782510c4a042ca2f82ef02c72c6c0b182d12191058e635824506323f92085c2b122de3804613810b049242b46058ac68217432485e8e8f01e62b1a05dca1b28be02be9d880af209a092477840af847a3092036c22702c6042c167806d015e0724007826d064608dc05d81c504a609340ec817b0e4e082c333809082f7071438c868916664adc39a8212817707241668a1b186e132c38c81a7187225e2057c06d02160b3c0e680af0392058c113879f001e09b43b382d5163608dc05d82cd143630dc38c87110dae25e4827817b04ea411a05dc00f044e01b40b18b1b0026071405d823111e901b6167810b0392058c113800f04da1c74390806d0fdd0b3e16780af84da0af408581c9044e003c057871f143602bc16a810b0392058c11381c503b31c94391871f03b20c4a16ac7250e461c7c265810b0392058c113800f0f7e0b5418940af821607340e48163044e003c13687ef00260ce438e872100db0ac450d806d049a02bc72c8be2867315cc3b381c90f3e003c1368b1b046e091419c8a1b20a630dc16687190e221b5c9768979209e05ec82386d326f50ce60078b1b07060da45b181c504a602ec56182310d12323464888472191069e386849b034d0ca61228329049a1ef410782031ce50ca61228237039224dc1078e7e86472c6c38e8721056233a470a9416841309b415e82ce83b309b4048800f03b20ac427e870c816b094412b8937016a08245a8427584ea4dea18cc7e907aa460a189c7230e3e132c0078be505990b5616682b1015e39620bdc5730cce4adc225410b82c6089c136831305aa042c007838d035e05ec06388c70cd505ee0bd8ed28627003c136810b1fa90b560b1822704da042c00782d5018e231c47a8c63153a1fbc58f8fe50e3a286a16ac00f05aa231c47a8c63153a0b5e3ef82b085ab0b541b483831da629fc4ea8c5f237d0b5651d8b7b017a3b4a169c2511af10af60d781cf968628ca0e5c0171fd61c947fa40b1949602c4526416384da076c48f82270026058c15a879f001e3f540e581cf057a286c38e8b1a857b003c376825304a209348548f59203e01648d395ef0cf6429438c90a682c709b40ed891f0f3e003c1668253049e0934169871f0e461c941778163215a429c85490a519d2204c1f5416384da003c48f81db05a6058c956871f05621c9439182cd049a20641bd817d13ca08c46c996430e6a0af2169d0a31fb6072c4f242cd94361c7c8518fdb046e) (q (ReplayFast.packedGroup 6 0x47dc0674079801e004c136916f00321c7438c871f28ca4dac034801b089e30fc03c8c7d137a063a03cc17711fe03cc126903722320b0c7d4406980662b647548eb71c96094453a93571ca9006e009801926d61c7c38887190e3a09b48b7800f003611b400b8b1b08b643fc87190ed1d3e0844502401b84da004c8b780190e3e1c649b5844f28ca1c74007801717bd006600d8019049a093c136801300f25914566807900360064128824f00d2177405d4079803209440d0801a80df29d4080401b8032006c0cd801300d2183c2ee807900320934128825304da45bc00786ed2bbe45c41868007046a022c0d3401b914e066a00cc01b0dba097c12e807900320076767819a8033006c38a87130dba01e438b825d04be0964136801322de003c376801d159a006200ec017162e2b2c22d90e320663db4a2185f508564f8c1038b1a8037004c037801b22da028414182b88037006c00e800f016901be00d801d04da004c007806f012202d600b908a8123517c06384fd0f5901be048805d002e3a7a02ec657120e04b440081af00de2b3a00dc01d0026003c136810f00f200dc40396170c32383c1648e0100361fba01bc2b511ea198448f401d803a1c84136801305721fbc568862f006e01e45dd8866806f004c0e093dd258e075c034401d801e004c13682b90fde0a0c568923e80371d1c12a8dc6803345bc48f872b1b5a0e1c1bd844f17d1004e007826d0dda00dc3f7814f039a004c38a87250e3a1c846248bc3126e00643cf88610ae6218c03c82df02864f0c3c88a1b0f8602d448f83cf14ba006c61d801d11de0b2c92a803f17de01745538769084e19e40a3861d095e1b2c4b9896111be193c197820b063d051e6158287047e09147e4401d80364f0c0a1801c816b004c00c87ef10c201e438e93c302861c9401b80b5002600643f782970e4215cc43080790f221f0c0a188ef05fe1ccc1dd947f1a8502d612b801d84aa07dc0a380c68033004c38e87250fde00dc00e80190286006c05a81c304aa07dc0a3c2b924e6254c2c5859b070102d601b87ef0032006c0098715039a1fb4135401b84ae096c04f95fd288a1f1c92a4019839a004c38a803704da01a42ed8019009602d4985801b04d502d66078078803301a42ed803704da006400dc73d03f5006600c81cd002601e438a8c0f04d50066009871d0e421c9400e894300f20734007893718921c5401b826d04ae096c04f8b650a9a1dfc15c95d30546030a009c037018e1fbc00d8019002625c401b849d0d62126c64b83e7103236ec3e382b9008e05fc05092728033006ca4d80130fde25c400c871f0e221c640e68037001e09b448f801d08da1ac424d82d1089e24fc05a91611d3e3fd487f90e321da00bc46c40b587120dec4f28ccf0c8a327a00ec0c7006d006e00981db006d00660098711001e006403480790bbe1844a6e87af0441006601b95fd02a1004e0e687ef006e003c4398017016a57f41ef801900d2004c03c85e30dba53745bb817d123e259c4438a592856212c1bb8c7e8033003c3f781cd10e602d401b803f178609b40a1949b054248449e18da50f22007433387b71646006400d81f7079e051a05ac00f039a21cc01b80b529360a843f79279016b003c0e68873002e1fbc034801300f2178c36e94dd016a259c08540b58026003c0e6817b002e09b4468888703b20ca405a80eb0d25076639180f7189107363f7814f006e003c136825304a20934051820904f60734390872304f201e45a982a10622089a0e6c209006e028c12987ef0f8e073403480790bba001c8de9532839b00dc05180c3009609ec104824d04a2094c3f7800f0dda2d4c0e681d904f20a820e6c7ef16a600dc05180c704f6094439281cd0b72068413a427b84a21fbc01b81a11d4d0826ac3803684071f5c9c841cd90ce14ac1df9390836709ec0e68586831f306c1a88c1682f7509c6228245046e39fa0afc53d0a7650e202fc0ed01d239241228e3e806f003c02f87150e4a1c745fc831d049e09440af87ef057204fc6e9818f270a05b422482350bba01a49258037035e05ec3dd83a516d900de01b8a8d004a067e0d981aa82f72ea452684d3174105c62ce8334820328ec05e8b7a80bf017c080416382622a52080c1010e3e1c64007826d145a093c128824d02c608240b8819f048605ec1e98ffa833f3cec77182031dd905ee1218f4d01d231b20b8d00704863cd20b1c45b1e4a3fd48768f6d206603a410182eb1465017e0808711001e005c02f810f98aa537400988f480bf003c00b810100f20ae41e3805f0296575435386ad0a5a17c495787950f1d040600787ef0d8e35e415c824f04a22ddc0804105906a0e0c0cf40798fde05c415c8013001e09b402f810502f601e448f839d13ba533a03cc26d00260ae4082817b001e017c09f817100d217742ed8297021e01e439e81fb02c61c84439824f04a24dbc00341639b9a051203cc06902e20ae4009800f00be041414b810f04da05ec6bc8079049a197c674410f801e1c7438c87110d5e43d487f80c702c5041615c8171002601a42f1800f056a23d448f8dd3078204140b7825102fe0d641af8123192a178c2ee85db0c221da4087417b857a034a0b8c7ef04da003c0348013057205ec3cf860f0c3218548b785f30bc617743768573027e47f402f82cf11ea) (ReplayFast.packedGroup 6 0x16c7f78aef056620647d0804101fe02a40928d78812f2d9c213842b0a42437a046cb6721ce018c1288b671fde018c12b902f040200bc82e8a0b00fb502445e88890cfe015c03b807109b213c408a4075a1be429c30381d105661f1c7d0406396ce1b0403a8e9900c600fc7b380b100fa07f410b822321ce477c81791a70cfe455c82e407d96ce01d474c80631ece3fbc063960f016211b486f81fd042e429c01e8607205e4ff47c788b7052e0acc57789031f422a6c289950e80eb2d9c0318f671fde015401780b11b76031c0fe846d00fa01d4b0790ef21be17ec30e843118f23e5c8ca88b112ca5604171864c80eb2d9c0fe8219205e4ff445b88ab12061b6403a90df1f42181ca87804703a2144c58c407d96ce3d9c36090e72a1603b42578a89035e290203acb6703fa086436c90a7205e437c1598e1880c72d9c7b38fef1e3e35e407480631d322d9c02a80e5012e093c12690d3017640ba031d45116ce3fbc877809516ce018c86f90ef1e3e35e403a8e990862553c441874d27fa0c4203acb671af209345b3806321be0f947f790ef0bf63c7c01a80971af206e4360902f00b24ff47c788b7117e0a5c4ad894701f202c48538daf05662bbc7d093d322e601041aa94b106ae0d3c64d80750e4a04641178a93020201f4937876d10c901d65b390a71fde43bc2fd90fb011a4fdc43d406396ce3fbc87785fb1e3e00d404b90a7041a0c1474c80e500aa018c1898fa1063201d4213819d0a4243e218ccb671fde429c1068f1f006a06e4441888510de22ac07c9581052e459c6d74313841a00d415981531a6656020cecb6721de429c1069251033a22c2182cb67214e3fbc0228443286640bc7c782b31b5e14847d040e996ce3d9c78f90e701d2025c1268305205d0c46126902e861b2d9c00b4305a1d60bfa05dc2010176502217fc0592b490bbe12e90d285d706bc42642e9885e4b741358de685c70c8485342d7ac1e437a16acb670a8e17046fc95dd15310446088809285a32d9c6cd8df71ae6380c7188db0859f2d9c80390ed046e41ca166cb6703da078c3d3823f17f500b60a982e3239a225c46d802d035e0caa165c00d103220cc3e892e50eaa1d847514197832e077c01281af17d6213c2d542c58bc21afa161d36705290af680a824522510ad65b383de85472d9c14e8d7885430a8483e82491dfd0a8611e823f1e790a7610f80b0851f57140cd427f879a285a099c4eb09d239ba095c12b0c6e04ca0c0cb490d060602092c03f013e049213dc26704ca063213ac791095109be0af8b8484db085485d82e5207109ae29e9306846b1844113408b811628b2113c6890d6d08861628c29049208fc77b421190f229ea105d5c71cc908268f68aa6801b003406a420783f20e8a0fdcb8916ae0ecc59541f996aa06bc0128baf198e0ebc5a441f7801e03520efcb4710a6216c5de41db807a56020ecd26b0159075e5868b0b261614ba0a4d30b029107367538357231d070e2ce85910b2e162c1aa833483671f749c841a7804a2dfa0d0c4e709c5063e4d080b08313000443a4181836e2da20bec367121105de37881af0302275c43581b7032a28dc3c2817702fa2004808845d132615e42bb85d711c628e43a88367068505f6419818113ae21b443581b7035e28dc0bb81950ac204fc2b8817d0bae475451c810706ce4d245218eb30e7652d20bec5610de206bc09f8a3702ee175c8ea8a39020e0d9c9a48a4307fa0f8c47d85c682ef0e842eb882e82c72b5c0128b0882bf2e0c42a8b8082a32d245dc8bb517221f3c237402b805601c20a6c39f08e104d60d7862682270be40d78b74821f302415a8b4e8203206401393d30f22053206dce0f1af1033e5da81b70329024642a81de801b13040488843001a2e2205dc8bd1126502a05ad3a30c6e461a058c00f04dd02465c0800d817606bc3768d0b00f200343b28c47133a29545b08a0c801b02ec0d7805318fe1bb46858a55141a024403c8833100e00343df816f0dda4cd435c83c12a8502460d780bb10661bb4685809314aa283403c805318fe0d2c65c800d012202fc35080b106ca0624089847d193202d4465851d2572212205ac0bf0b622294490847f273d003605a8189001a1bb468585b90162295405d8a0d0b8a024c0d78079106626745a587d70696201465c86b30d56044c39a816301721f0429b8573231e152c0978eca816306bc05d86ed1a1601e406789cf012620cc05840cf8dda06bc5478090817729540d78025095902d63768d0b0b7206bc419801710121f5c1ba890d165d02c6259856f0f7e1f04331878b155902460d789390355022e0ba86f50ba501e63768c5880d3418411c8f2280c329a42e8405d871a1aec8734043901a2024557886a806f036ca3580268067156ca7b401b836e02c200cc5c30c22255c89e401380864d72007c00f04da004c8b780190e3e1c649b5844f0e3a185403081c1075a30fc9d2871100364abc55781350f3607e40af863124aa107c02e8069036600ca00dc00f00360064009861500c21af43448036801f006c00c80130c2a01841369465274a1c7c8b7800f0d6200dc47a824f0de609fc25d4069803609b400980190c2a0774008916f0e3e1c649b5844f00c251949d287110e3a003c03480791e6a445488f81770862093c128824d09021bcc2628f77087e))))) (q (q (q (ReplayFast.packedGroup 6 0xbbe5b38f9e85c72d9c7a742d796ce4072169cb67203d0aa65b38e6c854b2d9c85142a196ce3d5a14ccb671ae90a065b38f6a84eb2d9c7b2426396ce3d1a130cb671ebd08be5b38ec084572d9c820421b96ce406a106cb6720b507fe5b38ef283b72d9c83041d796ce41120e7cb671ced07365b38e4e838f2d9c7ac41b996ce3c120cecb671d0d06065b3909e82bb2d9c792415596ce43b20a8cb6721e905365b39032828f2d9c856413d96ce3db2097c69f0005049611f907e82332d9c1669462822f2d9c150908a822b41cc11e8f3482232d9c2dc8a6502221d74404411196ce29945279200818b02ec35586b3002e00743b288190189040e5b390e520de08dc8004101974e18fc07fcc99004a2de2039c1af004a32ba029c62310aa09bc0298c80802f003c00e801710d60ae405887ef1032145a00bc2b90176005c24a800f003a03fc62c82cf02021f4c039410196ce16e4404875d00e7125435280d50226038c03940ff802e00740108ab8802f2d9c007801d145a316455c8b67002e0aac1ee811081d32d9c0b783c106bd02ee5b385b9003a02ec3b2880d0fa6450c15c80c98eca063c3d740bb96ce02ec007801d0b7221ac3e8880d0ede1d7415c8b67079e2f0c6bc8ed910d60f34592802101863a8c0a69539274102ee5b3800f003a16e4a3488731b66316205ac56f0cb24632039c4612a4900765b380b501922cd406a8b67016a032459a801d001a2d9c05a80c90b722024900891f003a28b40398dbb077a0ae2039cb67145a122c03980bb1c16032c8c7837302060a62064cb6703ee1f4c3eb80b5123e007405d801710e61fdc40e40bb96ce0dec1b78c6d18fe321c2798843059e21cc24a8a2c816b2d9c07487f90d62032448f881905520a9405880bb016a35f42e980d50dee05d412e8259044a01046e882b8816b03fc24d80b481772d9c058822301d21ac43fc891f05520a9407f801d0b7202ec45a812f0ad621aa05dc0e90ff21ac400e886b25b602ea074cb67123e16e4074880d22861f4c40e40e996ce03a449b8721003a16e43f9965081d3003c5b380c91892247c07494fb01aa1bf4001837b070e1a6463640e996ce03246248d79123e20642dc80e908c2127c0258b671af2035437b86fd028e000c12e837b06de0e1c57a8b6881d3035437e800306f624a2064c7250191039e5b38003008a07c491540c98b7203243f781d7057103265b3801d10d620646bc86ab0d661fe4062c735017702c43f782b90ae652f43f040a9883e2252039cb670b22319c4e3401d9a2a1fbc00e87d1103202a403983cd142e04fc4e1818c80e729645e68a7106360c2403940a996ce1fbc40c82ab161a287a00ec7d101620f24a7292fb003902565b382a8811b06044174079969e28d45814075821a2ed45c8864502a101c60e181cc80c7016437d404596ce481a005cb671dce090480d400396ce000c87b800b05de2d9c1eb90a6801731b45b3800b008a3d9a005cb670016039c78f400b96ce000c87b825320ba002c81781bb016207f40318f6701de03ac8738e990e2e514401f821d21de429c7f7825d0c3e17ec8698cdd03060f5c17288b7117623cc1da83b9066e08ac19d83411022071c6e889eb17d60eac4a0878700e220cc3829217102901c65b390fb04ea01e2031cb67008b000c12f90f6806b109c282400b96ce000c12c90f68007000c005802b842a02c2001cb67205e02c45b38063008a3a6401590e7006a002c10f90ef225e10cc0388f67234e0bfc2e6800308bd01c65b3802b21ce011474c800b043e43bc219806300e22bcc78f407196ce002c03180451d3200ac873821f225e43bc1ae90df00a24c2a031cb67008a3a64015843c80b7054c03e402b96ce011474c8035001602c410f8215214e086c817815500ae07ac45e8889005603ac0788f671e3e027c8b6402b96ce00ac0388f1f00620b5a022c0350016087401ccb13039e2cea01ac1fd0161002e5b38fef00c600d402280391d32016c1698b6703fa002c04a90ee80732d9c1008038808b2d9c7f780451d3200bc01a806304ae09448178d792812027c45b88ab00ea123c02580c8808b2d9c03190a70176011448f808d1af2003c12b825b205e434c1728a7b2baa0bdc1408124811b0944031404596ce018c02d8035008a43bc111800b05a501165b38063214e02ec36080351fde4fdc87d95f904b6085c8698251205e35e41a6809f007e031445b848f1156076c86f403596ce018c7f790a7006a07fc01cc257205d00d65b38063011a3a6485380bb00b63fbc01a8fa10072040408a80e92b06074487c860721be111c9e780452592147c054813d02b903a65b3806304c240bc7f788a90e9a03a208acb6702023fbc01a8fa10072018c0468e99214e02ec02d90e70d8243bc8ef85fb0c3a560448f88af11660b7444d89470c96109c21590df008a185c20892c90152144c0a780f9022d04065b38fef006a3e8401c881900c6023474c90a70176439c3608d79007e049407c809721de477c2fd861d2b02247c45788b305ba226c4a3864b084e10ac96290df029e185c2088513022d00d65b3803521de023404b8e9881d30d3413190d2812f088c058403596ce018c0468e99214e02ec8738fef0c6617ec30e86f7006a22cc4a386490c962b5404b90f8806b2d9c7f781d1006a57f478f40bb96ce) (ReplayFast.packedGroup 6 0x2b020d3c79f05d60da422d4017a4721e7c1758053056a0cdc07f8aff0c7e116c0d3801715721e3a0d3c0ff08d2043488c8e6307e2069a175c7d10892528a0cac195251e2e9a165c2730421051e18781468253206409442c586ce28d215ac1b1011901ce0398b7c853f13c4a3e41b182de0f1491987ee819f033c0d88a29237d06c60ca8383019e1e340d781b1146e0a7c15a882e853f033c0d78a4501fe26fc14f8aa5148e13b41d0828e853f06bc14f8a448363033c3c681b1056b0f14239831504ce4c220d8c0cf035e06dc5af809301fe2d240d883a115b62a9473784f1051f1e341e695c10a0a0d4a067c1af019d06560d78195176a06bc9478bb6832b06bc0db8195251e292a07fc80101fe06dc4e5426f86ee000a07fc9cb01fe2bc2132c86d0045068632184f10871067e4228b86832f162c0b7833482fb2df426f8b8282f31c6cad8415f833e13a4509410d96f600940d540d7801e014a05fc92909ae06bc5c98ba509aa39ba048c3c100fa0efa03ac367062e0602019c0750066043203acb6116e201d41cf8b81079a2ee415a83c7142a23944dd88fd0fde48b45c0809306060c3c51a8bb50ae60502019c075079a2ee45c082b516c21fbc522800f006501d63f7813f16c22dc45c082b5148a024c91993671ba20634071807517462ee40488a15017e145c091810d286a350c5c88bb50a664bba05fcc89169d024604887ee80eb05945c082b500ea2854048c25713bd01d65c083a50f9e204419b898f1366474c0be8a3523de048c08694351a860c2c03a4033827e2e045b883a50f9e204473780bf01ae0f1c50a84cd131e0de41b389b5146a25548e18091175600cc5da40d7831a097c07186c5221902fe73787cf10222e04049886b10d215cc0488b4f06ce13341198a14812315cc09f80d71702024c3b28cc906b6285c09d83c7004e05fc50a807f0a5e263c5c8848b136e13c432186971be5014e0298833051e1afc0488c590fa216e41f680bf018a112c6cc8e0f258611da029c28f061a188c4878053165d02fe419828f18b21afc04887d10896138c355801714c6269c13289b0802f07040e2801681230ad405f890f001a065c40c80910ade1b8a05fc15f017e215417540bf82be27fc05f8197001a0c3441982b925862d241b88c470ede2b0205fc2b9032e00343e88833160a0fb2048c2b5051e02fc137802501220a3c15a890e817f0a3c15a8197001a1f44186883304de0b1473782b5051e330c64c863f194a06840cb800d0fa220cc2348e63017e1a5c1dc85071192443a05fc2b519723294147826f1cde0c3405f8c99194a05e423e42c58c760e1c623428f832e00341478d5d0fdd0a3e186878f032e00341478197001a1e3441982cb0849077e4f68b7a832f103c162830d06f2065c0ef42c590660b120efc1df17010b5e17282e105ad0b361b78249818a031a0f6c5dd18b5078e7a482451ee5054676182491ee504960a880028233129416681e3023204943d281ec82a3054437783988a93167c3fb913c8a7314e42a444fd822e088437f870109f907665b381d883232d9c0c8408b96ce022a06dcb6701b511d65b3847484272d9c109454b96ce19a20f6cb6703d902be5b380ae8a932d9c98f453996ce4fda143cb67050d05d65b381748a6f2d9c58d445b96ce116a02ecb6700b914965b388c683c72d9c0f1414596ce0512291cb671715147e5b38d4885572d9c155422196ce0882148cb670521072e5b381ca80872d9c021406996ce01a228ecb670b9d146e5b385d28a332d9c5e7417b96ce05ea28acb670ce514465b38a2c8a1f2d9c50d42b196ce0ac2284cb670ba913f65b38c5689f32d9c49b44eb96ce3122272cb671649138e5b3920089bb2d9c596439796ce0e5a262cb67104d13065b386c6863b2d9c18e445596ce115225dcb6712790ab65b382ac89732d9c43944b396ce1722257cb67103912b65b391e689532d9c4ba416196ce0582252cb671181008e5b3802280c32d9c03043db96ce0f6a07acb6701e912865b38d1889172d9c91f447f96ce45a223ccb672ca104a65b3812888e72d9cae9447196ce477a237cb6726d111ae5b3914288d32d9ca43445f96ce510a22ecb671875115e5b38d7c889b2d9c768444b96ce3bba224cb672669111e5b38ee688872d9c7d8443f96ce367221ecb671ab110a65b38f1c88472d9c6fe441396ce37ea206cb67205910265b38fec87eb2d9c79143ed96ce20221f5cb6721a10f9e5b38f1887bf2d9c7b043dd96ce42821eacb671d250f065b39056877f2d9c81443bd96ce436a1ddcb6710190ee65b38806876b2d9c40543b396ce3d8a1d8cb6721c10eb65b390e887572d9c74d43a996ce43c21d1cb671e410e665b390fe872b2d9c7b4439396ce42a21c8cb6720610e3e5b38fce871b2d9c7c0438996ce3fd21c2cb671fe10e065b38fbe86eb2d9c76a437396ce3fa21b7cb671af10d965b38e6086c72d9c764436196ce3e221afcb671e050d765b3908e86b32d9c6e0435796ce42321aacb671bf10d4e5b390ce86a32d9c7a0434f96ce395a1a5cb671d050d0e5b38f9c86832d9c69c433d96ce382219dcb671a750ce65b38d72865f2d9c748432996ce4392191cb671d2d0c865b390a4863f2d9c74e431996ce3fca189cb6720550c465b38f1a860b2d9c72142ff96ce3faa17bcb671d29)) (q (ReplayFast.packedGroup 6 0x1d64d083c700ea00e2029c01918da00ec51a81af149a20bc3e783a5026229144df856103de37d418d8a43136a1fbc15c895526321cec8ee914d01fe1a3c61886b109162af4297403b803231b40d78a4d105e1f3c1d28a45057200ec52185a100a6036407f8101017e1e0c44f8fb509aa30c4b148a408203036407f801918da06bc522803b1486155c2d082b9149a1f3c1d28131137e1d942928c3109da46e47da8c93129214c451b89231866205c0a592af13c60f1c939852d0b3a058206ccc6d020246fc01d8a4301b20ae2080c01918da06bc15c8a4d074a04c405f8df5020252b2029c01918da06bc522882f0076290c2d082b9149a0e9451f87ef00a6036405f889f1556037e2678c31228e290206cc01918da06bc5268a45137e1d9425a8cc90276562c6188a21004e033406c81e51481014e00c8c6d035e28fc52285570b4229343e783a5026203fc16d8985113e324c08380bf1a7e28da01dc1e918d9006615c8019036220ba00cc12102b65034094815b0242037c6188a8d035e29144df80190076014a094c15b02422a3442e8d5d058a04a2029ca8d035e28dc09f83371862014c52280bf061e05a451a91d506ce1d440bb862d08a905a68e18ccb148600e42d08f90807700642b8813f0fa206bc17c8aab09ee45242dc827b018a00ec54891f082b746fc5464121951a46fc00c8337024204fc9588337151a06bc5258169137e006401c83cd02b606bc51b83a1061606020adc13f08f61902094c0190ade1e3406f8c3100a62a340d785c3237e008c26e857f027e0214104925d05f20552090ca8d035e292c0b480df137e00648df83e9010a4f7206fca8d035e29144df80190b8606c441781a1148604a43818a4b017e22348df856101be28fc090871502b652a44d492c7034d056e09f80bf151a06bc2b4850b0b861cec55491fb2806049c2c5815b2466208c21d4121951a06bc4df87030b86037c51f80bf0252292c0da8121155106d62b08a8d035e52a44d49595034f25541a341a1a47206c44178a8d035e291400c8a4b02d246fc3e68a8d035e26fc09f8aa5017e249c083943527b9043634f810c833f2a3c6528a8709e6329a0cac97d1735051e2b78a2e812725dc049413797120094663413583be3292086c3830005042622780fe82030c948df92570071034ea1183ec819f022407f40bf826a2e144c1859880e7118498180fe80670dec51a4019801e005c15a8337003200cc1b689fb06f100ce00b8019019e1e7c4369595002e0064067879f04ca21b402981470f3e06bc108845b044619d200cc101003218cc15a8017275a02fc9c4803301a62ebc19b87ef00e6554c8da4101803218cc15a8017275a02fc019938901a62ebc1e683370a0a0a3c03982a505ca0c4c161878d0fb21d6441887c304d24c4a039d3ad0a0a0a949d68505051e0b841ab4019856a03fc0298aff002e067c9d680bf0066034c0808b810b661e340398417079a006409c88310d821a7c2be4019802e014c0cf80ff056a2bfc9d680bf00664e240698101170216cc0498073082e0f3419b869f000615f43f186c119de16242ca859d0fb600644b187ae82034eb4039855f0b01034e1bb819e80674e245d793ad00e602fc1e68017033e2bfc15a80ff174e04042b2878506ee21b40298265067a12ec29b806705ce14d200bc01710ba00cc5d380d3175e03fc2b2923915fe18fc02993ad00e6105c0848039245e266c33b81a11519042601993ad00e6005c42e8ba701a62ebc3c2923915fe014c07f8a8d021a1b040848079176647044cd89812a75042601980ff275a01cc91c8aff00a6005c42e8ba701a62ebc08686c1026e058c09f86e51042141420b80bf079a18fc3e882b5066e06543a280670bd629e408481a70bbe27643378abb220a07cc1368224834f3a8c0ea87ae832b2bfc0299226821b00cc54683cd002e21745d380d3175e1e1407f856524722bfc31f80530fa220c43c98797032a48f433b897f13361ea439d881902c2520c08641958fa20f34418879324724eb42828033151a03fc0398417017e034c00b885d174e2bfc15a8745068a058c9b38067175e0cdc14a819508de01e20cac5eb0b95034e00b885d00662e9c07f923915fe014c0a5929f0d824eb405f8195298a034a0cad3ad00e62a34a708911242500ce0198195019e005c42e923900a603fc0d384ed2c6e34f44a6894f12aa2604179863f0aca0dac0d789e0834f48e44ed419581fe033c91c8053056a069c1658033060606541d082ea832b03fc91c8053019e06540d382cb00660c0c27685b70a16005c42e87d10b8606d418a84650e121b0434b929f10620eec340853d0aa21db432d948b06410c56276897f07ae1ecc2b691be836b03fc91c8053019e06540d382cb00660c0c00b885d07d619d42db89ef03690c0e2db839f07960c0c0dac1b5064e470c32d41b589da06bc1f181b511f22b4c2b687b286070c3c924844485d70c3c0c04033835e00ca165c2b506ce28d40f4d1c3237d069e91c8ae4832b033c91c80ff0c7e2b9200bd23900a61f4415a833701fe07a400b92ff0b6e18ec1758079096606540d780cf06ce116c16584a8832b014c5d78aff174e09cc31f909a802f1f940ca87d103d248e402982b501fe1e7c00b81af034e18fc1088a1d061e0c0c23494a517350c0e3fd87d10896) (q (ReplayFast.packedGroup 6 0xaac11680f905ca0cdc19f838f00ca109c035809912820fec3948293052e0cac19883d90f3e1cfc28f8c130ff20c6204cc60307e60c648b991a1052e046c291406587ee5834301838d23420c62014c065045e095c027800b06ea111c1008057005a01941178251003a0f9c30380551c8a097c1d1862103d622dc45581d103724944159829b07ea0d8c1af91a12ace52c4014800d8ff200342884077a5aa0314676406392024654485874d1162222c0f381d1060e01da016c00b005a0dba02ac00b0056018c392805480c7002c015801d00ea1c8402ac30d098100ae00e805480170074005802b00ab1c7c38c807480570724005869700aa092c4658935009e00ac2238057037600741f3803107ca185405881fd043e10a40dc851d04fa10c430f85f908da22dc45e88bf0d72240c44489470cf20fe403b960d0c9a25042d4873f07c101560bc804e8047039400c400b809e00ac00e829d0006002c03a800f0046015405783e680ab02c4129825101320e8c1178429088e1bbc02a80628133094400c809901ca4f9417140af8032039412883de81330064072825104e9002e001802b009e002c04c821f007208140574099803a000c076802b0016013c9f2809881db0f9c12083c0813308341208428809f0c1401681cf0132142423a801d07aa006405880bd03fa087c10a83230552067430f8065039a097c12d83ab065e19fc1729191116e0b04481822d066e013c262406580320334250404f95ce21c41a788eb063d00b600c82510941007603280b103fa007400180ed06de11d461a8215001e0a5c00580af009e383c164847f005a08ac120835e81db003c03280b103fa006400e800300460934127825304a203b406e80f501de039402a83a3088e502445b88ab00c61a6c3778429043e11041ba82b1005e3e3c159925106c614841fa40638cf607f40319659102212ac43585050f3e19b45f9842881df0194058801d000614541ca8261186a087c02781c701de09d207ac06501620074001830507560cbc1238365186a087c027819d064603be16482d70dde2462076c0ed060a0eac154892b039903b607680f3045d037617b818107650196063848f0032019412880ef011703dc07583b280cb0194063848f003200740bd80f709d5019606e808b018e123c02584990292186c4e48c35143200040e0800f003a013c0328add0eca1d648c680290ed2295c7518cef049e54e2032c26b04ca21ac3f9875d1d4636ec76c922904b6019206ec08b186a003c476804f0ee21dac436408b801e008a03ec0eb08b9013e011801d00b6013c436405b877245bc028861b043e4f1c1dd87d10faa21ac0a388ce809f45bc10f8add004621b48d98028803b003c09d8019003a1aec24680f4805321a4011401d801e00a4285861301ce00742e187d10116097c12d882d10621fe429e855122c6013c40c805b05720edc06e816b1575007600c813b0942003c073807d005204ec00e91c30fdd007612d850b0c26206461a801d001a06440308afb0aea1ae42888a65076e1fe415c804302de063c0fc408b803204ec250407d8052003c09d861304a2461424683fd00fa03fa02dcd1514c648a2014c00f0276184c04580ff11da10442058029009e123424b848700b6094403ec0d5003213c417b818109e20eca02dc0ff08ae0314284843317ce33b428d86f903da05d469482ab03fa016c098807d02a6148c1b14131843608e4223407d80fa07fc1b080f3045218140ad81da80b70e341c0805b0885022e007813b0c2604c42468441230a4d4c96e850901160dd40bcc0f10031022e8c2870f084e06841b191850a36142410785fb0d761c3c0ba817904ae111c13e93e7116e022c45587f92b0601a20d0c1750a36187428486bb084e148c11c81a103b61fe401141a18472083c2fd95831166251c32687a503ad064621e8359047210fa098c13b0261060607680e506210196013806522f905e6250801882ef16542c7859d188104ee309849b0c6a1b5c0bb813b0e3e1c649c1413b8ad21aec57d935f01ce2994280802306fe04ec05841778dae142c31a849b0096184c2a3841b001e1aec9af80e714ca4aa20b4ccaf035e2e8a0adc7b9004505262c683cf166105160b18ade82770b54af840a7814e0782073c7fd0045011e6dd80c7090a124c23685010006583c073825322ae00a40238145027607da0a2c14508460c8c209840d0752102417782912812180445b88ab03a20a5c153835d254245ca073c4f901ce05ea06cc019001e0704000804902b6000cb07930b0292097409d80d88293052415c415b82f212546428d670fea4aa209dc6ef07560e449f283b0826303d400c412d81ee0062094c71b10d104866778868820304fc02940ef85ee03bc0e640df81d60e5206cc32301d609d203dc3dd054a10ac1904075889e064407f40539c5e2bb201dc43101fd006e20c80fe8033006463681af148a006c5d6801918da06bc5268a45105e0e940298a3f0b46068c415803b017e227c55580df05b500ee417803b00ea003c618407598da28d403d812d035e29140d180751055014e63681af148a014c0d1882a80a731b4417803b00a602fc0078c31146a01ec03a812c80f731b40d7916a80eb00646368367035e29343e783a50262291409f8075146e1e24266807b007215e49588fb501fd) (ReplayFast.packedGroup 6 0xcc037821f007500de129824f04a24e1415c402b802e01d401b802b018e027c2838220813f005c01b802b018e01d404f850708ad027e015801726be00dc06380b10b8201d40328001043a185400486b92c221a1c1db80d70a0e318408a8c6901c61fe405340779e5e08f4837401d86de018400e8a07001100ae01b801700ca031c015857515f64d7c03b80d7057214449d687f50ff2010c07480c9095e01e203bc01700564d7c05884190b8201940008077043a185438786b9076e119c07180e114d611da015c017018e02c401b807506de08840e08215043a087c004809f00b600acab686e71f49027e06b811706de106406d935511861d9496e886b22624eb40cd4037849e07141288253006d020e80082431e5d00ae03283bb08d629940ea878e802f022c230801704a609341278251099215342a0802b006f13ec15c402b816211842e080650022080cb168831006e00ac1da8479044a020c3f740378022080c0328ac50057065c15c401781621184062800100c2002400b81d300561e3a00bc0c500c2002404f846100ca005c61a934b094d005e06280b103aa022c10f8061015e044410a94fb006e005c3b281610f161f843f7401790d6005c15c40af883e1b9c99982b8806f11840458a65083e1b9c99992d1006e3e94a7a819a813f0004058846101161704032916d03120284024930b0fae1e3c0ea8a6d0dce149a04dc0d70116088448981150d561fe44358099828e2b8203ac07501fe006427884ef001e39ba00ed46105450036004800d0a320074216823f20d5024647687711869022e0e081c5018901d603a800f29f6044c06a407d96e6136c2688ca480ef10642e080b100d2087410f82e90a7e262a03ac0b1003201d4045807d00ee006426984e902d242048df408b80ea00640d7815f21021fba03ecb7b09d22e0203bc1b7035501d600c819f026606bc0d58aab032901a6058821d043e113a032c58b05720a0c3f740639afe4db44d24061843a02c202cc025057100ee7958e471e5e113c01d40578f1e002202ac055035e19aa02ac9f3176d013e09f8cc906b6350c0208ac8808f0f346e9847304ce24ea022c10f001100c62b880fe805f20b4677886c805b2ca40d78bd48057376415c40239cf608fc0114029889e03fc6258023048a082a011c7532221007675a842d222d0036219842b1d4a08fc73c400b889e03fc729843308563942004c00f01aa0034011800b0012007450c80750162085406c802a801b002400e800b14320032011c01d0012002c50c80750e2e008c30a849525a9008e004801d0016286412e825f04a602c410a81fd0006084c01183d5039e0674154832307ca17fc0de867d0136016430f93ed116e0b044818941045a1ca419b84c510e231d418f834f0f4a23ac3508bf28047002c004801d143202c410a825f04a6000c01482128017002c12c80230016094c389802d02f6006412f807c805b182403b40238012007402380748017002400e802300ea011c126800a805714e409240238012002c051801d016207f410c802307aa0d941d5819d055200f43038251039a3e3c15987c7069d008e00c800b0012007412880df04a2006401180eb04c5008e05881fd0432094400c80a301d61f1c01783df05c6071c1a8860728120acca00400b80120074005802300560eac1d8802d0c0e00bc05880c703fa0864236849507260e441d68057085a018c1fb402d803a008c00680088057008c0058009003a00b4006801d07aa00f4303833b068200ac00480b1018e07f410c849d018a0674154912d0d0a032c1a782b31f1e07440e688a904b61d341a6832e805b002c004801d006201d4022802f016207f410c80c708da00b402782b3077a0c4c303805727ea464cabf404f805e00b41598153012200bc303842d10ad011601880090032011407b83b317b60d0a022c019019a022a018c0230a020022014c0eb0031008e005800902f60a1c00c807d016207f401780030476180404f8257008a015c9fa88b71156143c0e882b30f8e0d82005c365070a002c00c807d070219fc00e83730016000c2ff802300120d9401484eb289e0864022862107ca06f40fe805727ea22dc4a08729117a222445d88e10a1e0064018825b09ca0b9493d806b07ae21f419982970f3e1d0418c860b0eee02ec0634029800621dc27a890104c61d3412b80b1008a07f4a044023803a0dcc00580030bfe0e041b2807509f2132c218861d0dde02c49f381fd08861cb44ae9189128a072c33f8d8104ae095453d86c908ba13941d78bd280170d940058008801b140403a400b825a140417f4009809e002c014800d0012008c131402d854a0f741c9874f05a50026032802d00c21a24006802900aa013c00e800b1c8a006405880af01e60394126824f04a6181c06e82e306720a640e38261072a08941a68609225a002445b80e7090622ac92881d105020a6c2a481c305410196030800b049a12b2030c029009e003400580230a950036014802d00aa013c00e800b1c8a094412b825f04b605d40308019016202f40fe8065047204c41e094090c0e22dc4558903055649440e8950f00d20a5c159829b0a26148c22689cd2ace53f4006406583fa02f405c80b322b239141b9838108860f9433f80570c4207c4a0483db116e22ec45e88990582240c4ad88e11112)))) (q (q (ReplayFast.packedGroup 6 0x22e44aa94c91429008e02380bf0ab6004c02a80d7035e207c99888f70a1a023452a87c916c200b42958bf0802b006400a80470ab2004c02a8b9501ae06bc0d6819313fe28345b080e3011a0de4657881f0f9a13648448023017e1d0c06889a3135626a4619891512aa46b401c85170602331c10388dc804704fc4d78d42802b011c0098055172a16b400a80d7035e016403a813f16c206349408023011a0de41cf83cd18ca059466388e5254a26cc05f88a123a624c46a188c50fe2041c4e8407580b2038202ec96f0119011e00a81af008e38ec0a24047835e016465c800f0026037402e8139035e311c4ff805500ea01f44b580e501ce03a402380e081d306bc623813900aa25ac072952313fe18b48bc8cef079a0382073d523023e25ac0a192fb07921e645dd961f0c7903962d981af13fe035c39d8b9d0eae2a8c0468a7d19de059c4748c6480fb037402e81af188e01541c580bf10da0bc463283090a6d01d60d78c4700aa0e2c3d580990005017606e81af2386049c02e808d06f201d465287ab00061ad403e878d1d1a1dac73895ad05b101f606b80d500aa059c0d7886d067a155465793ad141d01d68e180dd035e27fc20389ad10da2b04507405da386015409380dd0ada06bc4ff83c3037e24ec3748ea3195e101c3b9807d0f5614a402e942100e9037606e80e1941a037e0c9801881bb06bc66380d513fe2d843d8808d072e081c63291c30ece01541bc80bf11a6131c17d8134802b069400c400d801a0052041c4f312de2cba00ac015006d01a6034808281b7185405a40cb88c2032a06cc09b0011033620a84370035032e00d84c280bb004c02e405f80be0022064c1e30765031e15e8398818b04540aa40c184a609e205ec583029102ee2c48176801718cc005407d895601f205cc013046902d600982268167004c08240af80262d12056c01319d9029e009912c814b004c35b40458026011204fc013021d026e00988f48133004c35d4091802617ba045c01329a5022600987e2810f004c3854085884e1042041c45301fd02061fe80fe80ff100407f40778cba03fa03ac40301fd01be1ff80fe80db01fc07f406b810a03fa034c41b01fd01963f388a280c7004c25b405b906e030202bc013227901361c1800880871bb4436403b8cda03fa019c13727e500b60d78baf005900a6078834a804f10ac2188004804714bc0b14021889e00cc07f401d9e163c9c76d8ee91e661e941e8832c802b008c0044013801e00a4010824900ea0074013801506aa004a013c075004e00747148012802b01d4014801d047e372c009c0750052009c00a801d006e00040e08021002603fc03280c722da062405280a11286035430d88ed012218fc53685e5017d00de837911d047e0ca2010c027005201d4110801d8026015a00ac027005218cc00a836f043e007200aca190491004e01380290162004c10f82cc802700540098503016200a4013802106de087403287ef02b2383c1dd805b14b5008600980b1004e00a403280c7090a583c0628ac5043a45b498580a100c5004e0588027005201d4032822109d601a40098021018e030c000821d0c3605242448ed9014229b43e880b518b221ac22f4027808600ec1e78029006e03149b580010d66022c058821f009a1234241806b2ad210740138a6c80d715c43f740278b3a12344bd80c503a61aac0459569149e2a8439c8289058e009c0ac816d033501360148037018a00ec058821f00864dac3598075089e126c24380c503a60024045809b27ba453c0cd4043805200dc062936b03921aac359808b00ea03fc00c80b1043e015c732804300d6013401988510d8623b202bc0150a09013607f8075005600cc31f80510122026405f4043805200dc062803b0162074c10f8019079e000435980650312310c3e887f71ab6035462c829f017d00ee0148037018a4dac004878f000201d49bc8c352b4600ec07f803309063764a408476807700a401b80c5290230d49b595a3291a1fba01bc0370086568c01d934b00260054281403b806e010c032935f15f618545328c3526d6568c000803b0052005403a80ff09fe00ca021c0370086074c0584043802a140c06b80370c2a077410a86b9000201941e783b726be2bec532803b26d600240148075022a1fe407e82b90fde05fc202868c807701249bc83cf255100de03a80150052031c2818456805300a4128824f00ca0ae42e2936f031605c42a2952a805300a434580290162087c10e800104a2093c00a8075006e00ec17e805a8077141428181c500ca129c52d936d0b1a118c0ec83bb115a2ac47079386806f002400c800501d60542014c07500520c74128824f038a0054058850505721fbc9b780890102015a014c24d04a6005403a80650146486410183b5077602c406391570f8e012c0148485270e141401b866d044900de12795f110d653f439788310a7a150c2a6859f08a2182c14684e08053002424f8029015a182c3dc806d10d500ce004802b007608f473d402b80ee0ca200bc08306510056015801700ea00cc021801504a6093c12880372522166c0c582b8808702c4028804d043e547c3f74015805602c403a80170066021c00480d7018e0054032836f0a220ae42ba8afb0fea1fe49d680e9008603243c74033818e02c4283803708ae10bc10e81d30012) (q (ReplayFast.packedGroup 6 0x7da004c0010269001e01481f6800b00040fb80990219000e3e580248003001c00c80b10062001c0fb80050026000c084806f00020024005824f04a602b400680d7014603ec0239123018e0a2c37b9126801b07dc0038003000a0424037800b015a09440008019063a017c28a400b8002001c0018005021201bc1f781f700320134008849b0122146c37b8174801300040038003000a042403f806f03ee02c4009808900d207d40a38fa50086035c12984b88003001c0018005021201fc040806f03ee00640588013042a002c00680d7093600042f380690a7a14fc0a3802d1f4a02a4021877504ba097c22f8119031a066402c40018006001c0028109001a126403f80bd0002070403780090136030c01c80b4801b002c0018007000a042461a81c100de00240fb801301ae00340558073002a031402180290136017200ac11303ed00360058003000e00140848c35038201bc00481f70026006427e82210086020c014400b8006001c12880cb03ee004c00c80150032027c129825103ee0014001803a800f07dc00c80b1000a000c2788007043a002c1288253013e00ea005c1f7002e18fc00c80b1000e0874017800909e200140098003001608840108615186a0144042805501660e0c3b3806c801700640588007043a07040fb84f1000a004c00180d70092002c006845f00524f7406e400b800600640588007043a5014024801709364c2c00540178032001c00081f709e200140018e25002e00dc0158615093a012402b80a10185005e00c80b1000e08740fb84f1000a000c12894051ee1001e0fb801909e200140018007002e040c1288f712b0e5012003c1f7003213c40098003000e009c00e845709d6035c01f808b006a0b3a00ec0190162000c0038027042e0fbc0fb863909e207f4002825104a6007417f8313076611c41d6807b007a3e3c05782ac803b00640588003000e009c10b83ef03ee18fc2789587049e09440fb80b103fa000c25180af003a090c7a48fdb1f663fdc9f682ad05ca0f4443f401da6220072003c1f7003213c4026804b01ae001a025c25303ee001400183bd00c211c2003c1f7003213c40268003000e012c18e80618d1201aa025c253049e09440e281f70c7e006427880050026000c051804b09363744064912319ca060c1e9802917da06cc6774007809a0934127825103ee02c40fe80031ffa386c70e8f6f220640d4122824327da444479588b70d1202bc003807118a6444c84c82bb05da501a026c00308ae13ac24d8ffd20d208dc1de4005800a025c05d4035943e00a2017c00320a20062002c1f7005e000c00c800509e2036c0898004805f001400c84f109be13cc0018094802b01540268014802303dc0bd4005800602c410f80050022035c1674005800600640588223000a087c01a825100c203ac06440118162087c009800309d6182404380b70052004401740bb866e036205cc6ed0a05011e376804680d71bb403540b78dda02ea017c6ed005d00563768014811b2d8404640b582e60232057c6ed017102b637680b481571bb40574007866e001a04dc337013502663768098814f499c04640918dda02b2045c6ed01210226376808a80fb0cdc10340578dda015a03bd1710119018e19b810a80c31bb40534045a38a0232020c337234100e6528808c806b08c404640298dda21a2008c3c30119003e2e18dbc8007000c0308bad01b1000e014800f0022024424a8003003202c400980d70a2204a40478039006a4eb415c40398f1a033c01c804501b218444b7402980221254001801301ae58042884011801e035400980550022007e5d6808c8007035c00140118d3e09ba001c00f01aa004c008800300aa026c09740038006093c129800f002624ec43440118026000c00788690026000ca26848d09220044046800f049e094c49d40118026015400780b901120934127825304a202c40fe833706ee1204008801f015601dc257812b05a21ebc0ab92fb288a018c9de4003849a094c12880190162003c0018495011202d405c85f3055e02c40fe809b02ba0e6409e8389029a02dc2578f8e8007003c06a801300aa1a7c127825109820104001910b0182561c014809b07064dbc03e40dd808a186c0428d2b0335036e12f80ca812b01cc0b4403ba80a00ea03bc09505ba247a034c07700d103460db941a814b003c436409f801e036a049ca552835005600a817c80fb00540fd4079802a2df203ac015170101b600a8ad680d7184c052405989be13cc58a4047824221b2020c055013e04ba01dcf751ee21bbc7b94031819e023a016c0310ada0212014d09701b100960098054804723c40464015972a008c0d7802513ea0054018807504662eba012c075007600a40118b95004a206400a81af027e04dc1cd806b00820234142802c80830094014801300aa035c54088e504e226cc0d482d880772e5400a8075079a20640188a16804b2e5400a80310026015406b881900ea009403c827f069100e601d87e0805301d40098055007242241c580470e96206408382df01ae2d841ce808d0c5a4f7400c827704e601040144039972a005401881af0246047406f82bf012605fc96c806d020100b609f875a8047008c844801300aa011c05f8743172a005401880d7035e295415f8093004a2d840a0808d007224748d481071352) (ReplayFast.packedGroup 4 0x614418401f801201d42d180d70126007400d8011129a48f44aa894b0ca2157c00180330842153c20f800b056e25a40c6818700a6162c2ce802700da008405f801f0dc220940698024804f002400d854f074e12c4066920900ce0df200ec0090a9e000c0198045002e105403a800b00f2009c22c927c802f002403a800b0b46035c0018033124a248c49889491a7a372400e84b1017e158c97f806d00aa1d9c0318016804f153c0018033079a0632012c0090d8200a402a401f8012253c4c0894b1262153429d807725ce0154003c031004e005a001c0131022001c004805501ae00d40048055001a000c036801f102201d40058025056e01f43c4862b1072018c2ab8767096100960048055000601b400f87cf1a7e3694020873b151600b41cf84b10056479403140038006053c0cd40038012035c03a800b0ac64e6c4a48c33000600dc0128078806f035cab980a711ca2eba004c005001100d601a800500e900d652a8035011a16bc00580bf1b92252c4989358806b034400c4031a6ee1f341b68009001a0bd2002c013000a0152000c1f7000202e2017c001013207da016c5bb03ed00ae02d81f6805302740fb402780ca07da012c81b03ed008670b81f6803b4e640fb4017a26607da00ad01103ed00468dc81f6801b1a740fb400b89ce))) (q (ReplayFast.packedGroup 2 0x1e00480d701260adc001803312d214ec2a7854d082a011400e801b003e006425e84bf011e008400387d1027201540278034800f002403a85a301ae00444a78981129a48f44aa894b126219440058003006620a400a8055000e029200ac0090016000c01985c310ba31dc05f84b10f0a10d400a40218b3a) (q (ReplayFast.packedGroup 1 0x4eb40c680170d824d8403c40018026024c0038011005e0024001803301ae015401a800d00ea002c3f7813f0ae6003c0008e268023000c01993ad0125) (ReplayFast.packedGroup 0 0x1400480750002000c01983c914aa506c01192c70296)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34535 : (runProg 6 (evenMask 217) (s34535,get4 s34535 0) p34535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h72 h78 h87 h88 h92 h96 h112
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34535 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3201,Z7474,(R u1 Z3 1)⟩,⟨Z992,(R (R Z4571 u96 96) u112 112),Z992,Z992⟩,⟨Z1770,(R Z5353 u96 96),Z1770,Z1770⟩,⟨(R u49 Z2529 49),Z6588,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z177,Z3337,(R Z7688 u92 92),Z177⟩,⟨Z1283,(R (R Z4854 u72 72) u112 112),Z1283,Z1283⟩,⟨Z1969,(R Z5713 u96 96),Z1969,Z1969⟩,⟨(R u49 Z2700 49),Z6817,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3632,Z7796,(R u65 Z446 65)⟩,⟨Z1412,Z5003,Z1412,Z1412⟩,⟨(R (R Z2097 u72 72) u112 112),(R Z5843 u112 112),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2857,(R Z6982 u92 92),Z2857,Z2857⟩⟩,⟨⟨Z724,Z3829,Z724,Z724⟩,⟨(R u22 Z1533 22),(R (R (R Z5152 u78 78) u96 96) u112 112),(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R u45 Z2312 45),Z6168,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2999,Z7193,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3242,(R Z7526 u92 92),(R u65 Z29 65)⟩,⟨Z1031,Z4718,Z1031,Z1031⟩,⟨(R u107 Z1828 107),(R Z5392 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2588 49),Z6646,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3452,(R Z7734 u92 92),(R u65 Z225 65)⟩,⟨Z1312,(R Z4875 u72 72),Z1312,Z1312⟩,⟨Z1991,(R Z5760 u96 96),Z1991,Z1991⟩,⟨(R u22 Z2750 22),Z6857,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z495,Z3677,Z7839,Z495⟩,⟨Z1429,Z5052,Z1429,Z1429⟩,⟨Z2201,(R Z5867 u112 112),Z2201,Z2201⟩,⟨(R u88 Z2884 88),Z7006,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u16 Z786 16),Z3868,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1573,(R Z5171 u78 78),Z1573,Z1573⟩,⟨(R u45 Z2330 45),Z6332,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3063,Z7261,Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3271,Z7579,(R u65 Z63 65)⟩,⟨(R u22 Z1105 22),(R (R Z4761 u72 72) u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1875,(R Z5603 u112 112),Z1875,Z1875⟩,⟨Z2646,(R Z6721 u92 92),Z2646,Z2646⟩⟩,⟨⟨Z269,Z3515,(R Z7759 u92 92),Z269⟩,⟨Z1338,(R Z4898 u72 72),Z1338,Z1338⟩,⟨Z2043,(R (R Z5779 u96 96) u112 112),Z2043,Z2043⟩,⟨Z2787,Z6892,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z547 107),Z3733,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1481,(R Z5081 u78 78),Z1481,Z1481⟩,⟨(R u107 Z2232 107),Z6006,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2950,Z7044,Z2950,Z2950⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z3979 u72 72) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1612 87),(R Z5190 u78 78),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6416,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3101 u92 92),Z7415,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3295,Z7603,(R u65 Z118 65)⟩,⟨(R u87 Z1186 87),(R Z4790 u72 72),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 Z1918 109),Z5662,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2666,Z6784,Z2666,Z2666⟩⟩,⟨⟨(R u87 Z345 87),Z3585,Z7779,(R u87 Z345 87)⟩,⟨Z1361,(R Z4932 u112 112),Z1361,Z1361⟩,⟨Z2060,(R Z5809 u112 112),Z2060,Z2060⟩,⟨Z2827,Z6943,Z2827,Z2827⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3795,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1517,(R Z5134 u78 78),Z1517,Z1517⟩,⟨(R u43 Z2248 43),Z6078,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2983,Z7138,Z2983,Z2983⟩⟩,⟨⟨(R Z934 u86 86),(R Z4157 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u16 Z1644 16),Z5267,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2509 113),Z6518,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 Z3151 109),(R Z7450 u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3207,Z7479,(R u1 Z8 1)⟩,⟨Z999,(R Z4578 u96 96),Z999,Z999⟩,⟨Z1775,(R Z5374 u96 96),Z1775,Z1775⟩,⟨(R u113 Z2549 113),Z6597,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z187,Z3357,(R Z7696 u92 92),Z187⟩,⟨Z1290,(R (R Z4861 u72 72) u96 96),Z1290,Z1290⟩,⟨Z1976,Z5726,Z1976,Z1976⟩,⟨(R u113 Z2714 113),(R Z6840 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z466,Z3639,Z7805,Z466⟩,⟨Z1417,(R (R Z5016 u96 96) u112 112),Z1417,Z1417⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5847,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2866 u24 24),(R Z6994 u92 92),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R Z773 u80 80),Z3843,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u22 Z1537 22),(R (R Z5156 u78 78) u96 96),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u109 Z2316 109),Z6198,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3018 43),Z7218,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z35,Z3258,Z7532,Z35⟩,⟨(R u22 Z1050 22),(R (R Z4741 u72 72) u96 96),(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨Z1840,Z5404,Z1840,Z1840⟩,⟨(R u113 Z2605 113),Z6660,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3488,(R Z7738 u92 92),(R u65 Z232 65)⟩,⟨Z1316,(R Z4880 u72 72),Z1316,Z1316⟩,⟨Z1995,(R Z5765 u96 96),Z1995,Z1995⟩,⟨Z2763,Z6868,Z2763,Z2763⟩⟩,⟨⟨Z505,Z3686,Z7850,Z505⟩,⟨Z1433,(R Z5061 u78 78),Z1433,Z1433⟩,⟨Z2205,Z5871,Z2205,Z2205⟩,⟨Z2893,Z7012,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z790 16),Z3876,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1579,(R Z5177 u78 78),Z1579,Z1579⟩,⟨(R u45 Z2334 45),Z6346,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3073,Z7277,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3275,(R Z7591 u92 92),(R u65 Z67 65)⟩,⟨(R u22 Z1115 22),(R (R Z4765 u72 72) u78 78),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1882,(R Z5614 u96 96),Z1882,Z1882⟩,⟨Z2650,Z6727,Z2650,Z2650⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3522,(R Z7765 u92 92),(R (R Z298 u78 78) u86 86)⟩,⟨Z1342,(R Z4902 u72 72),Z1342,Z1342⟩,⟨Z2048,(R Z5783 u96 96),Z2048,Z2048⟩,⟨(R Z2809 u23 23),Z6908,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u107 Z556 107),Z3758,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1497,(R Z5087 u78 78),Z1497,Z1497⟩,⟨(R u107 Z2236 107),Z6032,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2962,Z7076,Z2962,Z2962⟩⟩,⟨⟨Z883,(R (R Z4009 u72 72) u96 96),Z883,Z883⟩,⟨(R u87 Z1616 87),Z5199,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2456,Z6426,Z2456,Z2456⟩,⟨Z3105,Z7420,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z158,(R (R Z3314 u96 96) u112 112),Z7612,Z158⟩,⟨(R u87 Z1193 87),(R Z4795 u72 72),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 Z1931 109),(R Z5669 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2672,Z6789,Z2672,Z2672⟩⟩,⟨⟨Z357,Z3596,Z7784,Z357⟩,⟨Z1368,Z4946,Z1368,Z1368⟩,⟨Z2064,Z5814,Z2064,Z2064⟩,⟨(R u87 Z2833 87),Z6953,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u45 Z634 45),Z3811,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u22 Z1521 22),(R (R Z5138 u78 78) u96 96),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u107 Z2270 107),Z6094,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2987,Z7142,Z2987,Z2987⟩⟩,⟨⟨(R Z958 u23 23),(R Z4214 u96 96),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5272 u96 96) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6542 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3173,Z7454,Z3173,Z3173⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3211,Z7484,(R u65 Z20 65)⟩,⟨Z1009,(R Z4588 u96 96),Z1009,Z1009⟩,⟨Z1781,(R Z5379 u96 96),Z1781,Z1781⟩,⟨(R u113 Z2553 113),Z6612,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3382,Z7701,(R Z192 u72 72)⟩,⟨Z1304,(R (R Z4865 u72 72) u96 96),Z1304,Z1304⟩,⟨Z1983,Z5752,Z1983,Z1983⟩,⟨(R u113 Z2725 113),Z6848,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z477,Z3654,Z7819,Z477⟩,⟨Z1421,Z5027,Z1421,Z1421⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5855 u112 112),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u88 Z2870 88),(R Z6998 u92 92),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u16 Z778 16),Z3854,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1552,(R (R Z5160 u78 78) u112 112),Z1552,Z1552⟩,⟨(R u109 Z2321 109),Z6226,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3035 107),Z7247,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3263,Z7536,(R u1 Z39 1)⟩,⟨(R u87 Z1083 87),(R (R Z4751 u72 72) u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1853,(R Z5411 u112 112),Z1853,Z1853⟩,⟨Z2626,Z6682,Z2626,Z2626⟩⟩,⟨⟨Z247,Z3495,(R Z7742 u92 92),Z247⟩,⟨Z1320,(R Z4885 u72 72),Z1320,Z1320⟩,⟨Z2017,(R Z5770 u96 96),Z2017,Z2017⟩,⟨Z2774,Z6872,Z2774,Z2774⟩⟩,⟨⟨Z509,Z3710,Z509,Z509⟩,⟨Z1437,(R (R Z5068 u78 78) u112 112),Z1437,Z1437⟩,⟨(R u43 Z2222 43),Z5962,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2924 113),Z7023,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z794 16),Z3881,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1588,(R Z5181 u78 78),Z1588,Z1588⟩,⟨(R u45 Z2338 45),Z6366,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3077,Z7402,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3279,(R Z7595 u92 92),(R u65 Z71 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z4772 u72 72),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z1887,Z5628,Z1887,Z1887⟩,⟨Z2654,Z6741,Z2654,Z2654⟩⟩,⟨⟨(R Z321 u23 23),Z3557,Z7771,(R Z321 u23 23)⟩,⟨Z1352,(R Z4908 u78 78),Z1352,Z1352⟩,⟨Z2052,(R Z5787 u96 96),Z2052,Z2052⟩,⟨(R Z2813 u23 23),Z6935,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u16 Z577 16),Z3762,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1506,(R (R Z5122 u78 78) u112 112),Z1506,Z1506⟩,⟨(R u107 Z2240 107),Z6050,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2971,(R Z7097 u92 92),Z2971,Z2971⟩⟩,⟨⟨Z907,(R (R Z4030 u72 72) u112 112),Z907,Z907⟩,⟨Z1626,Z5244,Z1626,Z1626⟩,⟨(R u49 Z2495 49),Z6438,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 Z3134 109),Z7442,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z162,Z3318,Z7619,Z162⟩,⟨Z1254,(R Z4826 u72 72),Z1254,Z1254⟩,⟨Z1947,Z5678,Z1947,Z1947⟩,⟨Z2676,Z6801,Z2676,Z2676⟩⟩,⟨⟨(R u16 Z364 16),Z3609,Z7788,(R u16 Z364 16)⟩,⟨Z1383,(R Z4986 u112 112),Z1383,Z1383⟩,⟨Z2068,Z5827,Z2068,Z2068⟩,⟨Z2842,(R Z6961 u92 92),Z2842,Z2842⟩⟩,⟨⟨(R u109 Z663 109),Z3820,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1525,(R (R Z5143 u78 78) u112 112),Z1525,Z1525⟩,⟨(R u107 Z2277 107),Z6120,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2991,Z7158,Z2991,Z2991⟩⟩,⟨⟨(R u87 Z967 87),(R Z4274 u96 96),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1742,(R Z5276 u96 96),Z1742,Z1742⟩,⟨(R u113 Z2521 113),(R Z6560 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3182,Z7458,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3235,(R Z7491 u92 92),(R u65 Z24 65)⟩,⟨(R u88 Z1022 88),(R Z4700 u112 112),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u107 Z1815 107),Z5383,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),Z6628,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3413,Z7712,(R u1 Z200 1)⟩,⟨Z1308,(R Z4869 u72 72),Z1308,Z1308⟩,⟨Z1987,(R (R Z5756 u96 96) u112 112),Z1987,Z1987⟩,⟨(R u22 Z2743 22),Z6852,(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨Z484,Z3665,Z7826,Z484⟩,⟨Z1425,Z5046,Z1425,Z1425⟩,⟨Z2177,(R Z5863 u112 112),Z2177,Z2177⟩,⟨(R u88 Z2879 88),Z7002,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u16 Z782 16),Z3861,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u96 96),(R (R Z5167 u78 78) u112 112),(R (R (R Z1569 u78 78) u86 86) u96 96),(R (R (R Z1569 u78 78) u86 86) u96 96)⟩,⟨(R u109 Z2325 109),(R Z6312 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3044 107),(R Z7256 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3267,Z7552,(R u1 Z43 1)⟩,⟨(R u22 Z1101 22),(R (R Z4757 u72 72) u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1862,Z5416,Z1862,Z1862⟩,⟨Z2640,Z6698,Z2640,Z2640⟩⟩,⟨⟨(R u22 Z261 22),Z3501,(R Z7753 u92 92),(R u22 Z261 22)⟩,⟨Z1324,(R (R Z4894 u72 72) u112 112),Z1324,Z1324⟩,⟨Z2029,(R (R Z5774 u96 96) u112 112),Z2029,Z2029⟩,⟨(R Z2783 u86 86),Z6880,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u43 Z531 43),Z3716,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1467,(R Z5077 u78 78),Z1467,Z1467⟩,⟨(R u107 Z2227 107),Z5994,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2942,Z7029,Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3885,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1597 u23 23),(R (R Z5186 u78 78) u112 112),(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u109 Z2363 109),Z6406,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3089,Z7410,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3283,Z7599,(R u1 Z100 1)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R Z4781 u72 72),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u45 Z1892 45),(R Z5646 u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2662,Z6758,Z2662,Z2662⟩⟩,⟨⟨Z341,Z3575,Z7775,Z341⟩,⟨(R Z1356 u92 92),(R Z4912 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2056,Z5792,Z2056,Z2056⟩,⟨Z2818,Z6939,Z2818,Z2818⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3769,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1513,(R Z5129 u78 78),Z1513,Z1513⟩,⟨(R u43 Z2244 43),Z6068,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2976,(R Z7128 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R Z930 u86 86),(R Z4084 u96 96),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1632,Z5257,Z1632,Z1632⟩,⟨(R u49 Z2505 49),Z6448,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 Z3143 109),(R Z7446 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z166,Z3324,Z7626,Z166⟩,⟨Z1275,(R (R Z4844 u72 72) u112 112),Z1275,Z1275⟩,⟨Z1962,(R Z5700 u112 112),Z1962,Z1962⟩,⟨Z2681,Z6811,Z2681,Z2681⟩⟩,⟨⟨Z406,Z3616,Z7792,Z406⟩,⟨(R Z1408 u92 92),Z4994,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2078,(R Z5831 u112 112),Z2078,Z2078⟩,⟨Z2848,Z6966,Z2848,Z2848⟩⟩,⟨⟨(R u16 Z683 16),Z3825,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1529,(R (R Z5148 u78 78) u96 96),Z1529,Z1529⟩,⟨(R u45 Z2301 45),Z6148,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2995,Z7169,Z2995,Z2995⟩⟩,⟨⟨(R u87 Z980 87),Z4498,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1755,(R Z5304 u112 112),Z1755,Z1755⟩,⟨(R u49 Z2525 49),Z6580,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3195,Z7464,Z3195,Z3195⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3202,Z7475,(R u1 Z4 1)⟩,⟨Z993,(R (R Z4572 u96 96) u112 112),Z993,Z993⟩,⟨Z1771,Z5360,Z1771,Z1771⟩,⟨(R u49 Z2530 49),Z6590,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z181,Z3351,(R Z7689 u92 92),Z181⟩,⟨Z1284,(R Z4857 u72 72),Z1284,Z1284⟩,⟨Z1972,(R Z5714 u96 96),Z1972,Z1972⟩,⟨(R u113 Z2708 113),Z6830,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3633,Z7797,(R u65 Z449 65)⟩,⟨Z1414,(R Z5007 u112 112),Z1414,Z1414⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z5844 u112 112),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2861,Z6983,Z2861,Z2861⟩⟩,⟨⟨(R u16 Z732 16),Z3830,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u22 Z1534 22),(R (R Z5153 u78 78) u96 96),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 Z2313 109),Z6178,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3005 43),Z7200,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3244,(R Z7527 u92 92),(R u65 Z30 65)⟩,⟨(R u88 Z1034 88),Z4720,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u107 Z1830 107),Z5394,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2602 113),Z6650,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3454,(R Z7735 u92 92),(R u65 Z226 65)⟩,⟨Z1313,(R Z4876 u72 72),Z1313,Z1313⟩,⟨Z1992,(R Z5761 u96 96),Z1992,Z1992⟩,⟨(R u22 Z2754 22),Z6863,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z499,Z3680,Z7841,Z499⟩,⟨Z1430,Z5056,Z1430,Z1430⟩,⟨Z2202,(R Z5868 u112 112),Z2202,Z2202⟩,⟨(R u88 Z2885 88),Z7007,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u16 Z787 16),Z3873,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1575,(R (R Z5173 u78 78) u112 112),Z1575,Z1575⟩,⟨(R u45 Z2331 45),Z6334,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3065,Z7262,Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3272,Z7584,(R u65 Z64 65)⟩,⟨(R u22 Z1112 22),(R (R Z4762 u72 72) u78 78),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1876,Z5606,Z1876,Z1876⟩,⟨Z2647,Z6722,Z2647,Z2647⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3517,(R Z7762 u92 92),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1339,(R Z4899 u72 72),Z1339,Z1339⟩,⟨Z2044,(R (R Z5780 u96 96) u112 112),Z2044,Z2044⟩,⟨Z2792,Z6895,Z2792,Z2792⟩⟩,⟨⟨(R u107 Z548 107),Z3735,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1489,(R (R Z5083 u78 78) u112 112),Z1489,Z1489⟩,⟨(R u107 Z2233 107),Z6007,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2958,Z7069,Z2958,Z2958⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z3980 u72 72) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1613 87),(R Z5191 u78 78),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6418,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3102 u92 92),Z7417,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3301,Z7604,(R u65 Z130 65)⟩,⟨(R u87 Z1188 87),(R Z4791 u72 72),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 Z1924 109),(R Z5665 u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2668,Z6786,Z2668,Z2668⟩⟩,⟨⟨(R u87 Z346 87),Z3589,Z7781,(R u87 Z346 87)⟩,⟨Z1362,Z4939,Z1362,Z1362⟩,⟨Z2061,(R Z5810 u112 112),Z2061,Z2061⟩,⟨(R u87 Z2828 87),Z6945,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3797,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1518,(R Z5135 u78 78),Z1518,Z1518⟩,⟨(R u43 Z2249 43),Z6082,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2984,Z7139,Z2984,Z2984⟩⟩,⟨⟨Z936,(R (R Z4170 u78 78) u112 112),Z936,Z936⟩,⟨(R Z1647 u24 24),(R Z5268 u96 96),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u113 Z2510 113),(R Z6534 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3153,(R Z7451 u92 92),Z3153,Z3153⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3208,Z7481,(R u1 Z9 1)⟩,⟨Z1003,(R Z4580 u96 96),Z1003,Z1003⟩,⟨Z1778,(R Z5375 u96 96),Z1778,Z1778⟩,⟨(R u113 Z2550 113),Z6598,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3359,Z7697,(R Z188 u72 72)⟩,⟨Z1293,(R (R Z4862 u72 72) u96 96),Z1293,Z1293⟩,⟨Z1979,Z5736,Z1979,Z1979⟩,⟨(R u113 Z2718 113),(R Z6842 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z469,Z3641,Z7814,Z469⟩,⟨Z1418,(R Z5017 u96 96),Z1418,Z1418⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5849,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,(R Z6995 u92 92),Z2867,Z2867⟩⟩,⟨⟨(R Z774 u80 80),Z3845,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1538,(R Z5157 u78 78),Z1538,Z1538⟩,⟨(R u109 Z2317 109),Z6206,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3028 107),Z7239,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3260,Z7533,(R u1 Z36 1)⟩,⟨(R u22 Z1051 22),(R (R Z4746 u72 72) u112 112),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1849,Z5405,Z1849,Z1849⟩,⟨(R u113 Z2612 113),Z6674,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3489,(R Z7739 u92 92),(R u65 Z237 65)⟩,⟨Z1317,(R Z4881 u72 72),Z1317,Z1317⟩,⟨Z1996,(R Z5766 u96 96),Z1996,Z1996⟩,⟨Z2768,Z6869,Z2768,Z2768⟩⟩,⟨⟨(R Z506 u78 78),Z3691,Z7851,(R Z506 u78 78)⟩,⟨Z1434,(R (R Z5063 u78 78) u96 96),Z1434,Z1434⟩,⟨Z2206,Z5872,Z2206,Z2206⟩,⟨(R u49 Z2898 49),Z7016,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u16 Z791 16),Z3878,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1582,(R (R Z5178 u78 78) u112 112),Z1582,Z1582⟩,⟨(R u45 Z2335 45),Z6348,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3074,Z7288,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3276,(R Z7592 u92 92),(R u65 Z68 65)⟩,⟨(R (R u22 Z1121 22) u24 24),(R (R Z4766 u72 72) u78 78),(R (R u22 Z1121 22) u24 24),(R (R u22 Z1121 22) u24 24)⟩,⟨Z1884,(R Z5615 u96 96),Z1884,Z1884⟩,⟨Z2651,Z6730,Z2651,Z2651⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z3533,(R Z7767 u92 92),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1343,(R Z4903 u72 72),Z1343,Z1343⟩,⟨Z2049,(R Z5784 u96 96),Z2049,Z2049⟩,⟨(R Z2810 u23 23),Z6911,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u107 Z557 107),Z3759,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1498,(R Z5115 u78 78),Z1498,Z1498⟩,⟨(R u107 Z2237 107),Z6034,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2965,Z7078,Z2965,Z2965⟩⟩,⟨⟨(R u22 Z894 22),(R (R Z4010 u72 72) u96 96),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1617,(R Z5203 u112 112),Z1617,Z1617⟩,⟨(R u49 Z2490 49),Z6428,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 Z3108 45),Z7422,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z159,(R (R Z3315 u96 96) u112 112),Z7613,Z159⟩,⟨(R u87 Z1200 87),(R Z4796 u72 72),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1939,(R Z5670 u96 96),Z1939,Z1939⟩,⟨Z2673,Z6792,Z2673,Z2673⟩⟩,⟨⟨(R u16 Z358 16),Z3598,Z7785,(R u16 Z358 16)⟩,⟨Z1369,Z4949,Z1369,Z1369⟩,⟨Z2065,Z5816,Z2065,Z2065⟩,⟨Z2834,Z6955,Z2834,Z2834⟩⟩,⟨⟨(R u109 Z657 109),Z3813,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1522,(R Z5139 u78 78),Z1522,Z1522⟩,⟨(R u107 Z2271 107),Z6098,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2988,Z7143,Z2988,Z2988⟩⟩,⟨⟨(R Z959 u23 23),(R Z4215 u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5273 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),(R Z6550 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3176,Z7455,Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3220,Z7485,(R u65 Z21 65)⟩,⟨(R Z1014 u24 24),Z4589,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1782,(R Z5380 u96 96),Z1782,Z1782⟩,⟨(R u113 Z2554 113),Z6614,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3388,Z7703,(R Z193 u72 72)⟩,⟨Z1305,(R (R Z4866 u72 72) u96 96),Z1305,Z1305⟩,⟨Z1984,(R Z5753 u96 96),Z1984,Z1984⟩,⟨(R u113 Z2726 113),Z6849,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z478,Z3656,Z7821,Z478⟩,⟨Z1422,Z5036,Z1422,Z1422⟩,⟨Z2155,(R Z5856 u112 112),Z2155,Z2155⟩,⟨(R u88 Z2873 88),(R Z6999 u92 92),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u16 Z779 16),Z3858,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u96 96),(R Z5161 u78 78),(R (R (R Z1566 u78 78) u86 86) u96 96),(R (R (R Z1566 u78 78) u86 86) u96 96)⟩,⟨(R u109 Z2322 109),Z6296,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3037 107),(R Z7248 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3264,Z7538,(R u1 Z40 1)⟩,⟨(R u87 Z1084 87),(R (R Z4752 u72 72) u78 78),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1856,Z5412,Z1856,Z1856⟩,⟨Z2628,Z6688,Z2628,Z2628⟩⟩,⟨⟨(R u22 Z250 22),Z3496,(R Z7744 u92 92),(R u22 Z250 22)⟩,⟨Z1321,(R Z4887 u72 72),Z1321,Z1321⟩,⟨Z2018,(R Z5771 u96 96),Z2018,Z2018⟩,⟨Z2777,Z6873,Z2777,Z2777⟩⟩,⟨⟨(R Z510 u78 78),Z3712,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1438,(R Z5071 u78 78),Z1438,Z1438⟩,⟨(R u43 Z2224 43),Z5978,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2928 113),Z7025,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z795 16),Z3882,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1591,(R (R Z5183 u78 78) u112 112),Z1591,Z1591⟩,⟨(R u45 Z2339 45),Z6372,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3078,Z7405,Z3078,Z3078⟩⟩⟩,⟨⟨⟨Z87,Z3280,(R Z7596 u92 92),Z87⟩,⟨(R u88 (R u87 Z1178 87) 88),(R (R Z4774 u72 72) u96 96),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z1888,Z5629,Z1888,Z1888⟩,⟨Z2659,Z6742,Z2659,Z2659⟩⟩,⟨⟨(R Z323 u23 23),Z3559,Z7772,(R Z323 u23 23)⟩,⟨Z1353,(R Z4909 u78 78),Z1353,Z1353⟩,⟨Z2053,(R Z5788 u96 96),Z2053,Z2053⟩,⟨Z2815,(R Z6936 u92 92),Z2815,Z2815⟩⟩,⟨⟨Z579,Z3763,Z579,Z579⟩,⟨Z1507,(R Z5125 u78 78),Z1507,Z1507⟩,⟨(R u107 Z2241 107),Z6058,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2972,Z7098,Z2972,Z2972⟩⟩,⟨⟨Z923,(R (R Z4031 u72 72) u112 112),Z923,Z923⟩,⟨(R u16 Z1628 16),Z5247,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2496 49),Z6440,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u109 Z3137 109),Z7443,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z163,Z3319,Z7622,Z163⟩,⟨Z1255,(R (R Z4828 u72 72) u96 96),Z1255,Z1255⟩,⟨Z1955,Z5685,Z1955,Z1955⟩,⟨Z2677,Z6802,Z2677,Z2677⟩⟩,⟨⟨Z366,Z3610,Z7789,Z366⟩,⟨Z1385,Z4988,Z1385,Z1385⟩,⟨Z2069,(R Z5828 u112 112),Z2069,Z2069⟩,⟨Z2843,Z6962,Z2843,Z2843⟩⟩,⟨⟨(R u109 Z664 109),Z3821,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1526,(R Z5145 u78 78),Z1526,Z1526⟩,⟨(R u107 Z2278 107),Z6134,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2992,Z7159,Z2992,Z2992⟩⟩,⟨⟨(R u87 Z968 87),(R Z4294 u112 112),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1745,Z5286,Z1745,Z1745⟩,⟨Z2522,(R Z6568 u92 92),Z2522,Z2522⟩,⟨Z3185,Z7459,Z3185,Z3185⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3237,Z7492,(R u65 Z25 65)⟩,⟨Z1025,(R Z4702 u112 112),Z1025,Z1025⟩,⟨(R u107 Z1818 107),(R Z5385 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),Z6630,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3417,Z7726,(R u1 Z206 1)⟩,⟨Z1309,(R (R Z4871 u72 72) u112 112),Z1309,Z1309⟩,⟨Z1988,(R Z5757 u96 96),Z1988,Z1988⟩,⟨(R u22 Z2747 22),Z6853,(R u22 Z2747 22),(R u22 Z2747 22)⟩⟩,⟨⟨Z485,Z3671,Z7829,Z485⟩,⟨Z1426,(R Z5047 u112 112),Z1426,Z1426⟩,⟨Z2178,(R Z5864 u112 112),Z2178,Z2178⟩,⟨Z2880,Z7003,Z2880,Z2880⟩⟩,⟨⟨(R u16 Z783 16),Z3862,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1570 u78 78) u86 86),(R Z5168 u78 78),(R (R Z1570 u78 78) u86 86),(R (R Z1570 u78 78) u86 86)⟩,⟨(R u109 Z2326 109),Z6314,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3045 107),Z7257,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3268,Z7556,(R u1 Z44 1)⟩,⟨(R u22 Z1102 22),(R (R (R Z4758 u72 72) u78 78) u96 96),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1867,Z5417,Z1867,Z1867⟩,⟨Z2642,Z6708,Z2642,Z2642⟩⟩,⟨⟨Z262,Z3503,(R Z7754 u92 92),Z262⟩,⟨Z1325,(R (R Z4895 u72 72) u112 112),Z1325,Z1325⟩,⟨Z2032,(R Z5776 u96 96),Z2032,Z2032⟩,⟨(R Z2784 u86 86),Z6886,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u43 Z532 43),Z3719,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1468,(R (R Z5078 u78 78) u96 96),Z1468,Z1468⟩,⟨(R u107 Z2228 107),Z5996,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2946,Z7030,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3886,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1609 87),(R Z5187 u78 78),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6410 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3092,Z7412,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3284,Z7600,(R u65 Z115 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R Z4782 u72 72),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u45 Z1898 45),Z5651,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2663,Z6779,Z2663,Z2663⟩⟩,⟨⟨(R u87 Z342 87),Z3581,Z7776,(R u87 Z342 87)⟩,⟨Z1358,(R (R Z4916 u78 78) u112 112),Z1358,Z1358⟩,⟨Z2057,Z5795,Z2057,Z2057⟩,⟨(R u87 Z2820 87),Z6940,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z613 u80 80),Z3773,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1514,(R Z5130 u78 78),Z1514,Z1514⟩,⟨(R u43 Z2245 43),Z6070,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2978,(R Z7133 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R Z931 u86 86),(R Z4104 u112 112),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u16 Z1635 16),(R Z5258 u96 96),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2506 113),Z6498,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 Z3145 109),(R Z7447 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z167,Z3325,Z7627,Z167⟩,⟨Z1276,(R Z4845 u72 72),Z1276,Z1276⟩,⟨Z1965,Z5705,Z1965,Z1965⟩,⟨(R u49 Z2682 49),Z6812,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3618,Z7793,(R u1 Z414 1)⟩,⟨(R Z1409 u92 92),(R Z4997 u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2081,Z5833,Z2081,Z2081⟩,⟨Z2851,Z6967,Z2851,Z2851⟩⟩,⟨⟨(R u16 Z685 16),Z3826,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u22 Z1530 22),(R (R Z5149 u78 78) u96 96),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u45 Z2306 45),Z6154,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2996,Z7189,Z2996,Z2996⟩⟩,⟨⟨Z986,Z4502,Z986,Z986⟩,⟨Z1756,(R Z5305 u112 112),Z1756,Z1756⟩,⟨(R u49 Z2526 49),Z6582,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3197,Z7467,Z3197,Z3197⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3205,Z7477,(R u1 Z5 1)⟩,⟨Z997,(R Z4574 u96 96),Z997,Z997⟩,⟨Z1772,(R Z5363 u96 96),Z1772,Z1772⟩,⟨(R u49 Z2531 49),Z6592,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z182,Z3352,(R Z7693 u92 92),Z182⟩,⟨Z1286,(R (R Z4859 u72 72) u96 96),Z1286,Z1286⟩,⟨Z1973,(R Z5715 u96 96),Z1973,Z1973⟩,⟨(R u113 Z2712 113),Z6833,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z455,Z3635,Z7803,Z455⟩,⟨Z1415,(R Z5012 u96 96),Z1415,Z1415⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z5845 u112 112),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨(R Z2864 u24 24),(R Z6992 u92 92),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z764,Z3831,Z764,Z764⟩,⟨Z1535,(R (R Z5154 u78 78) u96 96),Z1535,Z1535⟩,⟨(R u109 Z2314 109),Z6182,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3009 43),Z7201,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3246,(R Z7530 u92 92),(R u65 Z31 65)⟩,⟨(R Z1039 u92 92),(R (R Z4733 u72 72) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1833,Z5396,Z1833,Z1833⟩,⟨(R u113 Z2603 113),Z6656,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3456,(R Z7736 u92 92),(R u65 Z227 65)⟩,⟨Z1314,(R (R Z4878 u72 72) u112 112),Z1314,Z1314⟩,⟨Z1993,(R (R Z5763 u96 96) u112 112),Z1993,Z1993⟩,⟨Z2755,Z6865,Z2755,Z2755⟩⟩,⟨⟨Z500,Z3682,Z7844,Z500⟩,⟨Z1431,(R Z5057 u78 78),Z1431,Z1431⟩,⟨Z2203,Z5869,Z2203,Z2203⟩,⟨(R u88 Z2886 88),Z7008,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u16 Z788 16),Z3874,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1576,(R Z5174 u78 78),Z1576,Z1576⟩,⟨(R u45 Z2332 45),Z6336,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3067,Z7263,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3273,(R Z7588 u92 92),(R u65 Z65 65)⟩,⟨(R u22 Z1113 22),(R (R (R Z4763 u72 72) u78 78) u112 112),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1878,(R Z5611 u96 96),Z1878,Z1878⟩,⟨Z2648,Z6724,Z2648,Z2648⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3519,(R Z7763 u92 92),(R (R Z296 u72 72) u86 86)⟩,⟨Z1340,(R Z4900 u72 72),Z1340,Z1340⟩,⟨Z2046,(R (R Z5781 u96 96) u112 112),Z2046,Z2046⟩,⟨Z2795,Z6897,Z2795,Z2795⟩⟩,⟨⟨(R u107 Z551 107),Z3739,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1490,(R Z5084 u78 78),Z1490,Z1490⟩,⟨(R u107 Z2234 107),Z6008,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2959,(R Z7072 u92 92),Z2959,Z2959⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z3983 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1614,(R Z5192 u78 78),Z1614,Z1614⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6420,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3103 u92 92),Z7418,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨Z139,(R Z3312 u96 96),Z7607,Z139⟩,⟨(R u87 Z1189 87),(R Z4792 u72 72),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 Z1925 109),(R (R Z5667 u96 96) u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2669,Z6787,Z2669,Z2669⟩⟩,⟨⟨Z354,Z3591,Z7782,Z354⟩,⟨Z1365,Z4940,Z1365,Z1365⟩,⟨Z2062,Z5811,Z2062,Z2062⟩,⟨(R u87 Z2831 87),(R Z6949 u92 92),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z618,Z3799,Z618,Z618⟩,⟨Z1519,(R Z5136 u78 78),Z1519,Z1519⟩,⟨(R u43 Z2250 43),Z6086,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2985,Z7140,Z2985,Z2985⟩⟩,⟨⟨Z944,(R (R Z4172 u78 78) u112 112),Z944,Z944⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5269 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6536 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3158,(R Z7452 u92 92),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3209,Z7482,(R u1 Z18 1)⟩,⟨Z1004,(R Z4582 u96 96),Z1004,Z1004⟩,⟨Z1779,(R (R Z5377 u96 96) u112 112),Z1779,Z1779⟩,⟨(R u113 Z2551 113),Z6600,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3373,Z7699,(R Z189 u72 72)⟩,⟨Z1301,(R (R (R Z4863 u72 72) u96 96) u112 112),Z1301,Z1301⟩,⟨Z1981,(R Z5745 u112 112),Z1981,Z1981⟩,⟨(R u113 Z2719 113),(R Z6843 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z471,Z3652,Z7816,Z471⟩,⟨Z1419,(R Z5018 u96 96),Z1419,Z1419⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5850,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2868,(R Z6996 u92 92),Z2868,Z2868⟩⟩,⟨⟨(R Z775 u80 80),Z3847,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u22 Z1539 22),(R Z5158 u78 78),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u109 Z2319 109),Z6214,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3031 107),Z7244,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3261,Z7534,(R u1 Z37 1)⟩,⟨(R Z1068 u23 23),(R Z4747 u72 72),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1850,(R Z5409 u112 112),Z1850,Z1850⟩,⟨(R u113 Z2616 113),Z6676,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3491,(R Z7740 u92 92),(R u65 Z239 65)⟩,⟨Z1318,(R Z4882 u72 72),Z1318,Z1318⟩,⟨Z1997,(R Z5767 u96 96),Z1997,Z1997⟩,⟨Z2771,Z6870,Z2771,Z2771⟩⟩,⟨⟨(R Z507 u78 78),Z3707,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1435,(R Z5065 u78 78),Z1435,Z1435⟩,⟨(R u43 Z2213 43),Z5954,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2902 49),Z7017,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z792 16),Z3879,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1584,(R Z5179 u78 78),Z1584,Z1584⟩,⟨(R u45 Z2336 45),Z6350,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3075,Z7398,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3277,(R Z7593 u92 92),(R u65 Z69 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R Z4767 u72 72) u78 78),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z1885,(R Z5616 u96 96),Z1885,Z1885⟩,⟨Z2652,Z6735,Z2652,Z2652⟩⟩,⟨⟨Z300,Z3553,Z7769,Z300⟩,⟨Z1350,(R Z4904 u78 78),Z1350,Z1350⟩,⟨Z2050,(R Z5785 u96 96),Z2050,Z2050⟩,⟨(R Z2811 u23 23),Z6932,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u107 Z558 107),Z3760,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1499,(R Z5116 u78 78),Z1499,Z1499⟩,⟨(R u107 Z2238 107),Z6044,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2968,Z7081,Z2968,Z2968⟩⟩,⟨⟨(R u22 Z895 22),(R (R Z4011 u72 72) u96 96),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨(R u87 Z1618 87),(R Z5237 u96 96),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2491 49),Z6430,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u45 Z3115 45),(R Z7434 u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z3316 u96 96) u112 112),Z7617,Z160⟩,⟨(R u88 (R u87 Z1234 87) 88),(R Z4797 u72 72),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z1943,(R Z5671 u96 96),Z1943,Z1943⟩,⟨Z2674,Z6797,Z2674,Z2674⟩⟩,⟨⟨Z360,Z3599,Z7786,Z360⟩,⟨Z1371,(R Z4981 u96 96),Z1371,Z1371⟩,⟨Z2066,Z5819,Z2066,Z2066⟩,⟨Z2840,Z6958,Z2840,Z2840⟩⟩,⟨⟨(R u109 Z659 109),Z3816,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1523,(R Z5140 u78 78),Z1523,Z1523⟩,⟨(R u107 Z2272 107),Z6112,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2989,Z7144,Z2989,Z2989⟩⟩,⟨⟨Z960,(R Z4216 u96 96),Z960,Z960⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5274 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6552 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3179,Z7456,Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3232,Z7487,(R u65 Z22 65)⟩,⟨(R u88 Z1016 88),(R Z4694 u112 112),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1784,(R Z5381 u96 96),Z1784,Z1784⟩,⟨(R u113 Z2555 113),Z6616,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,Z3390,Z7704,Z194⟩,⟨Z1306,(R (R Z4867 u72 72) u96 96),Z1306,Z1306⟩,⟨Z1985,(R Z5754 u96 96),Z1985,Z1985⟩,⟨Z2731,Z6850,Z2731,Z2731⟩⟩,⟨⟨Z480,Z3658,Z7822,Z480⟩,⟨Z1423,(R Z5037 u112 112),Z1423,Z1423⟩,⟨Z2175,Z5861,Z2175,Z2175⟩,⟨(R u88 Z2875 88),(R Z7000 u92 92),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u16 Z780 16),Z3859,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z1567 u86 86) u96 96),(R Z5163 u78 78),(R (R Z1567 u86 86) u96 96),(R (R Z1567 u86 86) u96 96)⟩,⟨(R u109 Z2323 109),Z6298,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3041 107),(R Z7253 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3265,Z7546,(R u1 Z41 1)⟩,⟨(R Z1093 u86 86),(R (R Z4755 u72 72) u78 78),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1858,Z5413,Z1858,Z1858⟩,⟨Z2636,Z6690,Z2636,Z2636⟩⟩,⟨⟨Z251,Z3498,(R Z7748 u92 92),Z251⟩,⟨Z1322,(R Z4888 u72 72),Z1322,Z1322⟩,⟨Z2020,(R Z5772 u96 96),Z2020,Z2020⟩,⟨Z2781,Z6874,Z2781,Z2781⟩⟩,⟨⟨(R Z511 u78 78),Z3713,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1439,(R Z5075 u78 78),Z1439,Z1439⟩,⟨(R u43 Z2225 43),Z5986,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2934 113),Z7026,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z796 16),Z3883,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1593 u23 23),(R (R Z5184 u78 78) u112 112),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2360 109),Z6384,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3079,Z7406,Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3281,Z7597,(R u1 Z89 1)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R Z4779 u72 72) u112 112),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z1889,(R Z5644 u112 112),Z1889,Z1889⟩,⟨Z2660,Z6747,Z2660,Z2660⟩⟩,⟨⟨(R Z326 u23 23),Z3572,Z7773,(R Z326 u23 23)⟩,⟨(R Z1354 u92 92),(R Z4910 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2054,Z5789,Z2054,Z2054⟩,⟨Z2816,Z6937,Z2816,Z2816⟩⟩,⟨⟨(R u16 Z582 16),Z3765,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1509,(R Z5127 u78 78),Z1509,Z1509⟩,⟨Z2242,(R Z6062 u92 92),Z2242,Z2242⟩,⟨Z2973,Z7103,Z2973,Z2973⟩⟩,⟨⟨Z924,(R (R Z4032 u72 72) u112 112),Z924,Z924⟩,⟨Z1629,(R Z5248 u96 96),Z1629,Z1629⟩,⟨(R u49 Z2499 49),Z6442,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 Z3139 109),(R Z7444 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z164,Z3320,Z7623,Z164⟩,⟨Z1266,(R (R Z4833 u72 72) u112 112),Z1266,Z1266⟩,⟨Z1956,Z5689,Z1956,Z1956⟩,⟨Z2679,(R Z6808 u92 92),Z2679,Z2679⟩⟩,⟨⟨(R u16 Z368 16),Z3613,Z7790,(R u16 Z368 16)⟩,⟨Z1401,(R Z4992 u96 96),Z1401,Z1401⟩,⟨Z2072,(R Z5829 u112 112),Z2072,Z2072⟩,⟨Z2845,Z6963,Z2845,Z2845⟩⟩,⟨⟨(R Z665 u78 78),Z3823,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u22 Z1527 22),(R Z5146 u78 78),(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨(R u45 Z2299 45),Z6136,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2993,Z7160,Z2993,Z2993⟩⟩,⟨⟨(R u87 Z969 87),(R Z4474 u96 96),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1752,Z5288,Z1752,Z1752⟩,⟨(R u49 Z2523 49),Z6572,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3186,Z7460,Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3239,Z7513,(R u65 Z26 65)⟩,⟨(R u88 Z1027 88),(R Z4708 u112 112),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u107 Z1819 107),Z5387,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),Z6632,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3418,Z7728,(R u1 Z213 1)⟩,⟨Z1310,(R Z4872 u72 72),Z1310,Z1310⟩,⟨Z1989,(R Z5758 u96 96),Z1989,Z1989⟩,⟨Z2748,Z6854,Z2748,Z2748⟩⟩,⟨⟨Z488,Z3672,Z7833,Z488⟩,⟨Z1427,(R Z5049 u112 112),Z1427,Z1427⟩,⟨Z2180,(R Z5865 u112 112),Z2180,Z2180⟩,⟨(R u88 Z2881 88),Z7004,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u16 Z784 16),Z3863,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u96 96),(R Z5169 u78 78),(R (R (R Z1571 u78 78) u86 86) u96 96),(R (R (R Z1571 u78 78) u86 86) u96 96)⟩,⟨(R u109 Z2327 109),Z6316,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3047,Z7259,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3269,Z7557,(R u1 Z45 1)⟩,⟨(R u22 Z1103 22),(R (R Z4759 u72 72) u78 78),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1870,Z5590,Z1870,Z1870⟩,⟨Z2643,Z6712,Z2643,Z2643⟩⟩,⟨⟨(R u22 Z263 22),Z3505,(R Z7755 u92 92),(R u22 Z263 22)⟩,⟨Z1326,(R (R Z4896 u72 72) u112 112),Z1326,Z1326⟩,⟨Z2035,(R Z5777 u96 96),Z2035,Z2035⟩,⟨(R Z2785 u86 86),Z6888,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u107 Z542 107),Z3721,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1471,(R Z5079 u78 78),Z1471,Z1471⟩,⟨(R u107 Z2229 107),Z6000,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2947,Z7033,Z2947,Z2947⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z3977 u72 72) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1610,(R Z5188 u78 78),Z1610,Z1610⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6412 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3099,(R Z7413 u92 92),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3291,Z7601,(R u65 Z116 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z4786 u72 72),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u45 Z1899 45),(R Z5653 u96 96),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2664,Z6780,Z2664,Z2664⟩⟩,⟨⟨(R u87 Z343 87),Z3582,Z7777,(R u87 Z343 87)⟩,⟨(R Z1359 u92 92),(R Z4917 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2058,Z5798,Z2058,Z2058⟩,⟨(R u87 Z2822 87),Z6941,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3793,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1515,(R Z5132 u78 78),Z1515,Z1515⟩,⟨(R u43 Z2246 43),Z6072,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2979,(R Z7136 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R Z932 u86 86),(R (R Z4150 u78 78) u96 96),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1638,(R Z5263 u112 112),Z1638,Z1638⟩,⟨(R u113 Z2507 113),Z6506,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 Z3147 109),(R Z7448 u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z175,Z3326,Z7629,Z175⟩,⟨Z1278,(R (R Z4849 u72 72) u96 96),Z1278,Z1278⟩,⟨Z1966,(R Z5711 u96 96),Z1966,Z1966⟩,⟨(R u49 Z2688 49),Z6813,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3619,Z7794,(R u65 Z437 65)⟩,⟨(R Z1410 u92 92),Z4999,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2087,Z5834,Z2087,Z2087⟩,⟨Z2852,Z6968,Z2852,Z2852⟩⟩,⟨⟨Z688,Z3827,Z688,Z688⟩,⟨Z1531,(R (R Z5150 u78 78) u96 96),Z1531,Z1531⟩,⟨(R u45 Z2309 45),Z6156,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2997,Z7191,Z2997,Z2997⟩⟩,⟨⟨Z989,(R (R Z4569 u96 96) u112 112),Z989,Z989⟩,⟨Z1768,Z5307,Z1768,Z1768⟩,⟨(R u49 Z2527 49),Z6584,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3198,Z7468,Z3198,Z3198⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3206,Z7478,(R u1 Z7 1)⟩,⟨Z998,(R Z4576 u96 96),Z998,Z998⟩,⟨Z1774,(R Z5373 u96 96),Z1774,Z1774⟩,⟨(R u49 Z2532 49),Z6594,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z183,Z3353,(R Z7695 u92 92),Z183⟩,⟨Z1287,(R (R Z4860 u72 72) u96 96),Z1287,Z1287⟩,⟨Z1975,(R Z5716 u96 96),Z1975,Z1975⟩,⟨(R u113 Z2713 113),(R Z6839 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,Z3637,Z7804,Z459⟩,⟨Z1416,(R Z5015 u96 96),Z1416,Z1416⟩,⟨(R (R Z2101 u72 72) u112 112),(R Z5846 u112 112),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨(R Z2865 u24 24),(R Z6993 u92 92),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R Z772 u80 80),Z3842,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u22 Z1536 22),(R (R Z5155 u78 78) u96 96),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u109 Z2315 109),(R Z6194 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3011 43),(R Z7217 u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3252,Z7531,(R u65 Z34 65)⟩,⟨Z1042,(R Z4734 u72 72),Z1042,Z1042⟩,⟨Z1837,(R Z5398 u112 112),Z1837,Z1837⟩,⟨(R u113 Z2604 113),Z6658,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3458,(R Z7737 u92 92),(R u65 Z231 65)⟩,⟨Z1315,(R Z4879 u72 72),Z1315,Z1315⟩,⟨Z1994,(R Z5764 u96 96),Z1994,Z1994⟩,⟨Z2762,Z6867,Z2762,Z2762⟩⟩,⟨⟨Z501,Z3683,Z7845,Z501⟩,⟨Z1432,(R Z5060 u78 78),Z1432,Z1432⟩,⟨Z2204,Z5870,Z2204,Z2204⟩,⟨Z2887,Z7010,Z2887,Z2887⟩⟩,⟨⟨(R u16 Z789 16),Z3875,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1578,(R Z5176 u78 78),Z1578,Z1578⟩,⟨(R u45 Z2333 45),Z6340,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3070,Z7264,Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3274,(R Z7590 u92 92),(R u65 Z66 65)⟩,⟨(R u22 Z1114 22),(R (R Z4764 u72 72) u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1879,(R (R Z5612 u96 96) u112 112),Z1879,Z1879⟩,⟨Z2649,Z6725,Z2649,Z2649⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z3521,(R Z7764 u92 92),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1341,(R Z4901 u72 72),Z1341,Z1341⟩,⟨Z2047,(R (R Z5782 u96 96) u112 112),Z2047,Z2047⟩,⟨Z2808,(R Z6907 u92 92),Z2808,Z2808⟩⟩,⟨⟨(R u107 Z554 107),Z3756,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1493,(R Z5085 u78 78),Z1493,Z1493⟩,⟨(R u107 Z2235 107),Z6014,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2960,Z7073,Z2960,Z2960⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z3986 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1615 87),(R Z5198 u96 96),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u16 Z2455 16),Z6422,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R Z3104 u92 92),Z7419,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3313 u96 96) u112 112),Z7608,Z141⟩,⟨(R u87 Z1190 87),(R (R Z4794 u72 72) u112 112),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 Z1930 109),(R Z5668 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2671,Z6788,Z2671,Z2671⟩⟩,⟨⟨(R u16 Z355 16),Z3593,Z7783,(R u16 Z355 16)⟩,⟨Z1366,(R Z4942 u96 96),Z1366,Z1366⟩,⟨Z2063,Z5813,Z2063,Z2063⟩,⟨(R u87 Z2832 87),Z6950,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u45 Z628 45),Z3800,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1520,(R Z5137 u78 78),Z1520,Z1520⟩,⟨(R u43 Z2252 43),Z6088,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2986,Z7141,Z2986,Z2986⟩⟩,⟨⟨(R Z957 u23 23),(R Z4174 u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5270 u96 96),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6540 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3171,Z7453,Z3171,Z3171⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3210,Z7483,(R u65 Z19 65)⟩,⟨Z1005,(R Z4586 u96 96),Z1005,Z1005⟩,⟨Z1780,(R Z5378 u96 96),Z1780,Z1780⟩,⟨(R u113 Z2552 113),Z6608,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3375,Z7700,(R Z190 u72 72)⟩,⟨Z1302,(R (R Z4864 u72 72) u96 96),Z1302,Z1302⟩,⟨Z1982,Z5750,Z1982,Z1982⟩,⟨(R u113 Z2720 113),(R Z6844 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z475,Z3653,Z7818,Z475⟩,⟨Z1420,Z5021,Z1420,Z1420⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5854 u112 112),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2869,(R Z6997 u92 92),Z2869,Z2869⟩⟩,⟨⟨Z776,Z3848,Z776,Z776⟩,⟨Z1542,(R Z5159 u78 78),Z1542,Z1542⟩,⟨(R u109 Z2320 109),Z6218,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3033 107),Z7246,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3262,Z7535,(R u1 Z38 1)⟩,⟨(R u87 Z1082 87),(R Z4749 u72 72),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1851,(R Z5410 u112 112),Z1851,Z1851⟩,⟨(R u113 Z2617 113),Z6680,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,Z3493,(R Z7741 u92 92),Z244⟩,⟨Z1319,(R (R Z4884 u72 72) u112 112),Z1319,Z1319⟩,⟨Z2006,(R (R Z5769 u96 96) u112 112),Z2006,Z2006⟩,⟨Z2772,Z6871,Z2772,Z2772⟩⟩,⟨⟨(R Z508 u78 78),Z3708,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1436,(R Z5066 u78 78),Z1436,Z1436⟩,⟨(R u43 Z2214 43),Z5956,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2921 113),Z7022,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z793 16),Z3880,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1585,(R Z5180 u78 78),Z1585,Z1585⟩,⟨(R u45 Z2337 45),(R Z6364 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3076,(R Z7401 u92 92),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3278,(R Z7594 u92 92),(R u65 Z70 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z4771 u72 72),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z1886,Z5622,Z1886,Z1886⟩,⟨Z2653,Z6739,Z2653,Z2653⟩⟩,⟨⟨Z309,Z3555,Z7770,Z309⟩,⟨Z1351,(R Z4905 u78 78),Z1351,Z1351⟩,⟨Z2051,(R Z5786 u96 96),Z2051,Z2051⟩,⟨(R Z2812 u23 23),Z6933,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z565,Z3761,Z565,Z565⟩,⟨Z1503,(R (R Z5117 u78 78) u96 96),Z1503,Z1503⟩,⟨(R u107 Z2239 107),Z6046,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2970,Z7086,Z2970,Z2970⟩⟩,⟨⟨(R u22 Z901 22),(R (R Z4012 u72 72) u96 96),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R Z1621 u96 96),(R Z5242 u112 112),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2493 49),Z6434,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u45 Z3121 45),Z7435,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z161,Z3317,Z7618,Z161⟩,⟨(R (R u88 (R (R Z1253 u72 72) u86 86) 88) u96 96),(R Z4798 u72 72),(R (R u88 (R (R Z1253 u72 72) u86 86) 88) u96 96),(R (R u88 (R (R Z1253 u72 72) u86 86) 88) u96 96)⟩,⟨Z1944,Z5672,Z1944,Z1944⟩,⟨Z2675,Z6800,Z2675,Z2675⟩⟩,⟨⟨(R u16 Z362 16),Z3601,Z7787,(R u16 Z362 16)⟩,⟨Z1374,Z4985,Z1374,Z1374⟩,⟨Z2067,(R Z5823 u112 112),Z2067,Z2067⟩,⟨Z2841,Z6960,Z2841,Z2841⟩⟩,⟨⟨(R u109 Z660 109),Z3818,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u22 Z1524 22),(R Z5141 u78 78),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u107 Z2276 107),Z6118,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2990,Z7152,Z2990,Z2990⟩⟩,⟨⟨(R Z962 u23 23),(R Z4236 u112 112),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1731,(R Z5275 u96 96),Z1731,Z1731⟩,⟨(R u113 Z2517 113),(R Z6554 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3181,Z7457,Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3234,Z7488,(R u65 Z23 65)⟩,⟨(R u88 Z1021 88),(R Z4696 u112 112),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u43 Z1789 43),Z5382,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),Z6620,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3412,Z7708,(R u1 Z195 1)⟩,⟨Z1307,(R Z4868 u72 72),Z1307,Z1307⟩,⟨Z1986,(R Z5755 u96 96),Z1986,Z1986⟩,⟨Z2734,Z6851,Z2734,Z2734⟩⟩,⟨⟨Z483,Z3660,Z7823,Z483⟩,⟨Z1424,Z5043,Z1424,Z1424⟩,⟨Z2176,Z5862,Z2176,Z2176⟩,⟨(R u88 Z2876 88),Z7001,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u16 Z781 16),Z3860,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z5166 u78 78),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u109 Z2324 109),(R Z6310 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3042 107),(R Z7255 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3266,Z7551,(R u1 Z42 1)⟩,⟨(R u22 Z1100 22),(R (R Z4756 u72 72) u78 78),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1859,Z5415,Z1859,Z1859⟩,⟨Z2637,Z6694,Z2637,Z2637⟩⟩,⟨⟨(R u22 Z259 22),Z3500,(R Z7750 u92 92),(R u22 Z259 22)⟩,⟨Z1323,(R (R Z4889 u72 72) u112 112),Z1323,Z1323⟩,⟨Z2021,(R Z5773 u96 96),Z2021,Z2021⟩,⟨(R Z2782 u86 86),Z6877,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u43 Z522 43),Z3715,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1466,(R Z5076 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2226 107),(R Z5990 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2937 113),Z7027,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z797 16),Z3884,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1594 u23 23),(R (R Z5185 u78 78) u112 112),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2361 109),Z6386,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3080,Z7407,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3282,Z7598,(R u1 Z91 1)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R Z4780 u72 72),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z1890,(R Z5645 u112 112),Z1890,Z1890⟩,⟨Z2661,Z6755,Z2661,Z2661⟩⟩,⟨⟨(R u87 Z340 87),Z3574,Z7774,(R u87 Z340 87)⟩,⟨(R Z1355 u92 92),(R (R Z4911 u78 78) u96 96),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2055,(R Z5791 u112 112),Z2055,Z2055⟩,⟨(R u87 Z2817 87),Z6938,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z606,Z3767,Z606,Z606⟩,⟨Z1510,(R (R Z5128 u78 78) u96 96),Z1510,Z1510⟩,⟨(R u43 Z2243 43),Z6066,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2975,Z7119,Z2975,Z2975⟩⟩,⟨⟨Z929,(R Z4082 u96 96),Z929,Z929⟩,⟨(R u16 Z1631 16),Z5255,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2500 49),Z6446,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u109 Z3141 109),(R Z7445 u92 92),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z165,Z3322,Z7625,Z165⟩,⟨Z1267,(R (R Z4839 u72 72) u96 96),Z1267,Z1267⟩,⟨Z1959,(R Z5698 u112 112),Z1959,Z1959⟩,⟨Z2680,Z6809,Z2680,Z2680⟩⟩,⟨⟨(R u16 Z371 16),Z3614,Z7791,(R u16 Z371 16)⟩,⟨(R Z1407 u92 92),Z4993,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2076,(R Z5830 u112 112),Z2076,Z2076⟩,⟨Z2846,Z6965,Z2846,Z2846⟩⟩,⟨⟨(R u16 Z682 16),Z3824,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u22 Z1528 22),(R Z5147 u78 78),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u45 Z2300 45),Z6140,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2994,Z7162,Z2994,Z2994⟩⟩,⟨⟨(R u87 Z979 87),(R Z4494 u112 112),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1754,(R Z5303 u112 112),Z1754,Z1754⟩,⟨(R u49 Z2524 49),Z6574,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3189,Z7462,Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3241,(R Z7522 u92 92),(R u65 Z28 65)⟩,⟨(R u88 Z1028 88),Z4714,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u107 Z1827 107),Z5388,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),Z6638,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3451,(R Z7733 u92 92),(R u65 Z221 65)⟩,⟨Z1311,(R Z4874 u72 72),Z1311,Z1311⟩,⟨Z1990,(R Z5759 u96 96),Z1990,Z1990⟩,⟨(R u22 Z2749 22),Z6855,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z489,Z3675,Z7836,Z489⟩,⟨Z1428,(R Z5050 u112 112),Z1428,Z1428⟩,⟨Z2195,(R Z5866 u112 112),Z2195,Z2195⟩,⟨(R u88 Z2882 88),Z7005,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u16 Z785 16),Z3866,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1572,(R Z5170 u78 78),Z1572,Z1572⟩,⟨(R u109 Z2328 109),Z6320,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3052,Z7260,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3270,Z7563,(R u65 Z62 65)⟩,⟨(R u22 Z1104 22),(R (R Z4760 u72 72) u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1873,(R Z5598 u96 96),Z1873,Z1873⟩,⟨Z2645,Z6716,Z2645,Z2645⟩⟩,⟨⟨(R u22 Z267 22),Z3506,(R Z7758 u92 92),(R u22 Z267 22)⟩,⟨Z1327,(R (R Z4897 u72 72) u112 112),Z1327,Z1327⟩,⟨Z2041,(R Z5778 u96 96),Z2041,Z2041⟩,⟨(R Z2786 u86 86),(R Z6891 u92 92),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u107 Z545 107),Z3722,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1477,(R Z5080 u78 78),Z1477,Z1477⟩,⟨(R u107 Z2230 107),Z6005,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2949,Z7036,Z2949,Z2949⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z3978 u72 72) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1611,(R Z5189 u78 78),Z1611,Z1611⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6414,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3100 u92 92),Z7414,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3292,Z7602,(R u65 Z117 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z4789 u72 72) u96 96),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z1913,(R Z5658 u112 112),Z1913,Z1913⟩,⟨Z2665,(R Z6783 u92 92),Z2665,Z2665⟩⟩,⟨⟨Z344,Z3583,Z7778,Z344⟩,⟨Z1360,(R Z4927 u96 96),Z1360,Z1360⟩,⟨Z2059,(R Z5808 u112 112),Z2059,Z2059⟩,⟨(R u87 Z2823 87),Z6942,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z615 u92 92),Z3794,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1516,(R (R Z5133 u78 78) u112 112),Z1516,Z1516⟩,⟨(R u43 Z2247 43),Z6074,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2982,Z7137,Z2982,Z2982⟩⟩,⟨⟨Z933,(R (R Z4152 u78 78) u96 96),Z933,Z933⟩,⟨(R u16 Z1641 16),Z5265,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2508 113),Z6514,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 Z3150 109),(R Z7449 u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z176,Z3333,Z7632,Z176⟩,⟨Z1281,(R Z4851 u72 72),Z1281,Z1281⟩,⟨Z1967,(R (R Z5712 u96 96) u112 112),Z1967,Z1967⟩,⟨(R u49 Z2694 49),Z6814,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3620,Z7795,(R u65 Z440 65)⟩,⟨(R Z1411 u92 92),(R Z5002 u96 96),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2096 u112 112),Z5837,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2854,Z6970,Z2854,Z2854⟩⟩,⟨⟨Z696,Z3828,Z696,Z696⟩,⟨Z1532,(R (R Z5151 u78 78) u96 96),Z1532,Z1532⟩,⟨(R u45 Z2310 45),Z6160,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2998,(R Z7192 u92 92),Z2998,Z2998⟩⟩,⟨⟨Z991,(R (R Z4570 u96 96) u112 112),Z991,Z991⟩,⟨Z1769,(R Z5342 u96 96),Z1769,Z1769⟩,⟨(R u49 Z2528 49),Z6586,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3199,Z7473,Z3199,Z3199⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34535 ok34535)
