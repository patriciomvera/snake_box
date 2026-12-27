import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s23752 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 10994736881380117200906) (lf 6420223629252828135454) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99135754527527676485861384) (lf 1080966173472718906) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726059) (lf 9445804925813288452156) (lf 15906726059) (lf 15906726059))) (node (node (lf 1138699) (lf 1008913529116033048) (lf 1138699) (lf 1138699)) (node (lf 131403384971407) (lf 8855392005370522796062) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583965261) (lf 6936714436824497684488) (lf 7583965261) (lf 7583965261)) (lf 111225344864161882050265136)) (node (node (lf 3691241495) (lf 109964249595956) (lf 3691241495) (lf 3691241495)) (node (lf 30239992635415) (lf 123156845822004) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272217) (lf 7674638249566820237332) (lf 15101272217) (lf 15101272217)) (lf 16846315707)) (node (node (lf 10773348927598900822020) (lf 6715371531134182948888) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 69823216705583) (lf 9371900848231422787630) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990851) (lf 8560226090190170095654) (lf 1990851) (lf 1990851)) (lf 3260711))) (node (node (node (lf 1335435) (lf 3178861) (lf 1335435) (lf 1335435)) (node (lf 12684992683) (lf 927836091842150430) (lf 12684992683) (lf 12684992683)) (node (lf 1663051) (lf 8855446073854818779212) (lf 1663051) (lf 1663051)) (lf 1080994218402152620)) (node (node (lf 1679533) (lf 927848736225869854) (lf 1679533) (lf 1679533)) (node (lf 132503030849709) (lf 954857690277511208) (lf 132503030849709) (lf 132503030849709)) (node (lf 942163) (lf 801715504221143048) (lf 942163) (lf 942163)) (lf 132507057660081)) (node (node (lf 84122774184073) (lf 1080971125167358006) (lf 84122774184073) (lf 84122774184073)) (node (lf 1107989974220062870) (lf 1008908582655885370) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1663131) (lf 6936723459416915230756) (lf 1663131) (lf 1663131)) (lf 115457138711704186097745982)) (node (node (lf 100616656707719) (lf 1080958478770372632) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819226783) (lf 927851479636181044) (lf 12819226783) (lf 12819226783)) (node (lf 16443580645) (lf 846773490995888176) (lf 16443580645) (lf 16443580645)) (lf 3277107))) (node (node (node (lf 1220741) (lf 3178869) (lf 1220741) (lf 1220741)) (node (lf 61026184060971) (lf 900806791724957726) (lf 61026184060971) (lf 61026184060971)) (node (lf 14832771277) (lf 9372026976508780085344) (lf 14832771277) (lf 14832771277)) (lf 132507192058063)) (node (node (lf 927837191354310794) (lf 1144006675268616232) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1089973376620322978) (lf 1008898681950601256) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 729159) (lf 9002947931467330224136) (lf 729159) (lf 729159)) (lf 68727329415221)) (node (node (lf 1548443) (lf 954876383787122766) (lf 1548443) (lf 1548443)) (node (lf 94905178124558541550665770) (lf 1144030865128407124) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826911) (lf 1098968476816965668) (lf 1826911) (lf 1826911)) (lf 17249067249)) (node (node (lf 57727649128487) (lf 1080947480969248792) (lf 57727649128487) (lf 57727649128487)) (node (lf 17181425840) (lf 131949717749812) (lf 17181425840) (lf 17181425840)) (node (lf 16577798375) (lf 8781496953679609561138) (lf 16577798375) (lf 16577798375)) (lf 3195197))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 7822257243650597011486) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092566125265038) (lf 122607358115888) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 70926084202605)) (node (node (lf 10134659219) (lf 131954482970736) (lf 10134659219) (lf 10134659219)) (node (lf 64325524332597) (lf 8855446054063609479208) (lf 64325524332597) (lf 64325524332597)) (node (lf 2023623) (lf 8781505941087655018510) (lf 2023623) (lf 2023623)) (lf 16577896681)) (node (node (lf 6509813785) (lf 139648916504700) (lf 6509813785) (lf 6509813785)) (node (lf 9224227824150619963546) (lf 8855256906177794457646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 846767993437749286) (lf 876645) (lf 876645)) (lf 3293461)) (node (node (lf 97318121824393) (lf 900803496679899160) (lf 97318121824393) (lf 97318121824393)) (node (lf 7822338331541218279556) (lf 8855392018564662329398) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175145189) (lf 1071961172301299768) (lf 16175145189) (lf 16175145189)) (lf 3359055)))) (node (node (node (node (lf 155655) (lf 3473761) (lf 155655) (lf 155655)) (node (lf 129205167038635) (lf 7527028273677414498334) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035269) (lf 8265060189303468556360) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846250155) (lf 8781713142954398154832) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171595) (lf 1144021517937393688) (lf 1171595) (lf 1171595)) (node (lf 131404458745999) (lf 1008893186271871006) (lf 131404458745999) (lf 131404458745999)) (node (lf 7584096337) (lf 747672308692598792) (lf 7584096337) (lf 7584096337)) (lf 132507192107241)) (node (node (lf 12282175639) (lf 116561319460916) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730989123407855638) (lf 837769597792239670) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007709) (lf 9002812830075578630164) (lf 1007709) (lf 1007709)) (lf 70926889558077)) (node (node (lf 8412490009117514285188) (lf 8855193843688383250456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216672799) (lf 1080959576402952238) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876069) (lf 846770192461004842) (lf 1876069) (lf 1876069)) (lf 3195179))) (node (node (node (lf 7158066364012550996100) (lf 3342701) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12685025453) (lf 94568604205086) (lf 12685025453) (lf 12685025453)) (node (lf 15772278987) (lf 1144026463994871884) (lf 15772278987) (lf 15772278987)) (lf 1080994217999302828)) (node (node (lf 5301854223) (lf 1080971123556745246) (lf 5301854223) (lf 5301854223)) (node (lf 132503030833321) (lf 1144008874627416104) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728659) (lf 936823494652919816) (lf 1728659) (lf 1728659)) (lf 8892402629997261095088)) (node (node (lf 118757524684936) (lf 927848738104918074) (lf 118757524684936) (lf 118757524684936)) (node (lf 31339638497305) (lf 918844286689706056) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321749) (lf 7674638258362913259556) (lf 6510321749) (lf 6510321749)) (lf 9445881521099734106334)) (node (node (lf 6715398561535624495238) (lf 6715398552731947221016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 105015911243935) (lf 927853678659469364) (lf 105015911243935) (lf 105015911243935)) (node (lf 15906676933) (lf 7674728336952530599984) (lf 15906676933) (lf 15906676933)) (lf 3424567))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 34637904994319) (lf 1008893184392462366) (lf 34637904994319) (lf 34637904994319)) (node (lf 15906611405) (lf 1004417075240370184) (lf 15906611405) (lf 15906611405)) (lf 140203773485263)) (node (node (lf 3288457225) (lf 11544059956) (lf 3288457225) (lf 3288457225)) (node (lf 33538930286643) (lf 6863008542915004121128) (lf 33538930286643) (lf 33538930286643)) (node (lf 974919) (lf 7674593210272011567118) (lf 974919) (lf 974919)) (lf 16443662549)) (node (node (lf 120958896783508) (lf 1144027568137027662) (lf 120958896783508) (lf 120958896783508)) (node (lf 103916399648923) (lf 131952939073648) (lf 103916399648923) (lf 103916399648923)) (node (lf 778271) (lf 8560136017098110894116) (lf 778271) (lf 778271)) (lf 2105569)) (node (node (lf 31339370061861) (lf 7527091320773662916632) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630403) (lf 8264979114614571089974) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 9445588747533616136242) (lf 16577781927) (lf 16577781927)) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 878288798956634136) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403519221931) (lf 9371783745845017919518) (lf 131403519221931) (lf 131403519221931)) (node (lf 62127843434573) (lf 1153024867290570812) (lf 62127843434573) (lf 62127843434573)) (lf 62129856913457)) (node (node (lf 1220629) (lf 139651064365182) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 9372026945722454507560) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777753) (lf 8707800029585975410702) (lf 1777753) (lf 1777753)) (lf 140753999134952)) (node (node (lf 319523) (lf 6420178589958019465240) (lf 319523) (lf 319523)) (node (lf 1423205656064114740) (lf 8264979110216524578862) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 106994141370981130044981282) (lf 1071947978161717286) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473695)) (node (node (lf 128104984289445) (lf 918817895189413912) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630279) (lf 9371954895824997842998) (lf 1630279) (lf 1630279)) (node (lf 16175145129) (lf 9002866895261339729980) (lf 16175145129) (lf 16175145129)) (lf 3490127)))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 1204357) (lf 1204357)) (node (lf 8633913990596238000266) (lf 756691607138664478) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107668971721) (lf 1008916276016054344) (lf 128107668971721) (lf 128107668971721)) (lf 68727060930661)) (node (node (lf 10403045515) (lf 107213927727134) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959233624260750) (lf 1144001175227432990) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353743) (lf 9445480638052814864392) (lf 132506252353743) (lf 132506252353743)) (lf 141303419363561)) (node (node (lf 12282224791) (lf 131954482479156) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 1008906383632629814) (lf 105015642841239) (lf 105015642841239)) (node (lf 1007643) (lf 936830091722686484) (lf 1007643) (lf 1007643)) (lf 114852675792889672658419772)) (node (node (lf 30239724216359) (lf 94568200962072) (lf 30239724216359) (lf 30239724216359)) (node (lf 96114251522628260181950494) (lf 900819985864507444) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7047258149) (lf 8781496949281563050026) (lf 7047258149) (lf 7047258149)) (lf 3359023))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 130304812884133) (lf 6862972508620426952734) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 9371954909019137376334) (lf 59928820162629) (lf 59928820162629)) (lf 62129856700463)) (node (node (lf 113810124955787) (lf 1144021518340046878) (lf 113810124955787) (lf 113810124955787)) (node (lf 1466419) (lf 7527055300772736909352) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 8781496930589865377800) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1990771)) (node (node (lf 1302683) (lf 107214866972730) (lf 1302683) (lf 1302683)) (node (lf 1405154423310975000) (lf 109962706518088) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 8389369941) (lf 8781451909986754379812) (lf 8389369941) (lf 8389369941)) (lf 2105473)) (node (node (lf 8486322024707295297670) (lf 7822203197156533583896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819341489) (lf 1008919572671742004) (lf 12819341489) (lf 12819341489)) (node (lf 15369543845) (lf 846774590507515954) (lf 15369543845) (lf 15369543845)) (lf 3211577))) (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (node (lf 61026049810471) (lf 7379517371482252951582) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465414) (lf 1004399484933111844) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9372026984762366017742)) (node (node (lf 5436219407) (lf 107214867365946) (lf 5436219407) (lf 5436219407)) (node (lf 33538661834789) (lf 9371783751342576058408) (lf 33538661834789) (lf 33538661834789)) (node (lf 2023641) (lf 7674638246268285353998) (lf 2023641) (lf 2023641)) (lf 8523800631)) (node (node (lf 105014032031887) (lf 116559172304980) (lf 105014032031887) (lf 105014032031887)) (node (lf 138001528610995) (lf 837765192095268910) (lf 138001528610995) (lf 138001528610995)) (node (lf 1826975) (lf 9445579732637779984420) (lf 1826975) (lf 1826975)) (lf 3252619)) (node (node (lf 57728185999397) (lf 9371765728147973521432) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 8855337975369133785142) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282160193960349040680) (lf 9445831941913494585394) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3227973))) (node (node (node (lf 110512261111943) (lf 878297595049787416) (lf 110512261111943) (lf 110512261111943)) (node (lf 105015240155279) (lf 7822338308443889827870) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436465225) (lf 6272532570977943535624) (lf 5436465225) (lf 5436465225)) (lf 62129722695761)) (node (node (lf 10268876947) (lf 954870335063883822) (lf 10268876947) (lf 10268876947)) (node (lf 93091568025198314593337364) (lf 1008901985586118702) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288969) (lf 6567779561946705330196) (lf 6510288969) (lf 6510288969)) (lf 140753864818904)) (node (node (lf 1368227) (lf 7526983234382605828120) (lf 1368227) (lf 1368227)) (node (lf 1548475) (lf 8265060175009817395246) (lf 1548475) (lf 1548475)) (node (lf 1876163) (lf 7674692302657953431590) (lf 1876163) (lf 1876163)) (lf 3195173)) (node (node (lf 1044931881915957412) (lf 9371900836136794882072) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15503843527) (lf 7822338323837052616762) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 8707800054874742849596) (lf 1925227) (lf 1925227)) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 1204359) (lf 1204359)) (node (lf 130304007577771) (lf 819749700785061918) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560226109437932765320) (lf 8855365009061525962828) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13429788191944845590604)) (node (node (lf 1417355) (lf 819744752982736926) (lf 1417355) (lf 1417355)) (node (lf 7583703087) (lf 837764099965665320) (lf 7583703087) (lf 7583703087)) (node (lf 1080987069898670284) (lf 7674611221371986198536) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 141303419347177)) (node (node (lf 3825410069) (lf 139651063988276) (lf 3825410069) (lf 3825410069)) (node (lf 855784546461073558) (lf 900822191598796858) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810587) (lf 9002857866071852417044) (lf 1810587) (lf 1810587)) (lf 2089087)) (node (node (lf 88859811084653856798556166) (lf 918828892184739864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17114325179) (lf 100063880069172) (lf 17114325179) (lf 17114325179)) (node (lf 7852564549) (lf 9445669807928862441514) (lf 7852564549) (lf 7852564549)) (lf 3211569))) (node (node (node (lf 1122437) (lf 3457393) (lf 1122437) (lf 1122437)) (node (lf 1433647) (lf 8855220868584682405918) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 9371954912317672259668) (lf 130305886871749) (lf 130305886871749)) (lf 110620845065368920025317422)) (node (node (lf 113811198828687) (lf 92363473453096) (lf 113811198828687) (lf 113811198828687)) (node (lf 92487031301390908245950482) (lf 837761893560385576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9003002018649834406084) (lf 7674728314962298044424) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16443662515)) (node (node (lf 10671579283) (lf 954875282128011340) (lf 10671579283) (lf 10671579283)) (node (lf 33539064487979) (lf 113261241401422) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843421) (lf 855774093315080228) (lf 1843421) (lf 1843421)) (lf 70926889525345)) (node (node (lf 22542605918217) (lf 9371729699350954491928) (lf 22542605918217) (lf 22542605918217)) (node (lf 12752224432) (lf 1144030862041055284) (lf 12752224432) (lf 12752224432)) (node (lf 7449927719) (lf 1098976173398360114) (lf 7449927719) (lf 7449927719)) (lf 3391803))) (node (node (node (lf 10134610055) (lf 3539325) (lf 10134610055) (lf 10134610055)) (node (lf 34637770711055) (lf 8855256897381701435422) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967695) (lf 950373881725190182) (lf 131405666967695) (lf 131405666967695)) (lf 9372026984762097385646)) (node (node (lf 663601) (lf 112163273670732) (lf 663601) (lf 663601)) (node (lf 64324987412517) (lf 8855355982071061905448) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728663) (lf 7010609502809062080526) (lf 1728663) (lf 1728663)) (lf 2023607)) (node (node (lf 999903581552459918) (lf 123156242071648) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 138001260109995) (lf 6863008546213539004462) (lf 138001260109995) (lf 138001260109995)) (node (lf 1153045214564942040) (lf 792724797640802342) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3514795)) (node (node (lf 57728185999369) (lf 8855274908481676066840) (lf 57728185999369) (lf 57728185999369)) (node (lf 125907840344261) (lf 918834387863830582) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282160193960214593576) (lf 1062952873400696888) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3375433))) (node (node (node (lf 900812293645844612) (lf 900827138058944536) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 96218744414351) (lf 9371864810638310735902) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395977) (lf 7674485120582419595272) (lf 53331750395977) (lf 53331750395977)) (lf 62129722499121)) (node (node (lf 14295408773) (lf 100066497314868) (lf 14295408773) (lf 14295408773)) (node (lf 34638441930791) (lf 102266124582964) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564368585) (lf 9002749779680795328532) (lf 14564368585) (lf 14564368585)) (lf 8523833403)) (node (node (lf 10773132748219717271556) (lf 9371657641756916432920) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 34638576148527) (lf 927837189072076846) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892547) (lf 9002857875967457067046) (lf 1892547) (lf 1892547)) (lf 3326245)) (node (node (lf 58827831861259) (lf 1080947481775046680) (lf 58827831861259) (lf 58827831861259)) (node (lf 44535120437257) (lf 9371900854828492554298) (lf 44535120437257) (lf 44535120437257)) (node (lf 7181262891) (lf 9445777904215524180028) (lf 7181262891) (lf 7181262891)) (lf 3359067))))) (node (node (node (node (node (lf 90117) (lf 3375457) (lf 90117) (lf 90117)) (node (lf 90068884532267569981440010) (lf 756691602306826270) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128106595147973) (lf 9372026955618059157562) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846282987) (lf 9445831947411052724284) (lf 16846282987) (lf 16846282987))) (node (node (lf 2885804043) (lf 1080971123154092056) (lf 2885804043) (lf 2885804043)) (node (lf 105015105872015) (lf 954849990743326750) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192777) (lf 7674584199774221926408) (lf 62128917192777) (lf 62128917192777)) (lf 111225898279995991998988336)) (node (node (lf 10268893331) (lf 113260637044788) (lf 10268893331) (lf 10268893331)) (node (lf 34638307581975) (lf 131952938975284) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777865) (lf 801722101290909716) (lf 1777865) (lf 1777865)) (lf 16846250171)) (node (node (lf 125905692598437) (lf 6862945483724127797272) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216705567) (lf 8855446057362144362542) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990819) (lf 8707800042780114944038) (lf 1990819) (lf 1990819)) (lf 3309863))) (node (node (node (lf 1597579) (lf 3195245) (lf 1597579) (lf 1597579)) (node (lf 15906218155) (lf 954857689606422558) (lf 15906218155) (lf 15906218155)) (node (lf 5302231115) (lf 1008918475039309900) (lf 5302231115) (lf 5302231115)) (lf 8855504637150434525356)) (node (node (lf 112161729888388) (lf 954870333990141982) (lf 112161729888388) (lf 112161729888388)) (node (lf 11879702697) (lf 1008900885806055464) (lf 11879702697) (lf 11879702697)) (node (lf 1745107) (lf 7674647250169005228040) (lf 1745107) (lf 1745107)) (lf 132506789224625)) (node (node (lf 84122707067016) (lf 100066497888310) (lf 84122707067016) (lf 84122707067016)) (node (lf 31339772813353) (lf 1080966176693944378) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056347) (lf 7674593222366639472676) (lf 2056347) (lf 2056347)) (lf 115457138711701987074490430)) (node (node (lf 127005875314855) (lf 94568201551896) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114325167) (lf 954873077803057204) (lf 17114325167) (lf 17114325167)) (node (lf 15638241477) (lf 936845484885475376) (lf 15638241477) (lf 15638241477)) (lf 3391797))) (node (node (node (lf 1351813) (lf 3195253) (lf 1351813) (lf 1351813)) (node (lf 34637904994343) (lf 918821190502875166) (lf 34637904994343) (lf 34637904994343)) (node (lf 15906513101) (lf 1144037459111149664) (lf 15906513101) (lf 15906513101)) (lf 140203907735759)) (node (node (lf 927837191354310790) (lf 1144021519011135528) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1089971177395601554) (lf 1080956277062271016) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974937) (lf 9445669789237164769288) (lf 974937) (lf 974937)) (lf 68727329169461)) (node (node (lf 1548437) (lf 1008919579315667022) (lf 1548437) (lf 1548437)) (node (lf 94905178124558541550665754) (lf 1080987067414872160) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 1153011673150717988) (lf 794719) (lf 794719)) (lf 17249067233)) (node (node (lf 31338833174537) (lf 83571205636120) (lf 31338833174537) (lf 31338833174537)) (node (lf 17181409456) (lf 1144046255204073524) (lf 17181409456) (lf 17181409456)) (node (lf 15638257863) (lf 9002857882564526833714) (lf 15638257863) (lf 15638257863)) (lf 3244349))) (node (node (node (lf 2751668233) (lf 3473791) (lf 2751668233) (lf 2751668233)) (node (lf 97318524510375) (lf 8264979101420431556638) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092016033906830) (lf 1004407182454145074) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129856946257)) (node (node (lf 10403094675) (lf 11544060028) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 1008898683830009896) (lf 31339638464533) (lf 31339638464533)) (node (lf 1630359) (lf 7674728318260832927758) (lf 1630359) (lf 1630359)) (lf 17248985321)) (node (node (lf 794655) (lf 139651063988348) (lf 794655) (lf 794655)) (node (lf 1548349) (lf 819750798014988334) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 855775192826708006) (lf 942181) (lf 942181)) (lf 3490073)) (node (node (lf 128104984289447) (lf 7822338305145354944536) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412634141899923931268) (lf 9371900852629469298742) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241481) (lf 1153035862406725688) (lf 15638241481) (lf 15638241481)) (lf 3408207)))) (node (node (node (node (lf 155659) (lf 3490145) (lf 155659) (lf 155659)) (node (lf 6862972516324592599178) (lf 7822176178857304195102) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455598217) (lf 8855355999663247949896) (lf 114912455598217) (lf 114912455598217)) (node (lf 15772246187) (lf 9445795929609149972560) (lf 15772246187) (lf 15772246187))) (node (node (lf 1269899) (lf 756694358199435294) (lf 1269899) (lf 1269899)) (node (lf 8781442908838841073806) (lf 9371954882630858309662) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858317001) (lf 6936723444023752441864) (lf 114912858317001) (lf 114912858317001)) (lf 141303419363565)) (node (node (lf 10671546515) (lf 123156241842228) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123407757334) (lf 900819992575541302) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761883) (lf 9445534687845413175316) (lf 761883) (lf 761883)) (lf 70926889492541)) (node (node (lf 1026913085091496068) (lf 756688308603781144) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 69823216607263) (lf 9372026949020989390894) (lf 69823216607263) (lf 69823216607263)) (node (lf 7315726437) (lf 1153014971685601322) (lf 7315726437) (lf 7315726437)) (lf 3244331))) (node (node (node (lf 1089541) (lf 3162479) (lf 1089541) (lf 1089541)) (node (lf 130304812916909) (lf 1144008873956327454) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893197963) (lf 8855392031758801862734) (lf 13893197963) (lf 13893197963)) (lf 1957999)) (node (node (lf 5301985295) (lf 89620801880094) (lf 5301985295) (lf 5301985295)) (node (lf 16174686381) (lf 783718697629237288) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 1098953083654176776) (lf 1744981) (lf 1744981)) (lf 9445818464107209818288)) (node (node (lf 118757524668552) (lf 1008908582051905594) (lf 118757524668552) (lf 118757524668552)) (node (lf 11511025036863824265240) (lf 927851485944463432) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510321741) (lf 801730897383931940) (lf 6510321741) (lf 6510321741)) (lf 9445881521099733975230)) (node (node (lf 8486322024707362447522) (lf 6862972505321892069400) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 140200551866527) (lf 1008918473160097844) (lf 140200551866527) (lf 140200551866527)) (node (lf 15906676901) (lf 8560226095687728234544) (lf 15906676901) (lf 15906676901)) (lf 3473719))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060943) (lf 1080950779504132126) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898132676) (lf 1004417075643023374) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140203773452495)) (node (node (lf 5435940873) (lf 100067102187574) (lf 5435940873) (lf 5435940873)) (node (lf 31339638579237) (lf 8264961092519480180776) (lf 31339638579237) (lf 31339638579237)) (node (lf 974871) (lf 8781397854696597929998) (lf 974871) (lf 974871)) (lf 16443547861)) (node (node (lf 1302559) (lf 1008922877850550356) (lf 1302559) (lf 1302559)) (node (lf 138001394393267) (lf 1144046258291196016) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843423) (lf 8707709969688055742500) (lf 1843423) (lf 1843423)) (lf 17248952545)) (node (node (lf 26940786647049) (lf 8264961083723387158552) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663171) (lf 8855274924974350483510) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 8707800049377184710706) (lf 15503777959) (lf 15503777959)) (lf 3547567))) (node (node (node (lf 79791760605869319544422404) (lf 878294296514854936) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 105015240155303) (lf 8265042151815214858270) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436465229) (lf 1153044112770859068) (lf 5436465229) (lf 5436465229)) (lf 70926084202577)) (node (node (lf 46732801155093) (lf 95668450787374) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325524299813) (lf 95669054767150) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510288981) (lf 8781587005880947834894) (lf 6510288981) (lf 6510288981)) (lf 140753999134936)) (node (node (lf 352291) (lf 711652307498156056) (lf 352291) (lf 352291)) (node (lf 173731159187514) (lf 8855274920576303972398) (lf 173731159187514) (lf 173731159187514)) (node (lf 1892581) (lf 1098969576328593446) (lf 1892581) (lf 1892581)) (lf 3490079)) (node (node (lf 128104447385737) (lf 9371864807339775852568) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302198343) (lf 1080963974449463350) (lf 5302198343) (lf 5302198343)) (node (lf 132506789159081) (lf 9445588753031174275132) (lf 132506789159081) (lf 132506789159081)) (lf 3539279)))) (node (node (node (node (lf 1335429) (lf 3228003) (lf 1335429) (lf 1335429)) (node (lf 8633913991695749628042) (lf 9371702681051725103134) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128107132035209) (lf 9371954905720602493000) (lf 128107132035209) (lf 128107132035209)) (lf 68727060930637)) (node (node (lf 11476787339) (lf 878297595452440606) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 783720904437121064) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 6494019600652427411464) (lf 132506252353741) (lf 132506252353741)) (lf 132507192074449)) (node (node (lf 12282159239) (lf 10939760692) (lf 12282159239) (lf 12282159239)) (node (lf 100617327796375) (lf 1080963977670688822) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608356753915930) (lf 1098959680723943444) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 114852675792889672658288700)) (node (node (lf 56628540203047) (lf 819749700382408728) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819325111) (lf 927841584031383604) (lf 12819325111) (lf 12819325111)) (node (lf 7852630117) (lf 9445579735936314867754) (lf 7852630117) (lf 7852630117)) (lf 3457327))) (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (node (lf 15906218149) (lf 7527055295275178770462) (lf 15906218149) (lf 15906218149)) (node (lf 100344827939109294114947140) (lf 1144027563506499662) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 69826438324303)) (node (node (lf 113811198697611) (lf 94569275613224) (lf 113811198697611) (lf 113811198697611)) (node (lf 32439284441139) (lf 8264925063722461151272) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632852) (lf 9445579717244617195528) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852679219)) (node (node (lf 1269907) (lf 918844288233209928) (lf 1269907) (lf 1269907)) (node (lf 1531963) (lf 1144024268058640456) (lf 1531963) (lf 1531963)) (node (lf 8389369933) (lf 9002812838871671652388) (lf 8389369933) (lf 8389369933)) (lf 70927023841393)) (node (node (lf 1384489) (lf 8264925054926368129048) (lf 1384489) (lf 1384489)) (node (lf 17248542909) (lf 113258019799092) (lf 17248542909) (lf 17248542909)) (node (lf 1892455) (lf 855781789896474674) (lf 1892455) (lf 1892455)) (lf 3277113))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 34637770743823) (lf 7527091324072197799966) (lf 34637770743823) (lf 34637770743823)) (node (lf 100948774286038799349235726) (lf 122606552809508) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9372026984762366017710)) (node (node (lf 401417) (lf 109962706837576) (lf 401417) (lf 401417)) (node (lf 33538661834773) (lf 7527172394363048755240) (lf 33538661834773) (lf 33538661834773)) (node (lf 1777815) (lf 8781451897892126474254) (lf 1777815) (lf 1777815)) (lf 2023667)) (node (node (lf 105014031999119) (lf 116561319788628) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015911211163) (lf 954858784151732270) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 9445669804630327558180) (lf 1843297) (lf 1843297)) (lf 3285391)) (node (node (lf 57727112224777) (lf 7527109335172172431384) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 7822338321638029361206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807456308923179341512744) (lf 855787287454646328) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260741))) (node (node (node (lf 110512261243017) (lf 107212584681496) (lf 110512261243017) (lf 110512261243017)) (node (lf 131404458762415) (lf 8265060166213724373022) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192783) (lf 6493893499862860808200) (lf 62128917192783) (lf 62128917192783)) (lf 62129722695729)) (node (node (lf 14295408787) (lf 1008901984982138926) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 95669055356974) (lf 1499191) (lf 1499191)) (node (lf 6510288921) (lf 738671706507608084) (lf 6510288921) (lf 6510288921)) (lf 2056315)) (node (node (lf 1400995) (lf 8264852997332330070040) (lf 1400995) (lf 1400995)) (node (lf 12685107373) (lf 8855355985369596788782) (lf 12685107373) (lf 12685107373)) (node (lf 1876131) (lf 8560136018197622521894) (lf 1876131) (lf 1876131)) (lf 3227941)) (node (node (lf 1044928033423917192) (lf 8855446045267516456984) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8486430125394151096454) (lf 8265060181606887161914) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 8781587031169715273788) (lf 7449976939) (lf 7449976939)) (lf 3490133)))) (node (node (node (node (lf 1335431) (lf 3260777) (lf 1335431) (lf 1335431)) (node (lf 103915460059301) (lf 837764099294576670) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262138234951729288) (lf 8265096220299510841420) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507057873069)) (node (node (lf 1679499) (lf 878301993499017246) (lf 1679499) (lf 1679499)) (node (lf 7583703081) (lf 900814494748966952) (lf 7583703081) (lf 7583703081)) (node (lf 1080987069898670280) (lf 792708304966385672) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507057856721)) (node (node (lf 31337759285257) (lf 927848737836482614) (lf 31337759285257) (lf 31337759285257)) (node (lf 1107989974220161190) (lf 918836590108311610) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728715) (lf 9445579723841686962196) (lf 1728715) (lf 1728715)) (lf 70927023726655)) (node (node (lf 88859811120682653817520134) (lf 927836091439497240) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292335) (lf 927843783054671924) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 801737494453698608) (lf 7852564517) (lf 7852564517)) (lf 3162419))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 26941189349415) (lf 783713204902936606) (lf 26941189349415) (lf 26941189349415)) (node (lf 15906480331) (lf 1080980467123880020) (lf 15906480331) (lf 15906480331)) (lf 140203907735787)) (node (node (lf 783713206178758790) (lf 107213658423336) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 102816619585683) (lf 918826688061014056) (lf 102816619585683) (lf 102816619585683)) (node (lf 8117540287063797563540) (lf 8560226073697495678984) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577880243)) (node (node (lf 10671579275) (lf 954875284275494988) (lf 10671579275) (lf 10671579275)) (node (lf 34638576115755) (lf 1144027566593523790) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832804045) (lf 936838887815708708) (lf 14832804045) (lf 14832804045)) (lf 17249067249)) (node (node (lf 57727112241189) (lf 819738698689445912) (lf 57727112241189) (lf 57727112241189)) (node (lf 140750240579760) (lf 1080987063388209204) (lf 140750240579760) (lf 140750240579760)) (node (lf 7986798631) (lf 1153019369732112434) (lf 7986798631) (lf 7986798631)) (lf 3506491))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 61027123585063) (lf 819742001921966110) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781650092566125297862) (lf 1004417077253636134) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9372022478413690945710)) (node (node (lf 1225023082331226120) (lf 123156846370912) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 64324987412501) (lf 8265069178910537269288) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827015) (lf 7674692289463813898254) (lf 1827015) (lf 1827015)) (lf 16577880247)) (node (node (lf 999903581552427150) (lf 123158389555296) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 7010609527555859234970) (lf 7527091332868290822190) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564942032) (lf 7674638259462424887334) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293449)) (node (node (lf 97318121824421) (lf 837753101896597528) (lf 97318121824421) (lf 97318121824421)) (node (lf 125908377215173) (lf 8265069186607118663734) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175145191) (lf 1071960072789655608) (lf 16175145191) (lf 16175145191)) (lf 3424585))) (node (node (node (lf 7379454317793297612932) (lf 918841536568459288) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403384971431) (lf 8265069173412979130398) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436448841) (lf 8781289765007005958152) (lf 5436448841) (lf 5436448841)) (lf 70926084153425)) (node (node (lf 954846693886673028) (lf 107214597963828) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772698647) (lf 109962706092084) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777877) (lf 747678905762365460) (lf 1777877) (lf 1777877)) (lf 17114816755)) (node (node (lf 10773348927599102173218) (lf 774711505085333528) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 34638576148511) (lf 8265096203806836424750) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990891) (lf 9445579733737291612198) (lf 1990891) (lf 1990891)) (lf 3162407)) (node (node (lf 10994520702000933650442) (lf 9372026936926361485336) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57729259970569) (lf 8855446063959214129210) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 8781713131959281877052) (lf 16040960235) (lf 16040960235)) (lf 3440987))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 155653) (lf 155653)) (node (lf 102816082665643) (lf 6715371534432717832222) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107132035271) (lf 1144016568390221882) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 8707908152260916215888) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885902347) (lf 89620399226904) (lf 2885902347) (lf 2885902347)) (node (lf 131404458746023) (lf 9371900839435329765406) (lf 131404458746023) (lf 131404458746023)) (node (lf 6510223433) (lf 6272640657369000624136) (lf 6510223433) (lf 6510223433)) (lf 111225898279995991730552880)) (node (node (lf 10671562903) (lf 113262784528436) (lf 10671562903) (lf 10671562903)) (node (lf 93694038668630720082395158) (lf 11543740468) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564270233) (lf 6936777493816350752788) (lf 14564270233) (lf 14564270233)) (lf 1144052310303654074)) (node (node (lf 774711505958748292) (lf 7527028270378879615000) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 34638307647519) (lf 1008901982364893230) (lf 34638307647519) (lf 34638307647519)) (node (lf 1597603) (lf 8781587019075087368230) (lf 1597603) (lf 1597603)) (lf 3326247))) (node (node (node (lf 1335443) (lf 3244397) (lf 1335443) (lf 1335443)) (node (lf 11879686309) (lf 1008900885134966814) (lf 11879686309) (lf 11879686309)) (node (lf 5167996939) (lf 9371954907919625748556) (lf 5167996939) (lf 5167996939)) (lf 1080994218401956012)) (node (node (lf 1171471) (lf 1008895937332641822) (lf 1171471) (lf 1171471)) (node (lf 16174686383) (lf 1080958479844114472) (lf 16174686383) (lf 16174686383)) (node (lf 1728707) (lf 9445534681248343408648) (lf 1728707) (lf 1728707)) (lf 9445818464107210014928)) (node (node (lf 972861642219094152) (lf 107214598537270) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339772813337) (lf 102266125123642) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956932425629850) (lf 8781397866791225835556) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 115457101795695841518534718)) (node (node (lf 100617059360903) (lf 1144008873553674264) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325151) (lf 1008916274136809524) (lf 17114325151) (lf 17114325151)) (node (lf 15638241445) (lf 7674692308155511570480) (lf 15638241445) (lf 15638241445)) (lf 3506485))) (node (node (node (lf 1613957) (lf 3277173) (lf 1613957) (lf 1613957)) (node (lf 26941189316623) (lf 927828389891833886) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629957) (lf 1144046255204171888) (lf 130306960629957) (lf 130306960629957)) (lf 140203907735727)) (node (node (lf 7600842271574514024582) (lf 95669055676462) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1089973376418857106) (lf 92367298658344) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 729111) (lf 6936714440123032567822) (lf 729111) (lf 729111)) (lf 13724904574675183108148)) (node (node (lf 1810581) (lf 1080977173353726030) (lf 1810581) (lf 1810581)) (node (lf 105016045559987) (lf 123156846051424) (lf 105016045559987) (lf 105016045559987)) (node (lf 778319) (lf 7010609514903689986084) (lf 778319) (lf 778319)) (lf 17248952545)) (node (node (lf 57728185999399) (lf 1143997876691959832) (lf 57728185999399) (lf 57728185999399)) (node (lf 565315) (lf 139646433460276) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 9445579740334361378866) (lf 15638257831) (lf 15638257831)) (lf 3162431))) (node (node (node (lf 4899151881) (lf 3506559) (lf 4899151881) (lf 4899151881)) (node (lf 105015240155307) (lf 8855274911780210950174) (lf 105015240155307) (lf 105015240155307)) (node (lf 1712209) (lf 1153024867290472508) (lf 1712209) (lf 1712209)) (lf 62129856946225)) (node (node (lf 12013707411) (lf 13087637628) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 9371954888128416448552) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023575) (lf 8781532962685419290638) (lf 2023575) (lf 2023575)) (lf 16443580633)) (node (node (lf 794649) (lf 6198817661073102192664) (lf 794649) (lf 794649)) (node (lf 68723570860085) (lf 9371765740242601426990) (lf 68723570860085) (lf 68723570860085)) (node (lf 876647) (lf 936839987327336486) (lf 876647) (lf 876647)) (lf 3359007)) (node (node (lf 128104447402121) (lf 8265060162915189489688) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670170696942895236) (lf 8855446061760190873654) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241449) (lf 1099008059235991608) (lf 15638241449) (lf 15638241449)) (lf 3440975)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 8633913991695816810658) (lf 8264898036627138740254) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 128107668906181) (lf 8855365006862502707272) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 9445831958406169002064) (lf 1941613) (lf 1941613))) (node (node (lf 1400971) (lf 878294296917508126) (lf 1400971) (lf 1400971)) (node (lf 8781505959783715651726) (lf 1080950780309930014) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178595533) (lf 7010510420318724866056) (lf 132505178595533) (lf 132505178595533)) (lf 132507192107217)) (node (node (lf 12282159251) (lf 123158389325876) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730988573316399126) (lf 927841590339813430) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1007691) (lf 846758097833099284) (lf 1007691) (lf 1007691)) (lf 68727329366077)) (node (node (lf 1026915284114751620) (lf 9371702677753190219800) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11732412989545260630046) (lf 1144009971320455214) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7852597349) (lf 7010609518202224869418) (lf 7852597349) (lf 7852597349)) (lf 3260715))) (node (node (node (lf 1409359877) (lf 3211631) (lf 1409359877) (lf 1409359877)) (node (lf 15906250925) (lf 783713200071098398) (lf 15906250925) (lf 15906250925)) (node (lf 1679437) (lf 954876379022393422) (lf 1679437) (lf 1679437)) (lf 69826572574799)) (node (node (lf 43433863667727) (lf 107212987924510) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686377) (lf 6715398561528040243240) (lf 16174686377) (lf 16174686377)) (node (lf 64327135043605) (lf 7674692286165279014920) (lf 64327135043605) (lf 64327135043605)) (lf 9445818464106941382832)) (node (node (lf 2080595979) (lf 1008913531397734458) (lf 2080595979) (lf 2080595979)) (node (lf 1405154423445291048) (lf 954873083708735560) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 8389402717) (lf 6936777502612443775012) (lf 8389402717) (lf 8389402717)) (lf 9445881518900173848766)) (node (node (lf 8486285992611741450374) (lf 7379481339386699038744) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200551833775) (lf 1144026463994478644) (lf 140200551833775) (lf 140200551833775)) (node (lf 16443547845) (lf 8781587024572645507120) (lf 16443547845) (lf 16443547845)) (lf 3522871))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 34637770743847) (lf 1144001175226843166) (lf 34637770743847) (lf 34637770743847)) (node (lf 1695823) (lf 1071979316391034894) (lf 1695823) (lf 1695823)) (lf 140203773452463)) (node (node (lf 401423) (lf 107214598930486) (lf 401423) (lf 401423)) (node (lf 31339638579221) (lf 9371765736944066543656) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038938879508502) (lf 6936741461720796839950) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 134706416615636)) (node (node (lf 4228112399) (lf 1080980469741125716) (lf 4228112399) (lf 4228112399)) (node (lf 105015911276715) (lf 139649520484476) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827023) (lf 8781496945983028166692) (lf 1827023) (lf 1827023)) (lf 3187075)) (node (node (lf 57727649128485) (lf 8855256894083166552088) (lf 57727649128485) (lf 57727649128485)) (node (lf 1613893) (lf 837769594571014198) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 8781587025672157134898) (lf 1908841) (lf 1908841)) (lf 3178821))) (node (node (node (lf 92919001325703) (lf 94568939978776) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318524477583) (lf 900806795214782494) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412361) (lf 1071979320820219984) (lf 53331750412361) (lf 53331750412361)) (lf 70926084202545)) (node (node (lf 10182836929063844724740) (lf 927848737299611694) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64325524299797) (lf 819750801236213806) (lf 64325524299797) (lf 64325524299797)) (node (lf 5973385289) (lf 8781695092272004923406) (lf 5973385289) (lf 5973385289)) (lf 135256306680024)) (node (node (lf 417827) (lf 6715326495137909162008) (lf 417827) (lf 417827)) (node (lf 173731159187508) (lf 837765196524503086) (lf 173731159187508) (lf 173731159187508)) (node (lf 1925349) (lf 1153012772662345766) (lf 1925349) (lf 1925349)) (lf 3522847)) (node (node (lf 128104984289417) (lf 8855392002071987912728) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893181639) (lf 9372026953419035902006) (lf 13893181639) (lf 13893181639)) (node (lf 15638012073) (lf 9445615774628938547260) (lf 15638012073) (lf 15638012073)) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 783720903766032414) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443769540) (lf 7822347340931912024140) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 13429788193594314408036)) (node (node (lf 13624270987) (lf 89620801290270) (lf 13624270987) (lf 13624270987)) (node (lf 3288719401) (lf 94569274703912) (lf 3288719401) (lf 3288719401)) (node (lf 132506252353737) (lf 6936741458422261956616) (lf 132506252353737) (lf 132506252353737)) (lf 132507192074417)) (node (node (lf 6715326495144419672198) (lf 13087244340) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968418983) (lf 100067101868086) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810635) (lf 1153002877057695764) (lf 1810635) (lf 1810635)) (lf 114852675792889672121417788)) (node (node (lf 88858040197222780681601030) (lf 837764098891923480) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819325103) (lf 954863182198259764) (lf 12819325103) (lf 12819325103)) (node (lf 7315693637) (lf 8781505956480817807402) (lf 7315693637) (lf 7315693637)) (lf 3522863))) (node (node (node (lf 4630683653) (lf 3375473) (lf 4630683653) (lf 4630683653)) (node (lf 15906349229) (lf 7822203200455068467230) (lf 15906349229) (lf 15906349229)) (node (lf 12249124504285802504266) (lf 8855446078252865290324) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 69826438094895)) (node (node (lf 96217938911367) (lf 107213927809064) (lf 96217938911367) (lf 96217938911367)) (node (lf 63225610018867) (lf 9371729708147047514152) (lf 63225610018867) (lf 63225610018867)) (node (lf 134705007206549) (lf 7674701293364533772296) (lf 134705007206549) (lf 134705007206549)) (lf 111830139851395719213236274)) (node (node (lf 1269899) (lf 1008916280780783688) (lf 1269899) (lf 1269899)) (node (lf 34638710399027) (lf 1008918478260535372) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101305045) (lf 9445534696641506197540) (lf 15101305045) (lf 15101305045)) (lf 70927023841377)) (node (node (lf 26940786663461) (lf 8855220865286147522584) (lf 26940786663461) (lf 26940786663461)) (node (lf 17248542897) (lf 1144027563506122804) (lf 17248542897) (lf 17248542897)) (node (lf 7449944167) (lf 936846584397103154) (lf 7449944167) (lf 7449944167)) (lf 3309881))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (node (lf 61027123585067) (lf 7822239229252087496734) (lf 61027123585067) (lf 61027123585067)) (node (lf 100949364644900102929465358) (lf 1004399485067329574) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8855513644349823500462)) (node (node (lf 663561) (lf 109964250415176) (lf 663561) (lf 663561)) (node (lf 64325524299827) (lf 7600977385056530694184) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728711) (lf 846754799298215950) (lf 1728711) (lf 1728711)) (lf 2089207)) (node (node (lf 999886538786652302) (lf 1080987066810892384) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 138001528610987) (lf 1008901980485484590) (lf 138001528610987) (lf 138001528610987)) (node (lf 8657838161) (lf 9003074047650059616292) (lf 8657838161) (lf 8657838161)) (lf 3318163)) (node (node (lf 57728186064937) (lf 7822257240352062128152) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681115943859833552900) (lf 8265060179407863906358) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282128667113555558440) (lf 936852081955274808) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3293509))) (node (node (node (lf 756688309476966532) (lf 878301993096364056) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 131403519221903) (lf 8855355976573503766558) (lf 131403519221903) (lf 131403519221903)) (node (lf 6510223439) (lf 6936615357632695353352) (lf 6510223439) (lf 6510223439)) (lf 70926084186193)) (node (node (lf 10268876933) (lf 1008913530592428078) (lf 10268876933) (lf 10268876933)) (node (lf 34638441930803) (lf 1144009974407479342) (lf 34638441930803) (lf 34638441930803)) (node (lf 5973286937) (lf 6936714443421567451156) (lf 5973286937) (lf 5973286937)) (lf 8523849851)) (node (node (lf 1466531) (lf 8855148807692109463576) (lf 1466531) (lf 1466531)) (node (lf 1548461) (lf 7822347324439237607470) (lf 1548461) (lf 1548461)) (node (lf 1925351) (lf 8707709970787567370278) (lf 1925351) (lf 1925351)) (lf 3260709)) (node (node (lf 1044931881915957384) (lf 1008889887736987672) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1646665) (lf 8265069188806141919290) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 9445669817824467091516) (lf 7315742763) (lf 7315742763)) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 11611234469) (lf 900814494077878302) (lf 11611234469) (lf 11611234469)) (node (lf 8560262142083443769480) (lf 954875279510765644) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507057823949)) (node (node (lf 1417349) (lf 878304192522305566) (lf 1417349) (lf 1417349)) (node (lf 1369155862660497448) (lf 918828893258481704) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1080987069898653896) (lf 7010555456314998652936) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132507057856689)) (node (node (lf 3825410057) (lf 1008913531129298998) (lf 3825410057) (lf 3825410057)) (node (lf 1107989974220161174) (lf 927843789363068986) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056403) (lf 9445669795834234535956) (lf 2056403) (lf 2056403)) (lf 115457138711704186634747998)) (node (node (lf 88859811120685952352403462) (lf 954857689203769368) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292319) (lf 1008908577555300404) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 6936777509209513541680) (lf 6778560549) (lf 6778560549)) (lf 3195187))) (node (node (node (lf 11074084997) (lf 3506545) (lf 11074084997) (lf 11074084997)) (node (lf 34637904994347) (lf 9371729702649489375262) (lf 34637904994347) (lf 34637904994347)) (node (lf 121510062301381) (lf 9372026969911710318676) (lf 121510062301381) (lf 121510062301381)) (lf 132507192090831)) (node (node (lf 927828394254614662) (lf 1008898686447255592) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 133603213631667) (lf 927833887449972776) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002018649834406036) (lf 8707800026287440527368) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16846315699)) (node (node (lf 12550660251) (lf 1008918473160097859) (lf 12550660251) (lf 12550660251)) (node (lf 32439015923739) (lf 1008922876307046484) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810645) (lf 1062939679261130788) (lf 1810645) (lf 1810645)) (lf 17249067233)) (node (node (lf 31339370061863) (lf 918817891967991832) (lf 31339370061863) (lf 31339370061863)) (node (lf 17181425852) (lf 123153624596532) (lf 17181425852) (lf 17181425852)) (node (lf 6912794663) (lf 7010609522600271380530) (lf 6912794663) (lf 6912794663)) (lf 3522875))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 61026049777679) (lf 9371765731446508404766) (lf 61026049777679) (lf 61026049777679)) (node (lf 8191291231262545068174) (lf 1004417077522071594) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1974385)) (node (node (lf 1204243) (lf 123158389948512) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 8855364989270316662824) (lf 33538930286629) (lf 33538930286629)) (node (lf 2023647) (lf 8781496933888400261134) (lf 2023647) (lf 2023647)) (lf 17114783927)) (node (node (lf 8191210140077751713934) (lf 1144037461594194016) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150620029098) (lf 7822239238048180518958) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564909264) (lf 801731996895559718) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3522833)) (node (node (lf 92919941079177) (lf 9371783742546483036184) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111478853765) (lf 8855364996966898057270) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257865) (lf 1098981670956531768) (lf 15638257865) (lf 15638257865)) (lf 3375437))) (node (node (node (lf 900812294652502150) (lf 927848735823216664) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 105015105904783) (lf 9371873817837565493278) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192781) (lf 7674512142180183867400) (lf 62128917192781) (lf 62128917192781)) (lf 70926084153393)) (node (node (lf 1237015) (lf 102265520603188) (lf 1237015) (lf 1237015)) (node (lf 65424767508519) (lf 113261241024564) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564368537) (lf 6936723450620822208532) (lf 14564368537) (lf 14564368537)) (lf 17114816747)) (node (node (lf 10773348921001831055364) (lf 6420223625954293252120) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 69823216705591) (lf 8855392014166615818286) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925315) (lf 7674701309857208188966) (lf 1925315) (lf 1925315)) (lf 3211559)) (node (node (lf 10994736881380318601250) (lf 1143997876692549656) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 57729796874249) (lf 1008908579434659898) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846266603) (lf 9003074060844199149628) (lf 16846266603) (lf 16846266603)) (lf 3473755))))) (node (node (node (node (node (lf 90119) (lf 3440993) (lf 90119) (lf 90119)) (node (lf 102815948431499) (lf 6862945487022662680606) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595147913) (lf 7600977402648716738632) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 8781695128555888640080) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033517067) (lf 107212585271320) (lf 5033517067) (lf 5033517067)) (node (lf 131403384938639) (lf 8855446048566051340318) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965257) (lf 6494001586253917896712) (lf 7583965257) (lf 7583965257)) (lf 111225898279994892218925104)) (node (node (lf 10268893319) (lf 116559171977268) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123407855654) (lf 139649520484404) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777817) (lf 7674647256766074994708) (lf 1777817) (lf 1777817)) (lf 70926889558125)) (node (node (lf 1026915284316102818) (lf 8264898033328603856920) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823216672815) (lf 9371954891426951331886) (lf 69823216672815) (lf 69823216672815)) (node (lf 8929278100447367282850) (lf 8781695105466144456742) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162411))) (node (node (node (lf 1597587) (lf 3309933) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 1080958479173025822) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893214411) (lf 1080976069077368908) (lf 13893214411) (lf 13893214411)) (lf 1067481769849749676)) (node (node (lf 3154370575) (lf 1008913529518686238) (lf 3154370575) (lf 3154370575)) (node (lf 11879686313) (lf 94569275293736) (lf 11879686313) (lf 11879686313)) (node (lf 1990867) (lf 846751500763332616) (lf 1990867) (lf 1990867)) (lf 9445818464107210014896)) (node (node (lf 118757524684948) (lf 918841538850160698) (lf 118757524684948) (lf 118757524684948)) (node (lf 31339772715033) (lf 1144016571477246010) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810525) (lf 6936741473815424745508) (lf 1810525) (lf 1810525)) (lf 141304358887615)) (node (node (lf 127005875298439) (lf 783709901536215064) (lf 127005875298439) (lf 127005875298439)) (node (lf 105015911309471) (lf 1144024264971190324) (lf 105015911309471) (lf 105015911309471)) (node (lf 16443613413) (lf 9445579739234849751088) (lf 16443613413) (lf 16443613413)) (lf 3408183))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060967) (lf 954849988058710046) (lf 61026184060967) (lf 61026184060967)) (node (lf 15906480325) (lf 950373879711924232) (lf 15906480325) (lf 15906480325)) (lf 132507191861423)) (node (node (lf 122889) (lf 107214062059566) (lf 122889) (lf 122889)) (node (lf 8929061901273685835922) (lf 1144006672784982056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 974931) (lf 6936723447322287325198) (lf 974931) (lf 974931)) (lf 13724936101521842143284)) (node (node (lf 14832607381) (lf 113262784905294) (lf 14832607381) (lf 14832607381)) (node (lf 103916399648939) (lf 1144037462198173792) (lf 103916399648939) (lf 103916399648939)) (node (lf 1040479) (lf 7674692301558441803812) (lf 1040479) (lf 1040479)) (lf 2105585)) (node (node (lf 57727112241161) (lf 6863008534118911098904) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 7527109351664846848054) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 8781505960878864318514) (lf 16040911015) (lf 16040911015)) (lf 3211583))) (node (node (node (lf 4899282953) (lf 3539327) (lf 4899282953) (lf 4899282953)) (node (lf 97318524510351) (lf 837756400431480862) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412365) (lf 1153037515701092412) (lf 53331750412365) (lf 53331750412365)) (lf 62129856913489)) (node (node (lf 12013723795) (lf 139649520787582) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864341) (lf 1080956277868068904) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002143725928598) (lf 8560226076996030562318) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1153056760913527000)) (node (node (lf 303139) (lf 774706007527112728) (lf 303139) (lf 303139)) (node (lf 173726931304500) (lf 7822257252446690033710) (lf 173726931304500) (lf 173726931304500)) (node (lf 942183) (lf 1062940778772758566) (lf 942183) (lf 942183)) (lf 3408159)) (node (node (lf 97318121808009) (lf 8855355973274968883224) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670172895966150788) (lf 1008906380411404342) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175145161) (lf 8781505966376422457404) (lf 16175145161) (lf 16175145161)) (lf 3457359)))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 1138821) (lf 1138821)) (node (lf 8633859947400709554314) (lf 8855193846986918133790) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 8855446071655795523656) (lf 128106595131529) (lf 128106595131529)) (lf 68727060930667)) (node (node (lf 1663115) (lf 94568940027934) (lf 1663115) (lf 1663115)) (node (lf 8781505959783715618958) (lf 9372026940224896368670) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178595529) (lf 7674593206973476683784) (lf 132505178595529) (lf 132505178595529)) (lf 132507192107185)) (node (node (lf 10671546503) (lf 131952334995508) (lf 10671546503) (lf 10671546503)) (node (lf 105015642841255) (lf 954863188104085558) (lf 105015642841255) (lf 105015642841255)) (node (lf 614427) (lf 855765297222058004) (lf 614427) (lf 614427)) (lf 114852675792889672658419804)) (node (node (lf 1368103) (lf 783720903363379224) (lf 1368103) (lf 1368103)) (node (lf 11732696719070832541742) (lf 837769590141796404) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 7047258181) (lf 7674692304856976687146) (lf 7047258181) (lf 7047258181)) (lf 3326251))) (node (node (node (lf 2483101701) (lf 3244399) (lf 2483101701) (lf 2483101701)) (node (lf 12684992677) (lf 6715398556030482104350) (lf 12684992677) (lf 12684992677)) (node (lf 44535388921925) (lf 8855446074954330406990) (lf 44535388921925) (lf 44535388921925)) (lf 69826572574767)) (node (node (lf 96217938911371) (lf 1144003926154002462) (lf 96217938911371) (lf 96217938911371)) (node (lf 1080961229026328744) (lf 6862972514117985091624) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 102762974726248130400632900) (lf 8560136001704948105224) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9445818463007429755056)) (node (node (lf 3959676955) (lf 1080971125435793466) (lf 3959676955) (lf 3959676955)) (node (lf 11511025036863824265240) (lf 1008916279237279816) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6241820749) (lf 7674647265562168016932) (lf 6241820749) (lf 6241820749)) (lf 9408965512754617893054)) (node (node (lf 8486322021408760414342) (lf 7527055291976643887128) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9371806279240076607646) (lf 954876376337989684) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16443547813) (lf 9445669811227397324848) (lf 16443547813) (lf 16443547813)) (lf 3178809))) (node (node (node (lf 2617368583) (lf 3375485) (lf 2617368583) (lf 2617368583)) (node (lf 25841409253391) (lf 6863008537417445982238) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028331806735) (lf 1004393987374891044) (lf 61028331806735) (lf 61028331806735)) (lf 140203773255855)) (node (node (lf 663567) (lf 102266125443130) (lf 663567) (lf 663567)) (node (lf 64325255864371) (lf 8264979106917989695528) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777863) (lf 7674611224670521081870) (lf 1777863) (lf 1777863)) (lf 2023543)) (node (node (lf 86441664369572064459407374) (lf 1080980471888609364) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015911276699) (lf 819750793317351470) (lf 105015911276699) (lf 105015911276699)) (node (lf 2089183) (lf 9002857874867945439268) (lf 2089183) (lf 2089183)) (lf 3219847)) (node (node (lf 31338833158153) (lf 819738703387082776) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412161093) (lf 9371783759039157452854) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129453998121) (lf 9445669812326908952626) (lf 62129453998121) (lf 62129453998121)) (lf 3195205))) (node (node (node (lf 110511187370119) (lf 107213927677976) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403519221927) (lf 9371846796239801221150) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843434569) (lf 6124958618387998687240) (lf 62127843434569) (lf 62127843434569)) (lf 70926084186217)) (node (node (lf 83418980840614172431630340) (lf 954858789453594670) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 837765199745728558) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385241) (lf 9445804900524521013262) (lf 5973385241) (lf 5973385241)) (lf 140753999036632)) (node (node (lf 1351843) (lf 6862900447727854010392) (lf 1351843) (lf 1351843)) (node (lf 12685107373) (lf 9371783754641110941742) (lf 12685107373) (lf 12685107373)) (node (lf 1990885) (lf 7010609516003201613862) (lf 1990885) (lf 1990885)) (lf 3178789)) (node (node (lf 792726454291169416) (lf 954846692208443416) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13490512007) (lf 1144014369366966326) (lf 13490512007) (lf 13490512007)) (node (lf 8855486620552901755048) (lf 8560226102284798001212) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391829)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 11879686315) (lf 94568603615262) (lf 11879686315) (lf 11879686315)) (node (lf 7969930299079227113608) (lf 8265069198701746569292) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13429734148749317144652)) (node (node (lf 13624500363) (lf 107212987334686) (lf 13624500363) (lf 13624500363)) (node (lf 62125695688745) (lf 819749701456150568) (lf 62125695688745) (lf 62125695688745)) (node (lf 1008921229322191048) (lf 7010528434717234380808) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 132507191877809)) (node (node (lf 1253401) (lf 139648916504628) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 1144014372453990454) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056413) (lf 7010609506107596963860) (lf 2056413) (lf 2056413)) (lf 114852675792886373586534460)) (node (node (lf 88859811120685952419553314) (lf 900814493675225112) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819325087) (lf 1008906378532012084) (lf 12819325087) (lf 12819325087)) (node (lf 7315693605) (lf 8781587021274110623786) (lf 7315693605) (lf 7315693605)) (lf 3178801))) (node (node (node (lf 4630814725) (lf 3408241) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 8264925058224903012382) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 1008922873085821012) (lf 114912724082885) (lf 114912724082885)) (lf 110621361578709332567834670)) (node (node (lf 113810124955783) (lf 92369915904040) (lf 113810124955783) (lf 113810124955783)) (node (lf 92487031319406406334308386) (lf 819747494782468136) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 134704470204565) (lf 9445588724443871952904) (lf 134704470204565) (lf 134704470204565)) (lf 16846332147)) (node (node (lf 1532059) (lf 1080973874818842696) (lf 1532059) (lf 1532059)) (node (lf 34638710399019) (lf 1008919577772163150) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101305037) (lf 846766893926121508) (lf 15101305037) (lf 15101305037)) (lf 70927023743073)) (node (node (lf 31338833174565) (lf 783709906368053272) (lf 31338833174565) (lf 31338833174565)) (node (lf 17248526513) (lf 116556554731572) (lf 17248526513) (lf 17248526513)) (node (lf 7047274535) (lf 1071954575231483954) (lf 7047274535) (lf 7047274535)) (lf 3359035))) (node (node (node (lf 13355786375) (lf 3506557) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810447) (lf 8264961087021922041886) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929432590) (lf 122606687027238) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9372026984762365821102)) (node (node (lf 5436219401) (lf 112161730093132) (lf 5436219401) (lf 5436219401)) (node (lf 29140480991253) (lf 8265060171711282511912) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023635) (lf 1071934784022183950) (lf 2023635) (lf 2023635)) (lf 2023655)) (node (node (lf 999903581552459926) (lf 1080987068958376032) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 102816351084699) (lf 95665833541678) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095537232) (lf 6936741474914936373286) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3350935)) (node (node (lf 57727649128457) (lf 8264979098121896673304) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111747322053) (lf 8855355989767643299894) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282160193960348811304) (lf 1044938474622779448) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3342661))) (node (node (node (lf 900803497552822404) (lf 878304192119652376) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105015105904807) (lf 918821193724297246) (lf 105015105904807) (lf 105015105904807)) (node (lf 7583965263) (lf 7010402333927667777544) (lf 7583965263) (lf 7583965263)) (lf 70926084186161)) (node (node (lf 14295441557) (lf 1144021519413788718) (lf 14295441557) (lf 14295441557)) (node (lf 31339772796967) (lf 100067101294644) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272277) (lf 7674584206371291693076) (lf 15101272277) (lf 15101272277)) (lf 8389615675)) (node (node (lf 55528894308389) (lf 711652312329994264) (lf 55528894308389) (lf 55528894308389)) (node (lf 1564735) (lf 8855364992568851546158) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 8781496947082539794470) (lf 1990887) (lf 1990887)) (lf 3309861)) (node (node (lf 1044931881915941000) (lf 9371954879332323426328) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 57729796874309) (lf 8265096210403906191418) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960491) (lf 8707908141265799938108) (lf 7449960491) (lf 7449960491)) (lf 3424599)))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 130303739125925) (lf 918828892587393054) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443753096) (lf 9371900864724097204300) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1080994218402152652)) (node (node (lf 1679493) (lf 918841536971112478) (lf 1679493) (lf 1679493)) (node (lf 11879702701) (lf 927836092513239080) (lf 11879702701) (lf 11879702701)) (node (lf 696403) (lf 7674638242969750470664) (lf 696403) (lf 696403)) (lf 141303419347121)) (node (node (lf 84628054252196339615170568) (lf 1080963977066709046) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1107986125593821334) (lf 954865387127341114) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056395) (lf 747687701855387684) (lf 2056395) (lf 2056395)) (lf 115457138711704186634616894)) (node (node (lf 100617059377319) (lf 1008900884732313624) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325175) (lf 102262903357492) (lf 17114325175) (lf 17114325175)) (node (lf 15906709733) (lf 7674647272159237783600) (lf 15906709733) (lf 15906709733)) (lf 3227955))) (node (node (node (lf 13221568645) (lf 3391859) (lf 13221568645) (lf 13221568645)) (node (lf 26941189349391) (lf 819741997224329246) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027432133) (lf 1080987064193646688) (lf 14027432133) (lf 14027432133)) (lf 140203907735783)) (node (node (lf 927837190347636870) (lf 1008913530189774888) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 837769598262853778) (lf 954855485616848936) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9003002017000365523092) (lf 8781587002582412951560) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007157)) (node (node (lf 12684845205) (lf 1080976073842098252) (lf 12684845205) (lf 12684845205)) (node (lf 94902964506261946789871642) (lf 116559776284756) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1810637) (lf 1071946878650089508) (lf 1810637) (lf 1810637)) (lf 2105599)) (node (node (lf 26940786663433) (lf 1008889885857579032) (lf 26940786663433) (lf 26940786663433)) (node (lf 140750240579760) (lf 1144037459110920244) (lf 140750240579760) (lf 140750240579760)) (node (lf 16040927463) (lf 8707709977384637136946) (lf 16040927463) (lf 16040927463)) (lf 3178813))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 7527109338470707314718) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125297806) (lf 116010288349232) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129856946281)) (node (node (lf 3422724115) (lf 131952939393136) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286613) (lf 8265096200508301541416) (lf 33538930286613) (lf 33538930286613)) (node (lf 1826967) (lf 9445579720543152078862) (lf 1826967) (lf 1826967)) (lf 16577781943)) (node (node (lf 253977) (lf 1144037463741677664) (lf 253977) (lf 253977)) (node (lf 9224227824150620029082) (lf 8264961095818015064110) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 6936777503711955402790) (lf 843877) (lf 843877)) (lf 3277077)) (node (node (lf 128104447402149) (lf 8265042148516679974936) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670172896167502018) (lf 927841587118587958) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257833) (lf 1153024867290284088) (lf 15638257833) (lf 15638257833)) (lf 3391821))) (node (node (node (lf 900812294652502148) (lf 954870333587488792) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131404458746027) (lf 8265096195010743402526) (lf 131404458746027) (lf 131404458746027)) (node (lf 6510223437) (lf 738665109437841416) (lf 6510223437) (lf 6510223437)) (lf 62129454063665)) (node (node (lf 3691192343) (lf 109962102112308) (lf 3691192343) (lf 3691192343)) (node (lf 34638307680295) (lf 116559775957044) (lf 34638307680295) (lf 34638307680295)) (node (lf 1843417) (lf 792714902036152340) (lf 1843417) (lf 1843417)) (lf 17114816699)) (node (node (lf 88255274414891845003001860) (lf 756688303771942936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 34638576082975) (lf 954858786836348974) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925283) (lf 9445588740936546369574) (lf 1925283) (lf 1925283)) (lf 3227943)) (node (node (lf 10994736874783047434250) (lf 774711505487986718) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99135754527527676485877768) (lf 9371954898024021098554) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726091) (lf 9445795918614033694780) (lf 15906726091) (lf 15906726091)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p23752 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x81e0b68249066605bc732418390961dea0b6c16f02d605b464c8ca30b2632a43a88183043632b416f82e118fa33040728e5d0d72081c104834d06b20d5c25a4751995205b4651816b193205bc71b8c7d008e03940c6856f0b5e0b14660834705c232b22c9c16b193208743b04249849205bc2c985ab0466061a2c9c24902de1d4412487c119821d8410e8c99197a164c0048c9f02de15bc2d28cbb0ce608bc65682d505da1c346518c7d1c4238444108e6d0e9a1e1c64b4e1782de012c2d8818a8f8305bc2d787518086062a124c249194632a4164881b06d51b1e0a18c7c86e71d443bf436b82de0b341678c7d1982011c2d7818c8493002464f816f0d8e31f402380e506e6385c0c6856f0b4a16ac2d78e11058a32ec65e8cc10ce60dac11c8e6d041e38fc0498cb5049231e21b5c1b3053a1e5c3cc874d0e9e1e1c3e08e6919320d1c656870d06d539a62fa81fc86e70dcc654467d8cba19f4329872719850dce73786c718fa05bc7348e110d72330417083729cd308cc7344e718c3e17f42ff85249cd339a464c80091cda325c3c3874d0f2e39bc738837386e632b2738ccbd0366002464f82e119820a74339867719761b8c6614e6d993239b464f4e6f8d8e31f4072816f1cba330465482e1103539b6720823d061e32d2735c1470a4939a63638c7d01ca05bc10d8cad1cd2399672e8e649cd3086c6568183069a0d641ab8207041239a435c8e649cd332b425a8e6599820b8465444b582de38440728047188e31240d383cb0a4a12d436641a78b0e00a40d3858700521b7c08983209cc70b7c6544e4d8ea220642e84e3782de3932421ccbd008639a2008c16f0b5e1ae40c6801105851b1e36388431951325e0fe8c8d8bea21161198cbc90870b7c40dc22f19591b1e65482e70d8d1d562fd8cbc801305bc1128ca91cca31f400482e70ea91f4e3be879b909a1e22004c00903b61e6a3dac1db02de098c3da81890ad615b473147b5801a003c0d68575041d1e6e112876182de010c0c24755998216bc06f4753849a326411c825b04b2325a363ccc1097f16bc077432f82de0632076c11901d900260048cc10b5e0894077c16f01bf010c0c64009991e08940b7800901be32ec0f4879a81bf089406f8ca305e632a417c8cb5065e32b4077870907cb0ed4661432f82de3232077c225195216347328c7d038a16dc19785d507ea12fc36388450ea61f4c35f8c4707ca03bc25ec3c7009616c41f143e59cca31f421683e519720f1401a83d487cb399462383c7009616c41f2853b09f612f225fc4ab095a32e41e3804b0b620f92197c2250b1a399463e816f102e1d3c42186c7095a1d52004cc8f1cca31f400481b303d232ec2c685b7097e12ac2568cb9078e012c2d883e507ea175440d87530f660cba25fc22502de12fc3aaccb9009638da25fc3cd097d0cbe1978ca8897f089435f8e65188e03be25f8afe8013399463e82251952395c65c83c50b3200d42568e6b197616dc0e28e6d0d8e00243bd874d0f9a20541ea85d1085a197430986251979002665481c502d2107c0048c7d19520cb408c87b501de1d543b04e6d838a210c3a787b1065939ae112884182de1e6e2d28186897f14f425f46c590961e1a06fc1691cca31f41128ca901be1acc17b82b90f361d344208e6b1cae32e42cc84ad0d8939ae65482f702d21acc7328c7d01be0ae43cd874d0f5e06cc197c119065d3996112816f008e399465e8e698b560632733c77d109a1e72732c047044a32a40b7818d0b5e330473382e11cc9399e6608143195a1c345824e65828632b2731c1ad002e083a730c53d0979397e42387d09cbb1ae41624e5b84ca082a72cc16f0309395e0b7804b0b62062272ac8251ca7211c3b94e518b2e00cc0c04e4f8c16025c1084e4d99520b7c16682e7195a328c66083471c9716bc35c82c500220632724c0e50589204e3a888130ad1391e2d586a8993b09141238c9798f232fc0498607041d324e3c3884b104132361a28c19857e0b04008856f031930362da85d08c5308d4312c6250ada18a23b2c16b009e093c0cc40c390ba1d92060c0c1002e030a603cc19180e302c2358c0c980f120423b8c06990f05d4099813705893066243847b08e23062642c04d0b6e0662121cc87190a324c1218c96990f3274646823d190d3276126823b193939167228e47192e08fc63b4e47849208f46384e45993a31cc1298c92812b02542924e43812618041094e41991e327c11d8c98881b04c40aa4403881a100c2734e3f82ea0d34162857b04191826304820e8e031c0c38085869c7b04ec014441f8b6e066a20cc41f099e106271dc3c7096e16b41f34e3982de38de2d8818c9c6b181430185249c6704cc09a80289c63141409447ef900a176642987ee8baf17642af85d69c5f214c4024e2d97ca184c5f347e98856118a3acc7590fd138ae2a683ed084e122c22e4e29884e112a713c395073228f2712c54d0a9e29f2711c6ff0d7a0b1232cc6070425195e32c85750cad0d7628381288257082c10781370c12182c29241238256134c091435b86ba148c1ad4e218bea185270fc5b50bee18e270ec2870361386e09e81569c3304c40ab411998fa0464654408f997e32f43328c9e8117022c04785249c2f15fc2b68e15808e0632709c16b04aa0cdc0fe4e1181ca0b0a707c16702f9) (ReplayFast.packedGroup 6 0x32fc65a86778bee384a110c2210421164e3b8859305390c5e0ba8239062e186e00b801f036215dc1634317847205d430d81b10032016c1638c790af608fc18b461b847215d42e38213197e090464c44b7896e05f22e5c77d0f3607ea2d9c009190612de01986c687cf169c0048c83005600dc0198cb918fa0f1c25b83e68b1b059c2cd82eb02f511163c3877b03fa07ec2b280070331100e3b9884706af1f0c1b3431784263262117c223042107e60db8ca8834313e4273418d993e072465441858b8a05c40048c8302ce311c624818102f216242cb859b0b3a06cc65e8cc119721ae41e385870c3617bc3708403062601740d740df8b96139a008c6b91c2100260048c9f030a06cc06f8c9902d607e40ef8cbb002206340d08cad045e32d419b8c970f0e1d343cb829d0ce62112117c009193e06140fc81a1195a063400881df1976037c64c816b036605bc1198cbd0bea19cc2c58757053a1c343cb8cc10e9a1e1c1ab8c9719460ccc18786b9058106861178010831b037c64c8009193e08f465a818503f219dc0d0823f18f208e41ce80890175004606f8c9902de16cc008416d8dd213443784011830a07e46548009193e063465a80df193208f40088cad02da2bac0cf8af705ea328c1b884b4831b0044656818d0b1a19dc0fc8317030a077c0b6800916060ecc35785ab088a0d7408c8990831b07e40c281df197605b40048c9f02de2bac1428cbf008619a40c68e47160519f642388188cef07e406f8c990012327c0b7874e8b1b07e406f8c990012327c1208cbf0b8e08e40c281df197619cc3aa867c8023002464f81f906c6037c64c816d02de0044651833915f20d6c1c983950e9e2baa008c009193e06140fc81df1976037c64c816b036605b433b8cb5047a0cdc57581fd033e1e1c008874d19821e5c3df88150b1a0a741b486690ce632fc65e85ab0bf61a2a33bc1f901be32640b68009193e05bc33b830f0e9f090411f8cbf18f2171c02d8e1c8b6717d442141f981be00247208c8f193205ac0c281b3195207d42d285b303f2328c17b81970efa1d3c3c480ef06af037c64c816b06ae325a0fcc185036632a464781f9196a0be40b6800901be32640b58e410b66065c73d877a83f3002406f8e4103f205b433b46a982d61dec3c381990d23001c0ff467795d60e6c1ca84b483f316cc06f80091c82323c64c816b030a06cc0fc8cbf0bee1a440cc800703fe1e1c3a6879701be06140048e41036619dc64f4691830a06cc0048c9f0ef61d343cb86778466023c14e41f9830a16cc00481f501be39046478c9902d606cc2df81f905e6065c3bd877d0e9a1d3c3cb8789192e0ccc33b8c7901061a4233bc2f3030a037c0048e410366327c0b782891cfa006414e839f058a197435441f98012037c7208c9902d619dc64b8c8d03f23272646c0df0012390464c816b0cee1a4664681fe8cef061400481f50b7e16cc71b80df1c82323c64c81b3193e05bc3c387890e9a1d3c3cb877d0eca31e414e865d0d2116ce0048ca901be390464785650b7232fc73b867705e60bdc17c8ca3196a32743c3874d0f2e16ca64ec0df193205ac0b6816f192e07fc1998083058231e435c822f04660a246608cad197a1c345ab45b39952323c33b82f9196a0bdc65182f3030a16e465f85b31c6e037c0048e410366327c0b7829d0cba3854348c2890d22006405d83a5072e194c2bd82c08d23327415f4677830a39dc64785b9197e159c00481f501be390464c816b036605b464f816f1cfe001c0058083032a31e43bd877d045e08cc3a6874f195a32f43cb87890f3a325c15c829d06660cdc6518677196a330c1448e7d0d2200642bd82c49cff06142b28ca901be00247208c9902d606cc0b681ff1cf61e1a73ece3701be0024720816d05122d3c1ce80ba9cef010c73b4e7b8e9a1ebc1964e7982be0caa73bc009030a05bc0fa85a5031939d665f828918f139ce3c583730ec938de0048e37193d39be2fb8cbe993b0e6416186a98af6194a06fc21d02de1aa42d280de9037180431046a98d5208740c2816d0012327c65d81f504f632fc3348b030e8e1ab2354c21d030a05b4004816f193a323c0ef808d041e1804303808f0d511a462df86911035392e11c8699009e32d472581989ccb1ae46604c9d82da002464f816f193a2baa354c6a91605398e0a980ba9cbb05a411c819703320bfc0278cb504fa31e2725c5b904fe32fa34cc23902d20be40cb81950b72013c65f828118f11a2e3848621198619743458699197e303465d4e3f908e209271bc0891c2b033463c4599878e0f9e22383e6895b0f142cc84ad07a911160b78e148873111421c8524830b010c0c247c1866e0d9a0c5c16f0b4a062a0c2c00902de062c2d285ab197606143a386ae830b1f046608185195a32f43868009193e19cc0b68bc09c4305bc0c54c198f0e1d343df836690530f1c1f3481b8e4e194a3b0c5bf0bdd1d5e30a829d0b26208a0c2c16f008608bc0c2475180b606b22c9c84d0f310dae0d481ab002e15d410942498b8a32ea103c5af030f05bc0c3416d82da0924199816f040e32a41b58ca30ea2330417385928ea305bc725459398fa011c072818d0ade0b1225ac16f18310d660728e5c840f0d64651820710350d6610e8c9902da09241abc3391035086e3ab8828840f081c0728e6318f9)) (q (ReplayFast.packedGroup 6 0x37421c8ca902ea00246418011152910e665481750012320c6238c49036e07446478cbb0b8a06ac0d782a50032017c02e82c30ade1aec2f783378a06139a024c59d0b2e32e465e8049087238ea0bcc0091906059c2c681790b6632b2008c2e305ca004463e42bf8d160afc65a83371976037465481b30012320c57c8e4906f20a8c575433783661a2c06e8ca902ea002464181e3191e0be43a9877506590afe15f8cb501ba32a40ba80091906059c2b481b703a21efc6478cbb19321d3463c8253010617fc6568337132a07ec1938789109a1f1c64645ff9952002464181d1197603746238c490f8232f434e859f0c4218942bd85ff0bfa14fc64385248c6705d407282c50af618822b4c2bf0d1632d406e8569193218cc656897f02860462319c337153115a606e8ca902ea15a4132875e8ad305d406e8e4f057e1a2c0048c830efa2134408897f0232039419882c5198215ec35886bd0d76166c10688b90012320c0b38c4904c6099c1348c8f197e117c2dc8abd0e5e15a43198ac68f7f037465481750012320c0db81d1191e32ec2e287be8f67171c63c87af80b606c215fc1750246039415f835d82120d723bac1670f5e1ecc42588310ef61dd40cb81950abe00040bf47c18012320c34580dd195205d40b381b3036e323c2e2874d18f21efc64c85f50106094c0ff878b108e1dcc72886c68f7f098c105801703591d7e046820a8d1732a4004868b1905037611480dc8d170b8c1728c7d066233021acc175061e17140f1826b0355037606e8e46866305d41ac40ed8bee1aa206eccad1952002464182dd01da323c0db858d0ee221343d880dd022e0cc2076cca90012320c65682dd02ea059c15380ed03a232ec2e2874d1d0231e465a808304a60cdc0fd878710961efc1b4822d197a1c2c3868cc306571b8c66040ed9952002464182dd01ba045c2c6876f0ee2212c42687870f6203b4195826b04de1a2a195c1750012320c0b38e650356006402d85770b8e0b1c63c8cbf0666020c2fb82570405092665f8c79030b17dc12b808303fd03b6654800919060b74179832a8017002c0d840dd82ea38dc647818500b609b41248217193232a40048c83045232b416e858d0ee6211c3e1800b03620c3c3e08cb48017016c73282491952002464182dd0b1a1dd4418875f0ede212c3c385770af2068c2e38cbf0bee03740ba80091906059c1638333040202040058029008203b2732c2491952002464182dd0b1a1dbc425878702ea06b40d485c7061e1a2a3a6c26d0b8a078c3a84249995205d40048c830366074412481ac830b38dc6478217193231e40c2825304ae399465a4185842e32640418e37191e32a40048c8302ce08a465682dd030a1d342c6876f10961e1c0ff85f71ccb32fc2e382a71d0116360048c8302ce16323a6c0091906059c65a833703f61e2c423877302f6165c1168cbc830b32a40048c83045232b416e8e37191e1d3410b8c9902ea059c0d981d1197617147408cb5066e07ec3c58787108e212c3b987bf030a0da401b822d197232f41e385a30e1a39942c34e37842e32646548e851c6d2c0e027824f02ce3a2c0cc855f0aca05ec5818e829d17059c3bd877d109621343b7878902f615847414e378012320c0db8167196a0be41148cad05ba38dc425876f0b1b05ec2c681790b2e33041f38cbc802300446604e8981ca3a1e0ba82be9d0b32a40048c83036e0ed415383b1195a0b744bf8ca90012320c65682dd1d0e14e47424e87995200246418cad05ba31242ad8e859952002464181b71cff0594560432d865a32a2724c1670b2205ec60cc32d0ee221343d8474d99520024641822d045232f46568c19191e06dc3a682f30012320c0b3859719520b740bd8773108e1f0c72483331cfd39262bd8e489d07020c12781fe9c93002464181670b2e32a416e817b0ee221343d881750656392408c474d842e326460c8c8f045a32f4114874c9cff32a40048c8305ba0d9a354c2510d511d360048c8302ce32a4656859705ba06dc0bd877510621d7c2bd81750e9a0ccc16380dd81ba039407646a98b721aa2076c009190631f40198ca905ba03b23a6c0091906059c6548cad0b2e0b740db817b0ede212c3bd87870e9a32d43b988470f860ed4661870b06d11d3617c874c983332a40048c83045232b416e822d197a165c2f88575042e32640b38e7f030205ec00181b31d0232d419b8c1904013a060ba826b061e06aa73fc229195a17c40048c8302ce1dbc42587871cfe08041998e7c9cff1dc442687b1195200246418229195a0b742ba8175010631e402d826d035a06c40d982f3065939f62f880091906059c10081ff066e08e465a830f0dd1061665480091906059c0c081790b2206dc65d8185191d39ee3718cba9cef059c0db825b032d09960048c8304c609946478cb5036e1a62723c21719311c9e04987269c6f1dec3c3874c9c27002464181670cee07ec65f808304ea31e264ec5650339325e04680a2991b05341c64b038d8a1dba422c17510871ae4161481982ea1af4161479b90021f52393c267041d1bc630f856b0b4e194c66087270de11e5e0c1876e8eaf00246418167047209cc73781fc8eab10ec22485248e9f013c0ce474d849a0cdc0fe81fb0aca001c0ce43ef87de00a2378c70919851ba60ba85750af606c400c82c68d17) (q (ReplayFast.packedGroup 6 0x328c0048c8302ce01246478277050a0a0c64c8cbf18f206143c588470ee600420f9c00319460024641817905b2330416b8c7d02ce05f4015803707ce32e465e808f1c7610b430b4049809207cc65640498006328c0048c8305a201220f9c00319460024641804901db0b5c3634049809232640048c8302f22c0c3b78c7910960a240768cbe8093000c651827f197e16e472e877b10961dbc0018ca30012320c008c17900170b2c65440038012320c0b38ca90016327c0e480490d160afc3b7884b0ef6000c647801103e632d411a8c9904fa392c63c423583e632d40088003191e012434582bf0ede212c65480091906002c64f81c901da2c0c73a41f3802208e40018c8f00921a2c15f876f10961e1c3bd8ca90012320c0058c9f0392059c17c8699032e065464c85650d21004665480091906002c64f81c9000607bc0088e4100921a2c5554011802231e40018c8f0092002c64f81750126196465f8247047900460018c8f00921a2c15f876f10961dec65480091906002c64f81c902ea059c1228b03009e32640cc85b9197e023432c400380921a2c15f8771109a205c3b7884b0f0e002c64f81750012320c0b38c49000632d41878317046a1ba41b38011042631e464c8083030a07fc65f85610aca17d42e38cbd036206ac0f9805f03ee19542cf845d084e187a11ac003196a012434582bf0ede212c3c380091906059c13b82850506092464c401180b603740fb81a8800732a40048c830016327c0e4804904e60bcc18b868b02ea000c55581f701ba3852001c00b193e012413982f3062e32a43458009190607240b382bf0ede1dc43bb884b109a20043c387990faa0a7432e832b19320cb463c8287197e023c2fb86770cd219b40ff8cad1976330c00182350b3e1b8c66086290c6610b4223801118f90cb600580cd193d0cae024800b02ea09ec047822f8c02023411742739952002c64f80490d16002464181c918320afa11ec0490d1632a40048c830016327c0e481750126390c32c808f0b260afa024cca90012320c199804919320d1c65682dd080609ca0fdc2f90b7239da06ec5c50f5d0126654800b193e037465a83330012320c0e4817502ce08f41958049195a09cc3b78771109621343c387c5088a1e640fd81fd191e0a7404080830be2171c32e8c79050e016c3298e1d01761c64179814b0721012606e8cb50016327c11e8009190632a419981c902ce311c624834b0692012415f876f0ee2212c42687870f3239a414e8cbd0cba1d5431440498016327c0048c83195207240b38c4718920b8c1728c7d198216cc024817d0ede212c3c38e6903fa32f42f88755046a169c31340498012320c6238c4900910cae06e8cb50016327c11e8009190632a419981c902ce32fc2fb81fd0f161e24423884d0ee61e6414e86690cda32ec66182bf05ca0caa15fcca90012320c0058c9f039205e2139cca90012320c0058c9f03920b742c640dd866632a40048c830016327c0e48167069a0d141a8834f193232b416e858d0ede212c3c380dd197e09042fb81fc81bb32a40048c830016327c0e48cad05ba32642c6876f1096059c06e8239050a111464740dd995200246418cad05ba002c64f8c99039216343b988470f860da43b8884d102e1dbc4258787188e312406e85f10ac215942fa8cbd03e61d5437841f399520024641800b193e072432e86890ba232ea06ec00b0012320c64c817502ce08040fe80831c8239b43d94011895a32e2005c01102ea037415f81191932002c1d88cac8233023472d400b86b20afc345858d0ede212c3c38011001609cc73783568017046465e8359057e1a2c2c68771109a1ec43b7884b002205d41b681f3197e17dc3548c8f061e016c00541f381120afc34583590022037400485fb0d1e0abc19682f307ca02ec1d286530b8e16fc0f943e582ea0064163856f0c410db608c8cbd06b20afc345858d0ede212c3c3801101ba05d40048c8302ce312463c80831606323c1878e7d030a32fc2e3868f0362195400c805f058e11742b7843b0c450d9e0ba861a82330d6415f868b0b1a1dbc4258787002205d40048c8302ce17d41ab8119002e0204044836703fd0d5e0048c8302ce08e413881ff010631e208cc0dd06ae0d6415f868b0b1a1dcc42387c30146010408c8123133225ec1b68613055a26821abc5f50012320c2cb8359057e1a2c2c68773108e20941f28010857f0d6400880dd19520024641816706660d341a28c99195a0b742c6876f0ee6212c4238787104a1d5c15f8cbd0b2e17d41008081010631e41ab83e5885a186438583e4857f00441a68c990012320c1a28cad066632a416e83590b1a1dbc42587870eae0d3c1a880dd02ce311c6248755057e07ec040808306ae31e21acc0111952002464181b703a2323c1ac8cba857f3124623801106a20d3c3aa834d193203740ba8239057e005c044836798f2095c1278cbf191e171c18781b0857f08e41ab82bf18f10d5e051800d072e02ea15fc257197e1a3c3124011857e32a40048c8300220b741b88cac862708e41318e131931004615f8011066632d406e8ca902ea00246418c4906e204dc65683670f86211c3b98179036e07446478cbb06261d3463c815d029a285a008c2bf087206cc199801102f21dcc1b8884706ae32b2008cca902ea00240088c828873) (ReplayFast.packedGroup 6 0x1c4c428884f10a621743b3880510be1fe4390871f0c56132c26184c7029e155c28980a5089e1194210845f153d063636c86c909f61cfc1cf86ef0e561cb42df852303190ade296812f0dee22cc45a82b306f60d0c3db885d109e1c4c39887350e722aa455286d5033a1bba101c267154214f454a86c909f61afc4598131056e1394082810b022225ec1618a97064a0dc41248a9915460acc10182bf15520df46d942bf952a0acc55386c9116622d439f872d031a18fc3268aa515261ce415cc3791b910ade1338aa109f61afc70c820304922a8a101c377154e0d8c2a1852d06e20e741d28a99152e2aa437b87350da2080c389429d81ea03c4014428f8a622a9a144c5390ab10a0e1f6841c84e7214c428426785062a9c1b88a99152a0d8c35f82730a0e13fc4bd8aa302c227fc0988266850715442a589ff04fb058c5514273954e0dc454c8a9506c61afc1248aa304e609ee0b189fe84ef05844bd427384922a8c27586f70a62127c098826712f6041470c8127074a03a455484b30e6a09ae3f8871310922152133c4eb0dee14c424f80eb09661fcc40687a510ae1c4c39a8aa9074a055c0888a97064a099615982f0849314e411ec7490ab108d61598342845f141c0fc422b90921fc2110c3a70222386a101c71f10a2214c42f41fd8dfe1b542a7873f07321caa0fcc105024d07ce7178850833b1b542a785db0b0e1bf431d8728832f0424093418d89461b2c71a858682ff20343b5417d82121b7418e41798dea1c4a0bbc1051c35050627d86ea81db04ec0ab40df806e05f2047c4f90a7a12ea024c6d701bd00462bf857500aa06b2005c80d0ec500160058049000a327c0088cb50472000c6518009190632a417a81c902f21dbc3b8884b109a1f143d88e790719002e0018ca30012002c6414049802232d40018ca306763264076827b02e60ccc0028c9f047208bc04781410ee221343cc80490539050600280490012320c0088cb50006328c19d8c9902e60ccc1178cbd0b2e0cd46568167096d03b60088cb50006328c19d8c9902e60cd46568333000a327c11c80091906059c64782ff036a050463c8281197e16e40cb877b109620843b7822f01da32f42f8859703e5050600280031946004465a8335195a0cec64c8333014a0a3c30380ed82e602341104005802232d411c800319460024641816701da330416c859b0d66050419d8c9904ce098c1348c79191e32fc02782ff0b7206743bd877d109621343b7879d057200140fc817e8283000c65180ed19821acc0048c8305b2004465a823902ce050464c8177191e09b40fe8c790106080c3c588470f3e08d415b4177828232640018ca301da3304359800919060b640088cb50472059c17f82b70f4220c43c0878d02ee31e413a8cbf0bee16e40c641778106013c64e82028283000c65180ed19821acc0048c8305b2004465a823902ce099c131826918f2323c65f82ff009e16e415b8e67033903b60048c83047a03b42c485970b2232f465d869d0282086440d4141847a03b40088cb50472000c65180091906326419d822b18f209b4647814105fe1e2c42381768283004465a800319460cec0048c83047a03b42c88cbb0b2e32f411c8e13028232b20bbc5630abe059c3bf879f032e05dc15b422b802232d40018ca319320cec1248cbf0012320c11e80ed0b2232ec11c81670106080c3c587890dc6211c4268ca919861dfc3e3871b0455092611e80ed0abe004465a82390006328c0048c8302ce09a413782751932323c63c833b05fe013c041819d0fa6080a11ec011196a08e40018ca30012320c0b3856503fa323c17f823d197e09a413a8c9918f20cec02780830b96067211ec5f10bee17cc64c8cbd0432169c152862083fb098c1378e6f193103b60088cb50006328c07681fd046b0bd465441fd802232d411c800319460024641816703fa32fc134826f04ea32646478c790676013c04182030f16211c3bf81f9032907f62b38011196a08e40018ca30012320c0b385b9191e098c1368c9918f20cec04182030f16211c3cf800b056d03b60768cbd046a07f465f4235802232d411c800319460024641816704d209bc13a8c99191e31e411a82ff009e1e2c1b9819c83fb03b465e8011196a08e40018ca30012320c0fe884d0ee21e2411a8c9904c6323c65480031946002464182cb036e05e211ac167067639a2115c011196a08e40018ca305ea099464c833b071d07f60768cbd002232d411c882d03fa330c38d86610c6d07f673d881701da32f432f8009190609ac2e840ed802232d411c800319460024641816707ce169c11a8cbb03fa32b4115823d19320cec1248c8f04da31e404182030f16211c3b980ed04d7074465440ed8006328c0048c8302ce03b2124c011196a000c651823519760f9c0fe8cad04720024641816705fe06ec0cb877b10961dbc076c0ed02fd08f60088cb50472000c65180091906059c133826304d2180463c8c8f197e188402782ff0376197434f841f19861dfc38d8847105e18da11ac3e7028232b40fec0031946002464182d1002232d419a823902ce06043b7884b0ef61e1c0fe83131932323c13382ff0e9e31e20a0c22b0d3a169c31085fd0c4a311c62481410ea906360ce80070405004600880091906063413581f9191d063600880498012063464140118006)))) (q (q (ReplayFast.packedGroup 6 0x127c25745578a86155a38fc5470e3d053e2a4814e8e43151c390471d8a8e1c72392c5470e49115e2a2845688a3151422844558a8a11523c6c7cb0f7914ee406853a8f1321343e74771909a1dc23c3c84d1045133642484cc8d6b214c35a478190a61f7a3bfc8530f4513e642e84f88ef721743c847758f9220ca3b9c7c9103d1db63e487d68eb720043ad476b909620aa35ac83f0d69144e3fe85128ec71fec289453b8ffe144a27cc7f90a2513363fb84cc833705a40cd433b8a860cea1a4c4f90a760d223afc1310e4704140ab46778a8e1c8a256c5070ced023e251808e806b00d425640dd82e203720c2c16b03091c9e0b987268ea305c43a8440d8aa210323aec1731c8518260b986088eaf15343f4465982ea388a2adc1730cb10f7e1e383de831305bc0c441af82e206ba0d8c1710361082e0b9820a8a97152c2ad41ad82e206b20d5c171035506a60b881a88977128c25d43e1878e0f821f1c3c707c511762a6845c8abb152c2ae43f387920fca109c173042508360b9820c842305cc108420f82e6083a22fc54d08bd116e2a6845a88c3153423044638a9a118a394c54f0e511d560048c828007000c65142c582ea0b12163c175058d0b0e0ba82c2858305d4160475382ea38420adc55102b505562a8815482af15440ab472b8a9e1caa396c54f0e591d360b8874c8e9f08543da47458aa2389239ec731051105762a8815c8e5f154470c41598aa2056238dc03900e91bc627281268dd315341f684e68dc70b9c1778d36892b152c281874509291b1e71f87d08d6718dc42b46b18d7e05b2354c1911af5125624a855c8d3f21243ed469990ba151c42d871e8d230acc6ce468b8df2151c1be86d10e3d19de36c86ee8963127c25845598a961562336c3eb07fd18fe41d879304c118ee36a86ea8c6f20343f946338f961d72314c85d0fc10afe0b982be8c470e1c185424380d2090a30dc27710690d2625183488bff20ec41c45f189a6139437545cb8dae176c37341778aa205da2d9c5511c35166e3e5879486170644185459390c60c6e41d879286330c64272831a8b1b0d94389458981ee042427e81268ad3145c28c835e84431544110456788b203022b1c12f0ac30c242a0c3430f4e14d642987b889bf127c1e784ae89731bd413342b78a7a0ada25bc0890051111642e87f5099910ee2a78357074a13943954439894639821f3c86306cf20ec3f343518aa20eac70d4135826a092455143178a8e0e2c18b427b87260dc41dc4135826a2a5c13d82f982620caa09ac135154e14b41a88aa90dea1d1c55287310a8e058c4ff83e705f2216c281885d1536200c19dc4f10906155a17cc135154e0d4455486f50e8e2a9439883e710b621743f682f9154e14b4082812701ee0cec1b38a94883f129c292438f811600a213ec0af005104d609a89ff049209f209ac24915460be4098832b152e0e3c09a88b30a0e04143758127074e1b4c07b8a99152a384455082b3154e1b0c6e842898a9613fc14444038db21baa1f3c5510a8e1b4438f871d06ee0df41c3862d15322a4c54f813d017205621d3c551074d03b62a8839d01da014c0ad40ed8aa20e7419580ed027200a21f2c4dd09ca0e9e1cb8e1a87231f2c3b6438f84922a8c1a88aa90e6a2a9a1c6c30906db21243d4436981e600a21b3c6c315410d4609a86d50e7e1bac269850709fe25ec551835106b3153c1d2872b0a46055a1abc54f074a38621a8c16113fd0d3e37e86fb0b0d0d2e2a786ff07561cba1a4c3d709710d1e2cf8620868b128c25c407f901a202a03ec07d001a01fa0cec5e103390cee07480f71542127c27584b2831b09bc1904135826a2aa42a7818d154613fc39e8288866b1cfc1de418d82c627fc09a8aa9031a1cfc196c3a5077904d609a8aa6862f18bc390423d864a0c2209ac6bf047a2a6409a8aa104922a8c39a86f90a620c5c389836515290cae2a8839d0222055a18bc6bf047a2a6409a8aa104922a8c39a84eb0a62127c37c8547031a214442b8853101a201442f87f30aae12cc074831713fe099c0b08a9712f6065e2838196862f04c40a4853f08fe2a72189c507024d04d629e84fb0946063445988b504922a8c0b2897b056e03dc09a8133024e12ec0918107007e00a2187c7cb0f590bd628185e70ddd08f61248aa3047a09ea124c54b09fe092215fc601041d0a3e401827790ba216a11ecaa70aa209dc1478aa309fe08f2147c551072e0c3a13bc27715420a3c0c6853915461cd437a855105ea200c42e885b057e0c3e0bb82f982ca25ea17ac4eb0a2e1bd424f85470d7e155c17a82bf10b621743f6884f0a7e12bc387843115390bd609e85511166386c1af810b0222210a15fc54706ee0e9c38f86d1152d09de29e81370d920634459827713fe15441cb81591c36042c08882c306be0d6c3818727077109de0c68277056f03dc0a44277840609dc55142678a8e1b441c4871e8407152c101418d84ce2a845538a950d961b2427d83630d7e06342a884df0a96153c26e85410a9a27fc5518aa9153e14b439a86f50e262144427885310ba217c3db8371153204bc1c182b706861c8454b82b10c6a0c741cd8a92840713ec29a823c831b080c4ff854904ce2a8429e8aa7152a1b2c36484fb06c61afc45988b506e2092454c8aa30dee04bc29682b7152e063455487350706) (q (ReplayFast.packedGroup 6 0x313c0e48c5698a706f40da8c529d43171402a81ae9d3f17d40ff4e9d992606125bcc62d16f13a6e2e381aa9d33016c0d44e979d2e2e2a5bbc54d0aa228e40548b769d2f1cd43998b829d2b17cc30b4e93889e387a748c03b00f13a3e02a81ac9d1b01540d44e8b80aa3a162e281ac9d0701347364e818b8e06b273ec5f703fd39ee3348e798b6a174a73bc04f04ba39b230ac5f30c2939d602a80288c2b198438586149cdf2abc55a8383140139b62dc81989cd3024c2ad49659cce28340b289649ccf058c0af89869ccb171c3a84e618a0e1bba183c2df05c6353a182c30709960c1272ec5030a0e01ea72dc02f1c1d34be140820e8abf157c2b286169a23344468182e91a55344616982d119e5341e31a872088a70fac236845299ef33dc6888d3b05ae36d20a9c153078133de67b8d0705c634ba67bc2cb059a33da188c0e706220b0a22dc5fb0c3d0fc632083f108b539462cf85a70dcd038e278846d0aad024607180910051393e278852d0aad1f1e37c87c69c9711cc3168e490e3a130c26485570fea1142724c86310ca0d9c03f84510982155a723c4f1090622ca721c08d0425390601f85a3081e0f8a71fc16312d9358e0c883871ac538f607b84ba9c7717fc4044e398c0e213271bc643092e1aba22ec45d0ca924fe07282c6926f064409a493388de24fc49b847d126524fe2418479127d11be4ab893508de250a54dc8c911960acc4674157953605940ab420d84d20832717c5551ac90836303820c9c53079c72c49e793ce38a469982e719e138a617282e31a11279e6dc8d0305de34aa381c5ab030d0f462e383d08bd711fc24489e686bf04f41af835b0e0605621eec5eb07b9389e29585569c4b14ac23e85569c4702dc05880289c3b125c70dc6af08b21a9a70cc047009612ea70ac53d0c6d12de09c872f026203e408784b702b1374628684508d7b056c29084e308c5146616086bd0d761caa13ec1391ba21cbc098815901f2043c13e45178a2e14641b04e138082011425d47e786c21f9c1ad4e118272056c0ac810f1c79374629e872f027204c4269810f02b212ec044804500512a660218a989b93022405f4db386e20efa661c7730ef1330637c88b2997f04f40ac4cbd89a6138c20d415782c625ba09cc1390216055a65dc2d5061132e632583c4996b042c1d34cad939e0acc4ed4ca388b2126264ec42308a93266102835a991f134426983588fbf146428b83a50fbe14de1d2872a892714dc2494c8d8dee184c38a4c8781720562642c0ad0f931f240a74c838266052231bc13706e20522178c4b30c6e0bc263ec63704c931260238c478b5e0cba60ccc1907160e045274c19945e0e0c5ac4b2996060df41c48a3096070e141bc838714d12af64fb815f15152aa633b828f0aad170e29784b28b83170c2e084e6954f14a42594aa593e6057c5434aa382d6037a550c529091222ca54fc6d1116722cc2ab4a998b562a6254ec9cb02be295a54dca6302be275a54cc233065d2a5e2a8854f075d2a5635c87528c130d7c304835a952712442a542bf84460afa104c2090b0d27fe02080fa8f4b0c3c43346378c6e1e92249c4930a9509961b2826492f71b441c6886087bb0fb4247841c811f0f7407c808e9173086c30b46458c8a1cb245ac6d9108d22ce34c880290bb140c2f3841490b713fc20148598c5e19da429c2990c5e1a123e4c7c908ad214637c83810e3d2136046820e8e37015438d484b88fe1214594484987961492423c74705e9210e152883f872a0eea389c3630e2520ee361858c8c9f0e8c327872c907316fc1a747c787021f1a419c5a70bf6161a418c73f0c75163637b858c905f17b4377476d873e0d3c395464b8eda1de2280c5010ab1192632586490b0d20b62d483e2827704ec058815487e70fcc27345598a72156227cc6f709f11e361a1878d10b120ae083807890470fb422d47d5821204a2219c6130faa10ca40fc04507c1206e28386f11023141c2f486ee8f7b14a42758479079e1ef205ac5e902d902be05780b500510f4602d83d0901b14fc71981489017123471448018e761b5437747ff8daa1ca23fec6d10f6d1fee2d888288ff3041420647f789ca04a23fac36710111fce08281288fe3143421a47ef86ce218c33b47e9808a0f8a3f3c6bd0ea51ace359870e8f831f0443147e1816e10323efc4e502ad1f6e029840c8faf10d43eac50d0e1d1f4e29880eb0d8612ca3e8c03f00ed1f3e02980768f971bfc39547c986ce1da23e3c62f0e411f1637a871c8e4f143438e408b8116028a31ec4290c7a116a381c7030e4d1f0e2f9858b0ba6185c3c388168f830d9c22a47bf87da11723cec0ab19d5044e089879c895f1fbc25747bd89621ee62ec88050aad1d663ac883c8f6f1bd438f47b58c261a0a3d9c5cd0dd91ec62d683e28f5f109c22d47ad8b460f8a3d4c42308a11e8e31783870ced1e8637a83168f3f0fb420a405780ae139a3cec10d005103b608880ec825705cc09546238da2188a0cec73b03391e660218e388dc70bb437140df8b3a037a1b5c17306d5046610b81188f2b05a47414793838e32123c8c16b1cd115161cb8e26832b05a40ca43d182e238720ccc169033107fe0b581fe840305ac10043c5878a0f421e9c3c507a50f561e283d482f7059c0bd418182ce0602229c54508a512ce24f84b2895f) (ReplayFast.packedGroup 6 0x14b4275826a9e6700542c34f318b4e1b32797c70f05c21c520d3c2bd034d3cb637a87149ba319dc2648dd097870a3c6834bc197822f1439c8bc297831cdc39a8bc09e571cdc39a89f890930c9c311480b894a21223abc52d02f11876213875684bf0a64053838b0c5e097a246c789102d122e14c8510883f019400243f1884e122c41143d9891a109c1f8854d07da18f420f861d07b2202a20fc5870e02107a26cc6dd073e1cb21c7c4d9020e0e3a3f7c62d0fde1ea276dc52b1db53ca607b81228fef13443fb4bb98b5220a25d6cbad0f7a2ee2793c7750f093c960238e589e4738ec34241bf837e3a0a76bc17502e60d6a1c2c0471dad0c2e080838506153c862d485a706893c7e298826a9e3b0e7c1e04f1b80a600a2219c53308653c6602d80ba87af0f5c4204f178eea1de21eec07307b93c5610e8c9687bf16a41ef43ef87920fba3ebc78104e61f5a322c6dd075a1912789c09902253c46309870e99df18c4677451386ce144a787cd111a6e36c416b8d0c9e1b1e342c645258b0215f41e5852488570f2c215829c9d5715e41e4857d07963aaa785c3bd07860a941d74f09801a028a783c0891e013c165f48385170d3c0e112885a9e03014c05d4eff874619123fdc32106321b6c162476381ee21040918073007e1ec2025c04b0ff512f61f083df097a00fc2d181f6899b13343b14efd8ada15bc3824efb81ca0b123dac7b511013be60d481ab00ba012277bc1ad00ba0c726c5c3391b15069e0ba82bb034d3bd677a838306f62fa277acbff07122f22779c29b1b411eb60af89f4881310243d64ef185460ee2777c1370dfe0d82776c2a70785314e14f8c529a071d2c6814eeb80a601d2086c319064204341624ee9822600a40d283209dcf085c64b4ee585322d7a771c29913653b8611686249dbf0a645aa4edd8ade15ec30f4549937e0d944eb44f98a9213e276dc42308ce18d472486769db3030c0a74ed78b5e388276aced507060e2c5b44ed597fe0dfc5c341a18a9a0fb40d04ed382261ba23b6c6db0b0615dc3a0876c9c6f38dc3534ed1854a0efa767c16302ca25b23e5c3990f951d5e24787569d9b1be423f88b29d9718d472440e182621cbc0ac808901c13b2637a88b2895f00e41dc832103c2015403c447988f20f3c257855688bf117c23183ed09393b1e14f83ba8b6713f42d94759890218c476287590a213b163188c9c8fe3003400780ba81f320d441b82770f021c7c28487f081e703cc07c80289d8727fc0a44ec18792129427347b1908213f43d885b28de313443784ebf82ea05c418f4ebd858a0c7a20ec41d082e168c41443e38a7a13f41f14ebb80a6373e01c80789b3336646e783391be9392e42f853506851d5e323882287cf19dc1f38c9c89f304bc27c40b381661d5a714c899113600a2709c8ab115a00a2092c10700de0492646c61b0d050f8e42085b30b5a384c1f145b381ee10e21d4c3a90b6530663098a2681c3043c070802896531cdc72547a38a663232183c6d10f450b9e17383068f43306438c8b288d6b1ccc3d044a189421ad238bc5290e2d1c6e0f0871a90b700f471447d38e92216a0b3c4ef0fa5037e0b380de823305cc08c43a7820a0e9a6e8c62d1ba21c820d0c4a30341114623683eb08a13ae609e81549bfb1be472544f389e613bc4a54d558e8e0f0a69ecd551bfa0b841758d3c9bfb37646fe82e51a95379675c88e49aab37946aa82dd1bf9279e15989e684d71b0c13584b29d73236430988e09d6f21042c085710d993ad62758a9e9d67184c758c85f04e61c3a420c53d10813abe36a873f1cc1149638285249d5b15f42b8861f01421882703c507106138160b1895e9b5738146d586651c0d3aae32984629d53079c0c44e4382c6057c44048f78c6218b447b4e3d878e0f24282841a9b6f0ab42f481f486a70d4c29242379c8608da698c2ad0785340e15583c290bb1b746db484189fa38f225dc3c70792217221dc1e9108108a611487370e72161c39883c7004e34c44b18ea906ae1f7c21d82f909a6041431b89150cb2249425d888712620acc192895301d6340a754c3c70daa3aa427d853d09753aa645686cd0dd6141c0b088869bb713ec25d4d318e6e1ce43988d309b83141c25283c90db236de08484e69a63161c00a802712c634c407b8d4d82ca221a698c6cd01f6141c31d47bb8a0620ba114c587121a1eec2c38db71a6208a446e4d3f8db21cb2698c027058a0054753865d1b823aa448e839b073e23d4329895f0c5e34c46a68d3f05a2376a6a6c2cb05923532754c92d05662374179801d054e0a7c45f81af11ea3a8e19181911ab9370639883bc9b6f07f47514d319a6236dc16e8dc09d4f0cbc1538e208f771eec2c34ea589f6050c25d47bb8e620f0c1e087bb07463a8e4af873312b51eee1bb836311ea256c399895f074a07f41cf88a7125a247408087bb056624323ddc95b0dee04bc1a187bb02fe029c0a747b582be229a3cfc73b0ffd116e22d861f0bfa1ca238bc4eb0aad1ace29886b30965144624087b48683123c3cf433f8682144419f47118e22142438b4d2f8126181c6974793801a005c0514599808a16a42cc42bf811a0afa0b4c1690f253a862e281aa98c316940f5803d0311315e0f28ea098ab104c03c4c5387360ee2628c0990051313e6278c6118a206dc62a4c4f98a6))) (q (ReplayFast.packedGroup 6 0x3dc27e81f914b209240b18be496271cd45f5497d81422c4a3cac24917c91bfe1c086350df21c92273c4590cad0dfe273837f0702284a273ca0707162b42203c4e7080e04a22e0cab302c60594500875f12f90c660ba81710631159639b873315c5156e2c7855a89c704f437f83ab06c1136e2dc85f704a23dea26ac1830d8a1d942b28794899f136c26784e309aa17040f684070bdd31ee2388c7b0d2e338c6734c7b99da33941fd8c7a99c731e41fd8ce299f338046c982511af51d063a0864499431b6428384ad0dd6168479b4af180e638c254bc2951e8923ce14b863104c11f8608387e08043006c01080be90bb0dec67c46e38a9e217202bc10700ad0cde1248af085a717bc36c833682830ddc1da83b102821b8c5b48399072e0e4c5c38a3715e20a9c1558b8315662d7c08086d1170a1ccc25c886106da2d541918ddf06120b441698d43070a3452371c6e316be0e7451b83b51e9623ca371cb85152e32844d986e3170e0ec41da8ab3064e34645c187330e0e377a68cc2ab15e1047e031811e99431b8c1798333075e05040828313066232845aa4cab9bbe35440db8d7a99431b8c5c383b1076a0d941598db11b8a0c8c3998ab3055a2e0a371c6e3152e2acc1918b54952f0a9c57848f382be26ca371c3a5146e1b541da88f511e62e1438386e31706057c4d98e6113ff1a543cf470786ca2d52371cb8507622bc41168dd90c2602845b8413389fa03dc70a8841056e14f40918127152e00fc09943119c660ada0e1c1cf03863482175cd71036e351a173c7331709061e1758d2a82832d541d883b502da2bc41538ab3030e050418889b31e963d0c5af87f7064601847ad82e705ab0b546a043118652018c17382d519563d6c6a042e79b7232841758f5b1a5505060a082e706220c4c4d9815f146e0e5c1ce82c0830f2d541d8818715e20a9c1da816d16aa0ec42d28e21044e011c7c48b851bbe37743838dd8830f061c37189ff05ce343668682cf05ca34b2686cd3705b236c24ffc3b11f123432371c3b116aa061c68c8d4105cf05047c5418785ce1b8c6ee414196aa1ae435d83b50dd6140c7a189b302da15dc2b78f87028207a40c382ab0bdd05061da86bb0d7205045bd8f43136603ac1d88f3b01ca045c0a089fe9f1703943a9839305893e261da8f871366048c0cb86f116be398419181ed15653e1e1928b5f073a057c51b4659873e1b740be86590e551f261f5847101521f227c2ce610b42381a7c1c507105d3e06349879e9ebb091c31c4eb9820a3ae23e0c63501561f0438e4f0d8c5a11dc37a8511106a3b4631482770f52132438e4ec38db20c72070c539029201040704e73872e0ef272ac56b0b8a392e36686ec86170c8c1854dc399ea321604c829c89a30fac642435987423b42048c3a5020a1c8c0ad835909a202426a7c3a1077120c67ae815a8c9b1cfc39688310e561bbc32685a1069d34ce1cd82a507811fbe3f78ec29a130acc725868a9a0b079403c479f833a1bec3cf4cf98dee0acc1b28f0c871f0e3c4014cf5820e01bc7184cf18dea1ccc38e4615841e0e5410842ed9ce61e52174c6d50e5908062fa82008303185472a8180802f005c007807885b70b6c1748d0505d60b4468442db99e20bb46a782db1a590bb616982ed1a6533c66788cf505aa33e2682c2e91a0a0b6468c42e985de0ba416b8dc29eff199474a46638cc63a527beceeb00a61d7c05e47858f0a1e3c7bdc199000e07fa20bc50507de00a403784169ef31ccc2884a938e962a4a643c3a1190d3dde2ec80e9154d3dd60588505053a07e27b9c0531b9120ae093882b02453dc607b8e149edf3dbc17182d71b753dbe68a82cb1a153db665983fb1bd93dae011801501453da62d687e889ff140c27f849c885310a423147ef8032007c05f446988d21fba77ec3951df93d9e1b28f349ecb284450786131411385e70b8e210b4a106a7b1c1f703e201540d84d7f832235fa7b0c85700fe1c5a7afc10506ad3d7628380918252049c029803b012123ee47d88f9015e2d3a7adc03d03153d660c88ac09eaf024c105463f90c60a540c8863e9eab1ae41604f53825e04041bd814e87b314fc1ec4f518b1616dc1fe86710ba53d3e2c781691e9b0f143bec7890ef935066a08d331b860b746dc4d419a82353c1658ddc9a830b241688d409e970e6c1c98e8a94bb058c52e4f4992ae3cce0b188a89d4f05bc7998ea690171544098880a9e8f0acc1918d5c88ab0c8c0c882b31ab90e3e314827708a904ce2918133071d2cce26884e10da61b5c36a8b330bce0d04247816d078e18f42d6858711ce1cd44714f4583220982599c6d516661cd4598455d89fe15727a1c5070dd53d06027824503313cfe098815887e701241f94efd853e0dbc1dc46b78d6e3bf436644a78946129a0d0c6e90342129e25386cc896f04c41cb8cb506e218dc25b8ec288ab115c22a84c90e4d1ca637f87288ab70fec1e2434d869a156a79ece87058200642bb81b09e77343468982eb19e53a2e283810906ba065c36c84ad08060cc40f68e8b063d3ce636a873b1021182e305820e9def04a41dc805503c206b236dc3190aee1b6c77b45e382121b6475f45dd8bc617741a74ec588d23b12553c4eb154d049628281249c8f1cdc7234dfd8e6e37f277fc6d50e7e3bfa79bc6b90d993cae79589fc9e6b) (q (ReplayFast.packedGroup 6 0xfbc3158025133e063419b86d50e620bd43218b2f166e13d458083eb015611c422b87e30fca176434f81670cda2cf42e684fb0ddd0fbe012873105d2267c1a7c3a5046b057c51241758daa140c2ee86ee804b1cc401288dd11b61b547a18e610b420fbc2ef834f0ffe18ac7c18b2f02ea024451283ad073e2c440fe8b21025e1bdc5a183770b9a063419b8299014e121c7a987670ed214d42ff868116021c2c11a43ef804a1cc436a8e6111b623747a185a1075a0e7c0fe8507031a0fba1f9c1c319150fbe09a8b1116420cdc3988b011eaa19120bac6d50e623d0c73085a10a0e0634012833711ba236c2a78f3907de0bd40ce81351602129c32186b902ea2c843228b1102120c7c371805f07e51916179819106460acc25a8d5c82eb1b5439887ca804b063439c81fd0c9a191446f88c51e7204d4012817102ea1cc432c88c915363a8c465464d9ebe058c44846458daa1cc47a186bf1f0a3d7c2838eaf03fa0eb41cf864506ee3ce41f782f5033a3e0409a84b5040e18ac32186c90d721f2450c8a1b1442285c50e846d0c991f263e48af715da2c345858b0f015a0fac236845719ee3ddc3f147c98f922bbc58e8af916320644191846d1ac91f262aa812f020219345758afd09a22bea326c2b3064636d2322cf5f0e72058c51343ad8daa0ba441c872a831b06341d6873907461b5477f850711be238432643ad875a06321f7c6d50f3e39821d6c8dd11b61b541f7418d8e621f241d686dd1a7e0c6432288dd031919161d683190e6234fc36e86450e7223840c6c64d09a606341e047c98f921ce477f83a30e62268446f88e10daa193464787b08f931cc446d88dd1622267c07f81fd07461b5459082e90c9a193c3158503166e2cbc6478a25025e0dec3e444b58a9e3a6c77c851d0ffd0bbe15983651abe0b0474484b50d7233f469082ef1af123f60b2899491f705944c948f9850a3a6a475c9a50e6a268a428c1651345210e1b8884284fb0e8413e4561856604bc1b285608a831504182482d82b6056427285230a6d1fb60d58e99035215e40068e108c47188c19b47eb932604044b347c1808205222b1c2b30ac51ec65a18161144d1c7e2cf86890c41102621f8408821b34fc36e826f02191ac62d187e8823709bc740402d823600b4035464b8ed618e231fc03901123aec13a85d707e2028a2eac81d0ba903be2d280ee8baf09c47be459b807a3aa2286c03f10590f863d883e08a1309b478c44bb8a061b6441743d38b3a0f4c258c64b01bd114e02b8e9086cf1b7419040af8ebe04142068377014a092425d822f01ea03c4071890d12162ec40578b5505f20e9c1ab8b97173a2efc36886f90c6a1c94431836706362a5c5608af1174a105e1f5847108ad038e20b80e309760414206875f06ae0e845d38cf51b910e3e1c78716882f105c23a80e3045e03dc3af837705f20e9c1d08453096214245d18b9109d614a454f44538e6a1cc43af83a1074e0be438c8417045e03d4082840d014a0ddc5cf8bc116ae2e6437c84530c6a1b44562863f0e4914263af83a1074e0be420b822f01ee03c407a8377020a103471880730962166c28444b18a1a1be45a88b8f0da212c2284c475014a142426186d10aae2f0c47d450988ea22cc38f84eb10c62e545a98abf063618d454b44b188ea18d43e086770a12392220bc41709763d7c5da822f01ee2ebc29484eb0ebe0ddc17c83a717262e6c36886f90bae22ca20bc4bb1ebe2ed41178905120603dc5d7852909d6038c5d080e908ca11fc5d48417079a12c43f6827705f20e9c5c98b9b0d16175e39a8bb2882f03c407a809b082d038e25d875f01c6175c1d28bb48baf12ec071822f090a03dc5d7852909e20fd43af83770e322ecc2eb86f511661b441ce8b9281c70fd43af80e3074a175e3af850717821cc411780f5020a103417c83a10252014c74884539a6220442f482ad06ea1b5c0b68c471ec5038e11780f70b3603a4082840d014a1d7c1bb80e3100618a413b84530a1a0d5c1d085d7178a341c5ab45d785f2175c5d680a1160d175e3fe8d07169d166e294891e8a87166c3f544bb820a092425d840d01621f84486890b0bad12ee48b8105081a02c43f084bb0e6a08bc4898915053912ee08283130a0e245c082840d01721d7c1bb80e901ee23e425d88eb120e14a427583a711fa1be442888b310be122424285d9121e23fc55387470bce1ac225dc50711f21f84082840d016203dc48b875f06ee0a7448484eb0a52150c45984650912121448884bb120123e648c8917020a103405887e10aa21b3c3688ec111f20a7248fc52d176d150e1d389170dea150a27ec0f709fa07e248cc39d0ebd245e48c875f0e4e0e9448b49198ebe0e9448c479581621f8414e822e8e4f041420687138fc202c42ebc29d0625150e37c8b9e88a31c9c22845139986175a24fc71307790fbe1d185070c990cf61e78da884d714c4276826a80df01bc4e6824902ca2f92070c13106e20e5c070406f8f2a2fac5f0897d17ae01bc5e8816314b204141ab822f17da03a458987bc80df2fac4be850502c629641d3810506ae1d7c1d081f916c22f2c5f686f9020a10340528bd708fe154c2a18be10a5e127c48f89211d1201bc058809317ba126432b84230c6a365c64e8dcd067a144a037c0f101ea141414e83ef0fc201bc24c841c97d7) (ReplayFast.packedGroup 6 0x1b4c36782ef026a2d145a3873316861bd41e0837716020c8c0de86cb0b4e2cf435385310c561c9442f88610efe17641b6826509662c8426283950c450bbe04a8003168a004c5a387331686067439882ad016a17a40f88c49103502560018b4500262d1c3998b43033a1cc404a82ad102202d42f486d90da6206c1e083e5050a1a9c2d381bd81ee1b3204ac731002606742838003168a2d1c3998b43028e0254076c109025234cc7474095812a1cc4009819d0a0e000c5a28b470e662d0c0a3846c812b1cc4009819d0a0e000c5a28b470e662d0c0a382ee8007004c0ce85070e620d3c0768b4d08ae02540a381bd00060bbe73084ad09ca06bc02a81288007000c0de87310a0e051c1f5842905de11b60d78c57020f041c09444298e62141c0a381ab1d1e1f521f5c2a50d4612b40d541bd80061cc40de86a31cc2139437887f71d22014c0b1840d145106f609a8b310006019c23287310a0e051c27888e311ca06f47a1816d09c21b3c36986f10fee17342f086930b0e3a4402984291672058c3368a290fb20e9c1038277164a1bfc57941bd8e620f0409a80690e620e9c0828207073a2c941898af3162a0cc40c88f471609051e36b85db0ddd00ae1cd8e8e80072cc4278813511c623942838731090a019c0018f4302da100c2e584e10da617342f08b150b0e18f459c866d0fb21dec0158293054a2bcc0c883870c6a02ac130402b88da04d4015805718ae0012001c1351662019c24288e311ca1cc400181471cc2060636b86d307d5051e09a8b3100ce121439885db08da00ac002805705de315a02bc0571b4635940da8d3a80af015c69481bd1a45015e0db81c91ab500ae09a8af3052a327c6d18d291d1e06dc6ad4003826a141c39882a515e6051c2ed86e10d3a1a5423680031d1e121c58a8191070e35946c18d851a46316462d8d7d0646165c02b83b100f235c40158180890f04247a5832080071d540018ca905962c12236cc610011051e57981350a0e1cc473084ad09ca135c26e8b151df206446c08d6503a2348c6248312812b115c09a80ed11c62394009834f033a141c39883f505ea179c45a8b3309c21b5c369816d162a2ce404a83eb082a0a9472b8af30356064423a8d811a4607446b2409581da004c398834f05ea0fd45998b39116a2c542f3816d0dae139422b8135169a06741898cf5189206bc04a82a50d2e2bcc0c886351a4a35a40e88d86812b1cc4009834f0bce05b40ce82f509ca03b41898cf509ba135c47188e50786058c51484fd026210341b88147053a1adc04a445781da0674009834f0e62204427286d906260f94103806887d71abc41986ac81db004c39a80ed02c628aa076c0130e6a239c474834f033a141c39883a7020a2c9c189820702522bd401d80ed162e0f9409a8e8d0322115c7a186d3127e0faa22bcb2706620fae7a38b0687cb0ab440880b50bd21b5c6248f62869f0d3c39a873916950d3e5a6873716910bbe1cd83c0833b004c0ce816511d5090e07f8848833b067411a899e8417326c64481b518fd06765a28013168e1ccc5a1899f0e620be4103820b033a04d2105c013168e0be45888731168a1ccc5a18207066e0e1c36880ff0dea0ab405a8d3106c60dc45808f5516420c9415983091b361e9c1b6853510c20cfc1208724840f0a941d083c0833b2c0458883270366004c5a386d101fe15445a286f5066e0e1c0c888490f4e0db429a85d910c2059c3928b3d094613ec0ce8ef91642358c1b282b305de0cfc1d882411ab106760098397027a2d145a3873316861cc411083e50782056458886ef055a0a943a68325026a358c19b418d870e0df457741538aee1b7c048c2c5063901ee0b1802582ca259a009c013004a01a447188e50e620244428406982c628a2012c0131689006e018855a802700941a787390026006c0b286d50e62259c22b886f10da27fc4d0401b82c60d3a009c34f03fa1b540128731002605b437786bf09f6323c1e0839f02c6259c50d8a1914460fac50b4013869e1ce436a8025031a1cc423686e5040e1344243806902a6006c0b8801302e6237c462888f05ea17a41d288d300f6090c09a41538b421b940fe8731075a0e9450a8a27143628642f4819d026a285c35c864480d307f436a854f0e620074011801511c2231c4488ec104160bd42f483a502a6235403d813500d23912268c7311e39121e1a7818d004a11b40b082078b421afc0fe87390daa1cc4437886d134206741d6879f1f020bd42f486c90d721db41bb83a50c563a6c3218135040e1f244b3446d869e07f439c8025031a1cc431d8503191e0f041bb839f090e13d4437886d131e26544b387eb132e1e7c097862b0c86266c23684d089eb06341a78731004a0f041cf87390c76323c24385e91d4204d40b08a15111e224450c8f81064e064471744878f6226821f7c6c307d703ac0b3832518f90d3e39883eb0c76140c597816d004a267c0c6833711ba236c03283ef026a01f414a834f0f3e190c7c08695166e11c464f434f831a00944cf873107d605b41f782af069e0f021f7c8dd11b61cc42f2834f07590fae012899f0daa1cc41f5806300ca04d43dd8b2e87d70fac0c68025133e0fbc46e88db0daa1cc41a7872b0dfa1bec2438b370c9216843778c8f0469121e36a8731089a057c32a8a250b7e115e64786ee87d7))))) (q (q (q (ReplayFast.packedGroup 6 0x312c62e88f704ae2dda118c0fb002a15f401380230af2007448e8475046201bc0b18e291ebe04141d0803b0ca22bc405f88f706bd08c600a857d004e008c2bc801d0e8e17a479c82ad02c638a411783a11a623d8c32d83e504621a9a249c2490666124c48e8015004e008c00e84e0869f1d1c408414b84920ccc0a5891d069e124a0a5c333002a009c011801d0296124c270c1630ebe38a2268c73f05d1124e2c0802702121b64048414b802a009c011801d069e058c714810502950d3e2c080270af2007408486d9073606b475e40ed8e8e141c36c819701da0d3c201444b80c632ca1afc49b0f390b1624d800484070f1c1e5853f089504360f58f5a81f703ec48d85710b02043436687d312860be40b188a081f724140868941002a16040138571040621f407d80eb064a251c36686c31a25080e011801d0492250c0b188a1020a05863af814b881a0e8405f410d878e2104013858102960b0c1018943021a24a427a887d02c222841cb835b0772085c1af414b878e210427d86d909c2228410184d0821b080c4a18905128e13ec086894902c61cd4450814b123608f636c84e082970f1c1be823d108221f2086c0270b020ccc1628905128e0d9427a8203128613ec2be85850af215c42a7873f0daa3b04086891b056637140a58229114225141d284931b7a0de4476414b878e009c00e814b10820452086c6d50e7e15f42c08579073e13641dd86ef021a1a5432a44f5878e14f475244e18aa2044476044d189a2250a26bc0e9032d13460b0887c89271cd477f8948890f0dc41ad446d84da1d4222bc7750f1d114e10a859a8593368c6d282c905be367c77d8d00885318ac22f403b8742115c01d8428846f15ec76e8236885302bc0b289a6807710a422b852d00760e5c1ce83a1074a0ddc229806f16d62e2c39a823d0ffa26d442f84fd04e620ec5be44538852115c1cb839d07421ce42298b59091211cc5ae84fd08d911ce2968f611075114e22b84290e7214b41cb83a1074a0ddc239845309fa121c5b78b6709121bd475a448786ee0e941d083970852115c39c847308a6041420684fd0a5a1bdc1b28507062603a407a80f10fe63cd40298b8111e223bc0148d090162143c6fe8b7488a71ce429689b913561be43fe86d106ca122442f8e47116609cc275858d0f4626c435f845288e7059422bc37708520e941d08249170e00ec5c18733073a2d7c36887b710be09cc1cb8b69066e02845b887070f45114e4d78349135910a6214824907422e140b284fd136d10a601d83a117120e841d28b8d072e0e741d0837708521cdc5b68b6316fe1be436884eb1541050e113843a807700ec3a58493074214e42ac8a9309a610340a180891e1237220a1c3751a0500ee229814300761d1c1e182ab00d100ee1cb839d07420ddc22b873500762d643fe816510be26ac2ec822f09fa03a45b38b5104171b0c553403b88ae1cd43a38143072e0e741d08377007611b43fe816510be09cc23987570d7e269c15986c31b8a26c4744820a88e70d944d3446d82ca26a201dc7350e8e050c698839d074204142838129045e0f0c01d8e8d055611cc2368aad1cb232aa239c36515d5115e2968747028634c41cb839d07420e945b28b6f156a11cc5c084eb08ae08bc05780e905660c8c1b286c305e1115e1d083a508ad11ce1d283a109fa115e0b289b882870e8422b8143045d11b6283810502521cd4345885f04e61d5c35f816d016a179c3ed8e9088af05941ba898e88a70e840a0874707860dd419b4429874209245c243a989d622ca107c609041e15ec161438f9ada3cf46dd42ef88e618b41c742d986fa08f6368823d0d150b5e1c38eda82eb0e7c36e873f02ea1caa11ec7a501fd01a60348249168901a6034885081ff03fc159823c80d32394471800304922d1403484eb0a520b5c514810505b22c541d38b25081a1d7c1ab8377169a1b4437c88b308ea1c4c59c42d985ae0be451442d78492058c5a2406984922d1403484fd167d099613b86290c5a11dc6e8420b89f610e20dec6f50a66184c24081bc840f04141d441bd884618b476887dd086906763cb8e5a812b386462340038e7a000a009c4130939000e1778135012a000c5a28013168e1ccc5a186f5033a141c39881bd04163d0c20186cf0da61bc43fb8b1118c22c043a98323040e28941c48265164210a46b58d1f05b23572132c1010ac1081e009819d0e62082c7a186d30de2141c201875300062c0458882ef026a02545a28b470e662d0c1d382071642115419b420b8026000c5a3819d0416065c5888313020a28941c486d1037a048c630810301fa0bbc09a8095168a1ccc5a186f50e622c0442283231a223c3c132856316420b5c214c19110860cda1f5c39507810b5e68f82d71ab909966798cfb1a1e06d41d88cfe8417004c0de86e100062d145a387331686179c59785e105de04d404a8731033a141c624826507822c04253834f16220c8c627806708a6082a1a7c109063e0e4c19842658026000c5a28b470e662d0c62486e105de04d404a8731033a0a94243833716222c0454a8264837b0bbc09a809500062d140098b470e662d0c0ce87311cc212b40b686d30de22c446248753037a0a9419b8b0104cb06441918d631a3e35741d882d11ac106f60ce80130e62398437880e902da1afc00184ad1622) (ReplayFast.packedGroup 6 0x4a40048005125a0dc438c8077114e03ec2be80230af200743a3814b072a0e4c47a80c50cb624740d880ad1996064469888be829700240948005125a1c6403b88a701f615f40118579003a02f4054812111ea196c1c58ce082530024002892d01f618b431a8957024223d2013c581004e15e400e891d0586052a03bc24900ed024639981bc80ef0024002892d072e04f4011801d02b202fc77e88dc80cb119c29584c30992155c3fa87a88013057400280fb0046007400480bd00ee024403281fd0c5603ec23a8163113e22b445887350dea04a2048c21f0122058c44e88b10daa1cec394409182c61bd439a8475113e2274094863511263dac1508090825314ac2118e491da21c7440184c30aad02461028395051901de2a98499003a008c05e80fb08ea00142be857900ee07f432880910152227c45488b1035e22b2048c5710afa187c23a8ce919d6379479988f70cca0a7c66840778ae215f430f89271262227449780a90c2633a2004c15d001201dc1d38d4c80ef00240028930801301dc04880fb00120594441887b035e07f44444091840e00140948090840f008c00e839706e232fc0b080be835f14ac21186f5165105760b1816502ba028443741618e8e0d620aec07701420e9c44840578da2015a090c2a50e8e0faa08ac62d0da21c7203bc00500ee02460b2887680ef0014094806582c6227202bc62d08a100562e7866c8013008c00e8eb9040e02fa002c0fb00ca11d40b0812104920ccc1e380150afa008c2bc801d02ba01dc0488879000a21ac033828b042602fc0d6887101560a5463c8c7118de31cc24d82510d4631ea002c091000a048400a801d02ba01dc07d806508ea058412483330afa008c2bc8115042621c402b80ab0362002208ac09102c21b542a780051d8213ec09080fb00ca11d41248eff035d02460b2806480af1b542c08027073e0242004c023003a02fc2be85791b6e126c32a8ccf199209446754005849204840b0806502ba1b5439f811509a61bbc0b2862b002a007403b873f01f611d42be85810b0a15e42b8888710f200242f4849b0caa220c00282a3045236bc72780c9100618a420b400990f2005400e80770af215c42f7886b1dfe1a543498067035a002402b415d82c21cfc36a854f0242140c760815d022906be2be85810b0a15e42b88887110621cc43f822908e50456013801d09b21cb41d2811482bb058436a854f0a063b0439f85f10d7e211c12483c9078e048400e80150f7601d420d85cd01f6019423a857d0b0216142bc85710c5619541d1872b0de60594443888310d614b4114829b0d0a20dc139849e80cb058436a812104920ccc00a857d0b02009c2c285790ae20074440873f0f6a0e9429b82e90a46057416380650a06211c4ab8229035e20bc03a41af8a0624741e383c90af2007420d85ed117e06bc0318c91196e0bfc65240658492058436a80fb02421ed41d2873f05d214dc291815d123a220400a8023003a01dc49a847100ca0a2c05f88f501560de463b428b9dfe0b120aec023003a0444190815d04630a1c05f421f82c622b2108c2f900dd080e2758478829706c40a5416181f609240908161066615f42c082030e0a0844486821f0a4e202c3da421f8242092444087b506ca202c17c853d123a252c279832505661b0c07582f0842311d439a8e4302ca21cc4348473101614f443f42038492256c0908d4c82c322240b2895e8297334c66b82f7199504fe1d18ec682430ccc013858102960bcc163850704920f1c00a857d0ae221040908375065e1b34703870502520a440b0813f13ce08420b0c333004e160417982c709ba1bac1d982110566318a094c10502c10486094814b05e6141c1998015003a0b6c70381210e8e17a42f38f0b00f21fca090c249029604a416d82310666009c2c082f3058e080c090810d02c208441598186840715f42bc8249029604a416d8e070ca20ccc013858105e60b1c28385710fe6084415981871d4e080c1d783b8830f350419c81871a19080e108801d004602f400a85810ae20cbc71081df07ca0a2c24d821f040624cc7a482c91b9a19946e543399a820b8468642db878e3ada118c3c710821604283857103f2048c08686cd0666009c2c082f3058e0b6c108c90d02c6225a094c3c71082160428385710252139472541298afa3abc2bc814b046219441e388410666009c2c082f3058e141c12480fb0ae20c4c0b08129075e1c1436686ed09ba04fc108829186f60df445842118afa0ccc01182131e9223dc6ca8dc70672379a094c01d0046058405e83130afa3abc2bc814b046219441e3884105e6141c19985810ae204a438286cd0dda137409f83b9053e0a8c10881af052104fe1e584a5027e39aa094c161078e210412480fb002a160401380230ae20074366816d0e6204a44538e13112e228c11ec47508e504a61da801d0046058405e8507025215f47578579029608c4328824901f608f41f2849b1d5a080c4998f491b5638143168dad0ce6382211ec3b505e60f1c00a857d0792008c2bc801d035e01e414584150c2a028424c4161804600740b04231878e21042c085710e8e1b340b6414b8a0e092419980fb0afa12941e480230af200740a5849304621b8c6e086d9047a0e6c1a780bd0426196c1f2849b06be11d423743e580e617b471e435f98da)) (q (ReplayFast.packedGroup 6 0xede1b28d08816b17a405a42678dea1b44080838904ce217c430827306da1c3c38a8f2f19750ec61d88c330c622e321d8c62f16f10e7625b8371072e3b5a103c4b1040d0e466598d5103a637e21a5cd89049e33521a2cef514ae298c1be8a8a866314bc1a5428f851e3b5451b8381151500ae015831e85c7141c2018109032e0cc4761428f9daa298a110c7371c49025604a834483ef07dc5a8837d169d07de1c08387171d060639b806e82ef1b64190413d80e617b40fb4139807a3962099c01f077104a600f81348153085c28b40278e723caa00fc29f05560a9c14980a9003e009c1c9839904920284099812915c2058c50741339402058c559412992ca3dc40948a0d140a284c5058a0909121cdc2758e27051e0c1a094c16307222b9456b81290c5e058c18388630bfe144457140e1876a3a2a013c2a701520ed400f829f0492259407081631566029c74582a705c604bc1da802706ee0e440c08f530ece14d457184f50dee0d0a070c2a7003e0aac14f80a9076209244b28a0f111a222c506848901c2282c088c58902650386153801f141a0aac5078a0701520ed40138a11017b1ce423940279406057c0b1897f0a022b0200fc249017a02a401d83a5073a0e5c15582a70526007c050852501c2009c57281651319009e279852306ee18bc37c86d10e4a2184431836d0bfe03fc4c387370a22009a070cacf02ca260a013c2d91315007e05e80a9074a0e741cb83b1076a13f4082840d02621544140831300ee03d40788053028a026401382250052007c2b985830d9902f615382ab158602a41d28ac7072e0e7401d80bd0c5e2ae437c8377156e1b4439288630bfe0a4c562851101422aea05ec733158902a61538111076e02a476b8139027a280c0bb88bb01c202f209ec2a7027213840884139827202a4088829f05560a9c050813d1412058c3a48ad6827b04f439885330e9225942e08f710442058c0ad8f6514161b0c38b87d7100908862998731141a2b8456f86130d8613bc37a8eb10d6904f650881630e922b8a09cc111076e02a409c813d0442085c1ad452595c205944c4452395ae05944c2435b86b620641b0415b891211fc56c40a982220a7c15582a7015208940ad439182c62b2a1bfc0471df615bc71040a995862aac55c80a9156e0dfc50188b711761d2423380bc86ff1cc4053837f1ea62b1c1c88867060d02a60548a0309c3058c3a48ac086ff1d0c0b18ac082b7044414f82a702b61cfc1bf80a909c113ce4c0816515950b8e0b18ace82b704441db829f054e056c3a484f309ea058c50383651421056e6e98d4502b60b941718de90662345a279c749027202a4743815b09e613d6567836515c513ce0b2875f13160d944c144ef8e921cfc57288c11186058c0b28a1308ce2632272c3651ba5056e6e98d45059636f2088c375077902a609c811102b602a40a9875086ff0dfc73744e189c22ab4557837d15691386270838106f22b32270cac9070e2b4226fc62f060e137630d851088cf0414418872285030b047aa86bb1e8506062338ac0816b1d1c05a82ad03021bba049c28100a6116404944c98cbe3a5205fc65f0f85024e04980be895316440e98e0e894b17dc12881fe893f153c2a6865686a715fc783835302a238d2249c4a70dcd016602c8e62891b3a6c6f044799d32337a238c5b705d911be19182b306f206442a043c18c2636fa166c0e902463dbc0868d43059a34d20d1c1a306410b1e1e48005003a190c23140e5873e039426c42b985660ae20f9c1f30e1d05f6237840281cb0b1c32c817d078203940d7812288df1684377446795960acc56743d187a235ea228c24f04ae35da1e9c1c107a5108e2e382850361106e0ee8e8e882b090473e43eb8f36209c40e855f0ba50f9624685d287a716dc7a0403f807e2ee21d1c591037616dc2e9438b8d26328a0dfc247037d0bc61fd82f086f700e402a81e518a90d9e155800286bf104c6e743558abe17421a9c039094a12a40448f1a86a316e473b8f270c710d3e3178510869b13bc35940bb8ad615b43294023890a1224605401d803a008c05d434b89da137a16ac481091230220c3cde31bea0b84706401f830e34346a040198032007c05d418785aa061a19cc35506a506be0f081ae865f092447a816502c621c444982ff80761d7a118c69d1dc1016e044845900b608c217bc69719450bce3998f0c85e300c47a74229853208a20dec03703790ba61cb8db285b70e9441642c9806e0f4a163c10906cd0b161b88e7285871b547c242a18e8e34c2101c52b0405081e2ce8206852317ec38f428d84fe0d32145ceab00090a1e112843a846708cc3814097812e182a114c0ab0eb1087e39a8756842714c441d4207806e0f52015c5c503ca00ac62b42058a7e14f441441bd8b3a32e406f41af80aa046a0aec2871cc905662cb8e0e829708fc0418e9e82532b842b28ae481f717ac4f9848113c9003e0b9800f0046024c70840c58b2e396a05ece7f12fd02b61408e68815304443fd40778a0e1fca013c4a50a4900261a584e506a100161248009000a24b401381fd12bd009e0048077114e03ec2be80230af2007438c81290296194401380a9017a31346708389123a370472140278afa15e4004814b0e3219440948077114e001449680fb004600741ca839311ea031405680268297) (q (ReplayFast.packedGroup 6 0x92e01e80531c3607ac03c42478d8601a2106c5f51b2505de6fa8dff0d5e10c40bb41e98b521fa20bbc6b11bd905be1fa81ed03c2102c6fc8d7b1bea19c41d1411d8112337a058cd7b0be60d4200cc289003101de0f381e90239006603b82c500ee006405840518b7a01440cc414d87a635ea00cc3c3054a0ab4155820d02de05dc0a68cdf0fe2006474c8d7b1cb211f46a88ddf05ca0b2c2d1417782ee08361c983bc82ef283452b85c1032232cc6bd80c708f105be0a083bc816301dc0b7883f016105be277829f016105560848176816313bc0588aa502aa369c22d815f1dc50556153801f077a0e641c98141157a2a7431781911c0223e46bd40b1878613bc776801f0162337c1de83931d32089465540b1877a02c424e80cf1be902c61c9814119ea0abc0d4801f029a35ec0c88a568157033466f407780ee02ac09880b10ab2157429c8501092a134c27b849102921cbc20680410f9e32cc3f7827101a7034c6d340b1816202ac1ac807681bb03346d340b1815601dc0aa82f90162369c1df803b07a2364c106875d015a1a9c70080dd02dd083666f820d081902c615582ad01623a646bd8b47048e24dc588424796d205045af837d1bd502c66338c6b19be103479f84d300763be46bd824f01610556055815500ed0836087824b048a38042118d7a82df091c6bd415582620b6c3ef83a502920efc02080890556028a08ecf6d1bf101de1448077015504660678cde816304646c9407780ee12646fa80b1184211ac61740b1893237d4240847680ef01dc17c8131190e0cb408e8df501f605540b7848117e613e45ea8b7101621f1a0aac077023a37d407d832d0262321c1088bfb18822e0c34580d90163033c06a88611b4e337c659836d016200e40518243003d04761968077023a08445fd8c410ab627ca08ec32d0262321c03b82f902de05546f585870239055601d862f1c02116466f8155021e108c6bd824f048a364c6d3820d042a172c00f416f8b4e377a08ecb6906fa2d7a076cbff17d20de45c3407785f208bc03b8e89015e377c1e18dc505960b3c6a88e0303ce0e12055c0ab085e04740768249051e37ac1d788b50542051c0b740ed81da047615283c281db09241478deb075e22d40a383c3023a25ca055c249085e02ac77f82c701da1b5415082f502df399c03e8cb302be019c4ef40ed9dfe03b479c8507096e12d40b78cab117902ae2178eff058e229405584b712e629cc36a8eff089617a43dd82ad100238dc53584fb07be150453f444b941a1704225411d855a01f46ef811d196502ae26c87410c8628dc53d80c1015517065068a57146e3a34354414d829a37ac06680a70282369a055c0ab19bd169e4fb8be9064a2efa2adc2d9177513e6610829916e1116e5438299146d0f4611d823f04820f42217c42f09f21404277845b1d5e37fc09f80e507860ef400f8141054e3a846bd855b032238b227cc42f0a0213bc1e183bd053e03841d7445b8a0e13ca217c5c1085e092454485a71bfe29cc543848108b637d2217c5c1049210ba277c6250afa37fa217c157154a13bc3d68c650a66184c3d18dff109e10bc27c44ef82be279222dc6d509fe13ba217c6d508b639442d484ff1bda10bc6fa44778932305c23b8df48ba314cc79645c18512170477083c28b8337fc2be8eed157a2a944b285c11b4e0a7c1478deb028218bc70082250b97377c6a88cab039e06bc65945c181b203343328df519be328c70045a7950e184c539457d80d22d0c3098b348273299c3458a5a8247377c2be8dd2808f04e472c80470245168e70188451b8912b61c387fc863b1b4418387a5061500ae08486d90faa0c74650802b09591686361833084131c04104458787020e1c5e44297852e3d121f3c63508d602ac1f343a18742321c05c86bc8b0b0aac3a383ba87670ed41d98d9c8aff0aac6aa457d876a36820d1c6df03450f4670083d119bd15ee18d87aa841308241b045798b723d722b2c6f90ac90e761d3839c8993162c264417d8db205f220bc667082d15ce0e38f5089eb1cfc27a44a9805e12a2161c73f0585102602284088acf09d42b3457181321892203c505080d15be2bb8e5480af1cdc02b456586fa3422258c1710fd9105e12b8e92817f16d405f43cb8c6a105a1e4c3c9079612c220fc485083d148e31a85228ac71a5c6fa45618cae02ac677455f89463c84738455b96e22f540c88ad68277184c09d4541879e37b21eec50507b90d062f383408a6f064462f8ef91ab114be26186988a4f1ecc34345258b4617ba18ec6d90212328418e44018b9e1002291c0ab152d0b1e1e582c6867f08ec19f447d9eb22e5a09dc47d0d0500a609d80b70051105e05584168a1f1e343d144f58daa193a279c6d509df394422d42d798561b4416b445f88be1262245c62f09151386210845e88cf00ec23344b79d5e27fc1e141478e8e03b625685e90a0e051c07642e38e6e0c1a076c0ed05c512c6231800485bb138453884b113c612dc60f82f917a6092460d8c1d0a5a1cd43af83770ffa1fe417f810505ba2fc437c893b127201dc11780e300a60d9414e8d090276143c60a84751d950ede1c1812f0df20eda16ec2491836138453883a702ca278a0c3c1871bea378c16e82df1aa60e1468e44b7896e29c4270c24902c6306a25bcf5f13c612c612481651835) (ReplayFast.packedGroup 6 0x60c362879b0436065474f879107aa186417e82fb010a021c29886f70999006665980010032369c22180408033369c6598041000210b46d38dff1aa2165c659802f039605643bc821b1efe380400980c71aa2369c65981cb026a016c0f740138142000600c802d000208b401880390146022400981191be9004e00080310072010a000ca990062004c6fa8da700720004051808901a1000601880131bea35446d38039044602646c980231bf219fc0e6804507ea020c6f683c70b3216a4102800100d635ea000c1cd04760002035c17100aa38cc0798148800316442db83a3102a205c0c18771033200047074045839a19fc2868ded07ee144c55140238446364c7208ded008a3804344806b00460fd472080831bd9011602283f500d6020e23f81bc808b00e402281b3036a01e402a8d7a808b2a8c3b781830d8a136c0c28d7b19be079475d40139aa2369c01c85530026325c6c980451c021a3431240138aa6004c6fc81cd08ca18341118d93008a38043468ca3093a337c1fa840b047e020c6f68aa3059206f43b785290e2e1b1440281ff0f0217e421a4045802637e42c881cd008a0fd42058e7b1bda205c3b88aa2808b09040098df90cd2073424b850d089a37b470f8f171545004e34d801280632a640184043845a1a842b880a2806335440558df90b220e440218df5196600c41168c6718d602c420c80450b52081404585fd0c4d02c61fe8553004607a416a868f1bda38042da85d3102e1e2423f801a815708c4018404380621a847704031953232cc6d380411966369c6a88553006237e402183f5095216440e587790ee6032473d8cdf05563802021cd510b2232cc6d381cb093a1a3470081e91bda3db473d88170ee2037a018cd511b4e10246f6859d0aa61a6c24e83f508ca072c3068e5b059206f43b785290e2e060c362880501921e0466f8435055610947008415037e364c6bd8279057d00b600c802d00623c0c6ff8d51008602c42a98d51015637d40d980390b2e39046f680370862034c1fa83c50f36209c10640d39c8237b421880391dce364c2fa80231d76197434a8cdf0c2e3a7470040ab815602c66fc81d11bbd010e6ff80390b2e154c08e8df5008637e433880d307ea02c40ad86a5035e35ec1d188170f0e0832058c11d1bea00e47738d9307ea03746f685970bea07840b780731bbe35ec40a88170b6e060c3b880b102b205ec07d8001064a066a069cdf91bea37fc01c8ee71b2617d4425802305521a9475d81af01a6337a08ec0391dce364c2cb85f5015637e408e83f5081637b414480df1c021de43b98358823b02ac6fc80391dce364c24e86971c0216d40588ebb00f2337c02a82ed1af502c601c8ee71b2607841548d7b01460bb408e40ab8d46004a018c02d1bfe00642a98da7006202ac06c81b300723c546c980b11bf2035e0ea8dde816317d4209835f093a125c75d80550cba1a4c2268cdf1af638040a584570af102ae6ff8da70aa602ac6fa867900723c546c985f501620fd40a68df90d5e162c06b815b03ba35ea0a6cdf51b4e37fc72081eb1bda056c21886ab059611d4558864715a902c62a980ab1bea008c357817703d6121456940ab9b4e02c41fa841303be02aa058c0391e2a364c6d38dff093a125c226824b19be02c40a58df90d4e1e2c320864706e6106c0a640b18cba07ac630835f0d26087402a8e0119f202c2018cda71aa200c4035c1c91bbd00c66ff8da71aa200b400c803100d6062a068c0d119bd062e6d380d981b237d206ec431037901ae1fa840b082637b46fc80df0ce6144a018cdff1aa200c46fa80430d5e008e23f8022808739046f68431090a06f2018c553093a125c6ff80391b4e3544226803100d6037466f40318cba39043498ded1c02037c2f9876f0ed615e46bd80551a0900b60168043006208940c581b31cb1062e6ff82871bf208940218ee70146364c04485f50316337a172c7991bd9062e09a81db01a711c46bd4031805a010c65980191b4e00c40d981d7031637e2018cda71966154c01880411b4e32cc06983f5018e077e6ff8df90b16369c33980430112028c10e8d930bea035c6bd805b1c021a9c73d85b50482126440a844d0c95035e11d85b70ba61dcc3c240d39b4e035c659406b9c3a1272018cda7196637fc0208da71966031c2a98cb301a6104420283f5081237b40188043071638040358d7b03be385a035c04d037e1e0c3ad806a81a7031c2d28043093a125c1c5865d089a38042f980d31af6077c71040d3837e3c9c2bc402d9966006401680d281af127424b8e1b018f032466f404181ae37d2016cdff1aa2165c659855305ca37d402080c5005a1de420487731bf2031c1fa8350818f37d42a9849d0cba1a5c6068e00808335441678cb2805b37b46fa85971966154c06f87770ef21d6c3b982f5093a0fd4063809d008204d468d802d1bf20d461ac8e0105ee0d421acc65f1cf100b60f18d7b1bbe013401640c79966031c66f8089003e028a1a8c0c719bd01ae0b2806a85eb197435186971bf238041fd8e7885cb354465982e51bda0b3c0228597196603143bc821b041b11fc2448ee7041a185a172cd5119660fe421881bd059f073c6ef42cb847e08ec66f8d7b03ba0572163c5ab044e166a155c68d19450a2617b81af19be35ec0dd84d50ede037a138c3f70789)))) (q (q (ReplayFast.packedGroup 6 0x126026804880b70d2c6b0405180020d9c1e1404f819e331a026c04d198e0934666404d84b2094c6ab404999b235bc1278d8c808b349c690824f1989010602080368087010c6a48c8103b234da021c043039e074465740439bae074c6534041838a06ec69b403d8a2a14843e080a280733254658825718e900d601c80351aee09346c840399b1a379c1288d6e806f35cc69081d11ac100d612d82551aad00ce0db8dd8805f00bc6bb8d5704ae331a018cdf31b1e095c1288cdb0e9a35c2017c02f08a2094466e402f9b220974666402d82260c7a011ce971711006e573801b15c1008625f816c80371cd45744019853a2032009cb730aba004623f8b82801b17240d840078142000a000c0070022004c00c82c7044e16ac659843b1bf200040d981c7031235ec006811a8003001c009801900020b1c659842d088e0a1c1198ded1bf2076c03b858f003635ec3cd85b70ba9006600880070b96004c00880070002006465980211b2606bc6bd8d51045a008c66f82911bf216dc018877d0ec9008e11685fb0d1e09d478383bd074a02ec3104019803203546fa4021802600440038269057d006601680138022001c0008dff002637e400c8d51044a008442d8cb2804300646a88225085a00846bd8023006637d2011c0231b2610b421f8ded05e2093c0178cde806715cc40b878900360b92017c2750d2e11642b384e71b92043c1ab402184de076c0ae8cdf0196158c15740198046364c2fa842d004232cc0d78d7b037606bc6bd85b70046364c2fa858b05da337c13a80531b9211646fa86710032185a010c58b085a12a43bb87790f36086c00d86171bda19c421f8df4802700440038001002635ec6ff82870b960a1c6a880231b2616fc34a802119be13543b780c501be32cc6f681ed081e1492010c0211bea035465981ed0251008613a85bf0d2a319c63584e7088211642b38005004219542b68e3502a20eb2011c2690c0e008a009c011000e1a54000826f03c602841574011800e0004700801100260b1c659802f1bf200cc6bd81c70b6a32cc2168443088e37d46f68f6d0cce163c1f2801a8067001c008801303b608ca017c0070022050c009c0111c0200046a880131bf200bc6bd8443088e00c46fa8ded0f36199c1fb881d074500c62c8842d0886111c6fa8ded006e09c2017ce01002637e42da8d510b2200440038001085a00c46c98443088e37d46f68667006e0fdc1e287cd0f361dac40e84170ba6337c0178390806300cc00840139aa2004c0088e01000e0004216869d0b3e00e46bd803119f2110c22384491bea37b401e8cb3099e07b43d782af195618fc66f844f0a9600d201ec59d006e06e402683f91e9a39b201cc59f0d3a319c635874d03c6171466f84431bea032c65984cf18ae1c6c08482d2806b2b742448ada8067001c13182be8063001c008869d002618041a34013802208b400340119c0237fc2f98007000210b40098df90b6a197c2648821104a1b143b58e5f002200c465981e7007a00cc6bd80351b2633e40c284a50c72337c040844d00a6175c6e4403583ce114c10a85af0b62380c6f680351e4a346a019c03d03ce319c635874f00aa364c0c28cdf08da09b477580791d1a04242828048806300447008001085a13244128e5f0cfa20840c1800718ce31ac00d8ded006235ec0e3857302d239dc6fa823919f2096c66f8437087a08546f583391ead00c600381db044a395a008ce01000210b426488251ca620843628183000e35442548cb30022364c0c28cdf005e35ec0dd84da805f09b40f080531b920fc475d4011800210b426488251ca635442548cb30cfa20840c1865f02e600446bd81bb0746056473b80df07ea00cc66f8ded011a346c02983c7053a1f42008cd51095232cc00381e104c60044011c2171099004e0098287000d004e6ff8e01000e00040098cb303da35442cb85f3085a008c6c9802f1af616e40188cdf19560bb2018c59700a63aec1af83f5081e37d46f68663006e1b1c1e2402f8e9a0dec66f8df5030a324c331402383da319c6358217011a04d429f812b04c632aa009cd510b2e380400380131b26008c6bd8cf9009a06e42dc819d0331008e3a68cdf030a1e2c72982cf0189004e2cb8007000210b46338c6b042e004c6bd81b91cb61dbc3bc81830436377c7418e770cc607ec11c8cdf1bea37ac04b8f5708820ce2009c007042e078c1678134800f062c016802f000e004c0008dff1bf210b4018858b1b4e19cc21680391af607042db80231b26087471c827f077500e60ee85c71d1e0a141dd40319bfe37e46d38e01006235ec0e085b50b1619cc00c84c8806300f46ff8da700aa077403c83f501ae02fa017c007021a004a011c5f5047622e43c240079b4e001c06c40199c9a2092003cdff1b4e35442cb8013000210b421f8ded006e001c6fc8673039a05643bc821b0ee60d52003cd51006e37fc6d3859718ca31a42e6837b1af606d40ac81bd040e1dbc3bc84ed03061b1410d8f7f1c0200646c9823b1d3e014400380231bbd0066232806118ca31a4046809319be09140278f4100a206542dd83ff0fb2111418183011bd60a346e2401380262a6400c402d88860002009ccb31b4e01046ff80191966369c000842d087e37b42ca801301de37e433981d71eda0fac00d40238bea16543b787770ef2) (q (ReplayFast.packedGroup 6 0x6440638d6c80f3028409b837500f20ed405480d7842e1f9a03cc52d07720e5c2a28a7912f229345478a8508fe141c114861309d61b0c2ab87450406201453785d904e6012c2e1871114260b7c03c40c58dee0d94159812f0a1d001e0038000809717b4578813d00e6012c65e40bf86ea07f4095873f065a040c05f80e701b2000406b81410189035e1ba81fd02561cfc1968103017e035c073414186ea1cfc19681fd02a102fe0b280d902060dd439f832d017e1ce42bf801081b3040c1ba873f065a036454e837503fa04ac39f832d020603640738157077a0f0c08382a702820c9c0c88ddf1ada0e3c1b58d8a81cf25cc4eb89f5025e039c08340d982060dd439f832d1d9e059406c4107803e0f0a06cc0a102060dd439f832d03fa15fc77680bf01f603640c384ff02ae041c06e410386ea1cfc36a854f013a141c7578e07058615fc1e184a7054e056c36685770b0616042f78cf5080e040c628415b908203dc794840f105505661ba829f1a9d05461b28156829b02843b1414b82c6296a083c2c11eaa1aec375406d80da041a0a2cee500dd050e76f8bba827f1214660413b8da21bd4133860f0c2208043c58813056a1b04250412b8e7e04fa094c61b1ef104961b283291de5003600689f281db03b4064837d16d1047608e8387071228da08ecf05151501061c3862f0081046e762854311e504666b38d6b1dba3cc200dc01b1775043e037873317d1032e5328a3114d2032c317848d1ac50436191830481e714ac29482dc81b7029406d40ef82ca273a073c6f71366272c2a4846f137d034e07b808f01a500de4e789c313d203ec656852b006e27f4368868b06fa039a05cc24917f62fcc2408613053603bc5ff80ab05e600ec5b48bf501723cfa077c3a50e7e323c16d84d109e6328c70540e799822184262838c815b0d943484037874a1cfc16d851909a20efc05682f71b31001e073803706ca001a01bc03717f5039e3998739177e0d945ff40df950e2eec5fd83b71881037615983651b8903660b1896a81af057c52440d594ca10cc52f40d3824a38ca068ce8919063a1a044c47f0111032e58187a116dd03261c380ec818f06ac7508ef90ad61b5c24940c582be2a22060ce3b008502fe0b1897681530dbc054863681770e1c6bf40b182020e244bd84b88157090c1c387a50ff9028e4b6838712d100be309802e813702844f2401d803a0a2a04bc11303460822049c2bd0db502360d38ec2811709cc0114089891229d2043c36f0b0902160c08bee81070a6c02d40818182158453e4079852a14da03bc7210ffa18bc517407580c22a4439b8a8c80d7292c5208a4d145a280c317805a80c718d455440618e721cd4547401580ce005202fc067080101763178aa880830104183405b8676120c2e78f2280b33be40d584a3009101561c3837913b9014e107835a80a30eac0044027963a2c6c1f88b188013002401384e2801b1974006404f8e6e0bba026c2ad0269012636b856e808b0e1c29140438e7204ea020c593052d00f6317803280031cc400040398c8e0e8201bc7390e6a300a01ac1631435008e3998022805b3afc73a802c80671c8433b86f50df21b445e6402f8a66099a013cd2f197d008e30985d08043039c743401b8e662efa00cc02300321cdc1734019970e1ce45c640018786000411680028027026c00c4011954a058c4ba400d804e27d439989f6800f2f045dd40018002001c00683c3044a0a1c010400d80a20f0c0088013093a006c00685c7005e014400d8011001a171c0098499093a3a6c0d6805d09fe1b640be81a1080500be1538793097606c2006c01b0786004c028849d002200bc1538793097600343dd402f80360f0c00980510932153424e801102e20abc04c809d005e117c1e4851b09fe3be436c8ed280370f0c0098051093212741f68011053e09bc136845f016600f2009c00107860144008808100260134030874d03c600d404140138786000402880110102004c0d7803302ba00d4041801a806b171c0ae8e9b035a0e7c36e805f0e56147c301845c80270f0c000801300670a9c001401387860004028801101020abc04c809d042e00bc009871b00aa3a3472e80318b1200aa009c3c300a20abc0098043003d006e021801a802700047428ea100be1364011801b0072004c01880630a0610742c480fa805f3a6417c8508802711846038d8f1be6095c66d401180a20f0c020806b0022004c24e841300ed004e1e18001003e021433a8d4b006635d2008c06b07860104028801f002200dc24e401180d60f0c02082a7042e027404c807900a2004c017801100ea0122008c011010900be24f82a7042e027404c8077010a16fc008802f1dd63c0402c8313074a05141a98652805f021402d8045036e013a008c01116e5004e03583c300820a9c10b809d013201e40288001006a00040428013005e3dcc75d8eeb00a601642aa882306262554215408585d63752041c5bf0cae194c05d86050f7e1d82035c3c3008201ac00f403589a200d40114081853e000a01bc413006d01e61e1829f008101d602980750ebe3c0203bc037003d01ae03583f31ac101ae03581b9038634da035cc81036e329a030c0611be219bc6f740618cea19ec6fb404d809a37cc3308df0809b19ac33a8dfa8083000c0004037806e01046eb81b71a91) (ReplayFast.packedGroup 6 0xef4398831c80030dd400c857f02b202840008011017e00bc01b800701da1ff443185ff008204cc01d805505b22fec2458bf280ab2eac5dd8143069d010605c80ab05b22d5201bc15901420dd41cb82c502661cc40558b5517060cbc5b88613003500be1ba80190afe05640508001002202fc4af8c41177e2e1c61283250532184c00d800701da2ffc1b28122803704c41ba8397196a0e741ad83b90ad2086410a88451a7900661ba857f0002004400d801902be2924543873305b23bf45314019817e0044050801b000204740af80188037000408b8011017e2af2000c375000215fc0ac80a1002202fc00d802f13e600344f289b31dc6137a017c6d106ea15fc0ac80a1002202fc04e83a7015e0bfc3fc84fd045e001c07680f10ffa217c139802f07ce00dc1b28213004630d201bc92d1256388c5fa402f85ba084c5f9401b86ea00042bf81590142004405f89f7170e0e9c3fc84fd0192029401b400186ea15fc00880bf00aa0004050801b14922a1c53987331dfa0d1453187fd06ca022c42f401b86ea3bf41c4800701be1ff442f886310ca1e042ff817f00362eac5ce85330902184c7a980a5086a108404880cd176210a47bc401b876e00bc5f9400180aa004405f811d0142000400cc6f5146e2a1c539873300ee0a643178128800300045b88b55170600640174001823a0dd40538001075e001c06f804102650006368837500b21cc4000870b0e121ccc006801b0786041c6108f7106460a9c0c8830b186a1e9c2ec8331181e33d40d4811880b30ccc05387fd10be21842ec836d00b2007c0388bbb13e62b846108f71009630d42d08c0e80e3029c08087fd10ca05fc0a7812d0a16218c2ff831b10be0a64317825f1ef209840b5893d1756064c09d40598da201041858bba80ab004405f8375151627dc6208bbf00aa3bf40508345000e2ffc0628c2480ab02fc008895d12be2a2c1ba811d170e029c0508037008b0adc06983e2806f02fc0088c41184a184c2408b870532141c5df8c390d8600dc572801f0096304c24e84bd067900de6128b87177e31040d983230322046c618854d00b20462008c16506ea01142bf81590aa2004405f8079010200dc39880191e562f0439b83c3020e0a042838c01054e031c22a4037817e004402280a102b20dd42bf807901021b44098805d138627e44db8885110e27a407d89db195a0b8c02a852b006e1be466088610646391c26284eb06da262c00f89e1061a27bc2f6818f0a7a023c0fa8099029201c41b4405d86ea15fc09880a1013a1c8c17f87f909fa08bc1bb80f301e2017426084eb12a6254461d82dd1c4611a4616405d80ba30047668c2680bb122402e4081874e0e5c65f89f9136e3cac035813280f30dd4022857f02b2028400880bf13fa258c5e289611852311404e83a70ff208bc23f8c051d1203c41598e23076201d632b84991b9901160088163017e0dd45488977115622b404e85070afe2a3403a8489008a04e4432807f0e2e02b454140458da23dc40508efd150603cc51d84eb008901ae0528040808b18bc1c38aa8802305941ba857f01021b4439a8079017e00440508159008a038c4d381f7137a039c4e040458142056436887350a5a0dd402280fb00d614f4068808906ca0acc1be868b198203746de885f10c213141d9803b0a6a0db419f830c81131b444ec89ab13a60154054406b8dea1cd4296806b06ca1a2c239885f05ba09cc3d189ec80d71b444d589d500aa0ea2022c13101421cd404e872305fe1fe427e8105045e0ddc07480f10ffa217c43188650bb217fc03f8045041625344a782dd00520b5a022c735091218bc14c87171ef20b72008c08100f2058c05f86f50da21cd42968375008a0a7c1dc83770ffa219403f801112d6225444b8a4b0912391c38b8a41148e034c15b40118e6a0dd414f83b906ee1ff4432807f10be09cc29680a301420224065896f002201ac4b840cb84e61e042d988410d7e0f342c680d481471cd405080890e2e298454082dd00d70d9401140458e6a14b41d787a1077204cc3fe8293054e218c18d85ff014628b4525806b0c5e01040228f79014a29147158a4281470ebc19184e5019502061ba857f00f2058c05f8375000e03e42a880a10262035c051808081f30dd44578979116229345478a69013a141c2448473150a02b615b80f7029a034c41540a38a7a0adc27d855f01a227744fd89eb06ca0acc1e0408181ae02b406b81310e460bfc11780a301d23a241da808101ba2fe206bc0e31389028e051822f015b277407d847313e1028e0748e8901022fe461e82990159020629684eb0d862a9c2ec822b100a21542ab82130912300a03cc16502c60dd403c857f1dfa1b4439a813706ea02840408f711c2a03ec051839701ae0ee2051c97512e225a405180a98532184c07c862f1ef1020639a8375014202041d38397197e03ec1dc8133014a02a40748103136201044f641038dea1b4439a852d09d61c5c4598805070e176410589a681031b4439a8089010228d454082dd070e039e3178859053204a2040c6f50da21cd429684eb0e2e22cc402838704e628cc5168a390d863c4203cc163017e020477e80d900f21cc4162806081b30dd42bf40819ee214f44bc8889073901e605f816306ea01e41628979149a2a3c51e850701023bb4083854d0646))) (q (ReplayFast.packedGroup 6 0x12e442f8273071204d42988b01008e1b0c191817901620b4469c400f8012267c1b8813711b6237413d839302120a4c00782a505462d0c0348155034a098c777848706c2145c5a383150a3a18dc283835d01ea3a4400986e9166a0bcc59b400f87260dc408486d906ba006c03984ae80130dc40078b470732057c0048a24801f08d45808371026e237400182f9072e32d41ce806906b614f429f86f5001e002c008805302c215f200ec6bf0e1a149a00cc52d1d91005e54b81348017002c00b816314460e9c00c4017963e005c00cc1651339005e0b18a230ebe0ddc082800305f20bfc7af8b0f16822bfc34582b310c221941b6807f002e2cb457881350322043200bc003001b121472780688017092459e40078f320252000c2490002003400382f91512002c17c87310062005a005c00d00020be40038a890016005e0b2897680170be44568589032e028454180e914ee1ef40208a6c800f0dd42bf800d00020be41ba800b002e2a1c39980071515005e1ba80010016003417c800700c1002e0068001002e006405082f9150e229c36c83751492002c14f839b003a00dc506812514c5002e17c8a8714e6184c5248375000e2a2c37a801114fe120429988a7146e0a64021862f0d06298c41a8837107a00bc13b8273001603a413d8cf11e5e0a9c26584c3023e283200ec39b0632067c02283208033059400bc00d00020be41ba8017150e25cc01880a10e7e314c5398a8b146e00f40218a62802f00041ba8c53001a0064050800105f2005c4ba897912e225a4317801f106a20f413b807f0f8a130c11040178032000417c801d01421b641ba809d0a0e04242f18589032e0d7401e802b01e200cc1da8041002e01b4642401780020dd400b802d1f160dfc11b4041832e178c6e1400d82be0dd42bf8163000201043988019001a00c62838030808300041ba8c5306ea15fc0b1804100022e140508c230092304423d8c3f093a0a643d68c1118460dd42c4803d0066038440f833d186d0126020816312b2256c3d680011b86065a022c09d1e2500be27d853d07260c6409b8375005e376c21c80930b5a027404c8209022615d4046404182be00041ba8c530081010e3e3862f05321372020c00102c6010402280a100960be438c828f0dea1b641ba857f008615244d9804913e5010e37a86d90b12065c074804316e22d545c18b7b0c261b0c10986b30a5e213a021c12f0dea029c02a8c351776084c1b2804280ab1bd43e3804910c60d942ff805480971bd41ba8bf313ae2e745b485330b1215fc5fb8bfb0d863acc35a4049814e04bc3e3862f0532217c43188650a6a0c6c0bf834304c2053c158818f01fa0c7a022c0410002058c1c98087007a27cc77189b30d6a18bc43185ff0a22026a020c00106ea314c0b1804100020be41ba8007177e27dc5ff8b87051e0d942c481970dee04bc0538c3901d2084c021cf1f109e131476c404180020dd40fe89f718a600f61c9827b054e006a01bc31919320aec04e80991dd100ce36c85070212065c07881531dee0c82017c4fb0a7a0c6409b8ddb08723da41ed809d01321b2404b401b8db2141c084858906ba0c840248e8e803300041ba8007873e0cd2000c24906ea02fc0008007014205642bf806f00322fa448e8be717aa2d7c0878e2d028a12043178683106a09dc3e38bc900362e5a00cc00106ea001c2bf80bf00322fbc04280ef06ea15fc037815916c618bc0508bd91246249404e83a70ff20414117805d01e201940148bde803f0a6431780428033001c00080bf02ca0dd42bf806f09121ce40ac80a10032007c0178613006626a44e382990c5e32343e3403382621c8c17f8377053218bc646803c805f27245e380e309fa11cc16e401f81420e9c43a89c90c26006c4dd401993a20e9c07184fd179e02f45f140078002001c0a58be680231b0c075834c800f02fc000800700222fa437a854714ae0dd4050857f1dfa2e5c5ea806f021e0d145e48533025e0d94011884f10ae030c13b826500661edc5ed862b0996131c0a7853b014a1382008cb5f17d21bd452b83750afe01bc0a2810f062e18bc43185ff0a2202845ea400780020044003816506ea00642bf806e80331cd41ba848902c625b444c889b01423bf451f8a4f08e6011452a4011800202fc003816501b201bc00e8e3f06ea027400883af026600640b18a2e80330a6c24487350a5a18bc0b1805b147e293c44c8a5108e633d41888a548023122437a87350a5a3dc40508011169e2d745ad86c30e2e184c0f9401189121cd414c862f02c6295452980c10e2d001e00080bf14b9000605f83750022000462186d1000e05642bf8b85187e0e1c317801913ea007c5fe86f90e4a219c18780ff1779007e1ba8397058a32fc099873100d500660008011000e05645c280bf18860dd42bf8c3f0c5e0284611848112b6256404e83a70ff208bc5fe8e8901e22ef41598e2300e9001e0088001177a00440008a890f5a004405f800118862a241c481010da20dd4003829f01423bf41e18c2317fa1cc409782b30d16159442f88610bb20db4184832305c22b8c0a6804b186e0cc46084007802200041ba857f187e027405f8c4315120e24368895b12b22e1414c862f000e04440508c371846120400c801f15c6012c24e83e1067a304200cc0a7061615ec54b40078266) (q (ReplayFast.packedGroup 6 0x21bc008800b0a7a0e744ca868b10ca01fc430836d13220acc436827d131e0e1c3688009001a2664295847f0aae13a426284f1000e0c2418689970646063c09a85ed03e201344d0804300d1003600981310656264c001886f0022002c29e839d132a1a2c42f827313220024006899706921afc0348365043d0036008800b002604c41958993000621bc29e839d132a1a2c432807f001a0022009c0110016002400184fd0b123dc40b18a1914361a2c42f886504e601fc0098a1f07ae003450e40138b661afc00480030a56285c2c680688023003c00882f90026002427585290006287400a8a270912155c40285d9004a0be400484eb0a520424282812701d200ac50b40158026004417c88b51439004600d880304ee005c00180210022009c00d88090bfe2014139880304ee005c368801506e2004c00485290006223c44880690dea1ff425687c506ee2854315816512ce00642828cf502420ee45138293022a28841f683f10166287c14e8c1900461bc400e870e802301a400a83a70036200c13b80170da20dc400184ad0f8a18ac008898f0742266c31681611341009e00a80130012058c50e83a702ca265a010c4b900d1006e00481650006002438b80150026006609b800902c6122423f847500320e9c437886d132e26644cd83d91341006609b8a21111e28744488a2707b2287a00bc015001200444c983a7006d005600a80130012000c00d86d100422c8c58c8163143600b458e8039031a006423f8b1b004e38ac31580a50cee218c18d801711f9006600484eb00060064034402d8da200242758529000611d4016838700c500b6004816314360bfc47e402180361b4400a800909d614a4001837d198211d4001868b10be1764004852909d6004c0b1816500422cac510899b0a0a02bc0fc80e90057091c2594021801214a427586d100060df4660847f02ca058c009802b005a008471588df11c2289c4d080b71ee900b650e88d511a61c9c4cb402b91ae236450f872713310086004852909d61b44001837d1982033c0b2816308ca1a2c431831b0056140c010402b87e218ac30e83dd002e04d454b8a1480430fc4315861d131e21bc4368a97016a04d200bc2ff07ba005a00dc015002600240018b0b00de232c4668b0902c6286400d871702ca11d44c98b0d0fc23dd43fc401b8df2004c58584ab0006200c13b801b15da0e046838721161a18ac24787470a06179c1a083f10d4a00fc141401b8012000c0b18a190262321c586847500d211cc57b4015801213ac2948003002a2c2424481630aae2864401813104ee1f1c576803b0061005603486f5002a1b4400484eb0a52000c24481630aae006450d8803031a04c413b8c87022a2c7200ac6d1001213ac294800306fa12246604013801214a400180130676200c402827704e600ac00d801506c601a410f86c315f21a2c57b4015802a04d400d802b001214a400180130676200c13b8021060e1a2c5778ef1007600d2010c00900062c240b187c714322bb401d8ef0802b006c01580090a52000c009833b101217fc403869f090613ac2e7802110a6020c00a816315da18ac58683a114310086004852900060cec4018277060e1a2c46888cf11fa119c0b18020803700ac00485290006004c19d880304ee18a432e83f50aa604dc1b88069005a006c0178ef1026a00cc25c805700420e9c643807d0936107c4cd4033801200ac019803782c62862019c013001214a4001833b100609dc0158069003600bc016813700633cfc64380a5009e2c3200dc00900060c1c00d83a711f500be004800315da12e450a83a702ca263a016c00306ee0e5c1ca87fd00362bb2015c00f001214a40018013067620142ec82f9142e01a40b3820b09ae259a010c0090a52000c19d880f0c66201c34f848309d60a6c2e7805f002a020c03383cf144218ac1ff8a1f07d2109c06d84628037000c35a83071431004e00481650026006c00f813106561d1c00484eb0a52000c4c984850aae200c13b868b132a0dc41748843072e0a84026898f096202ea00fc07b0011006e009800f001213ac2948003090a155c40182770036007c50c86d10d16286c1b88747077a01a41bb8018803f051c1b883930e8e0ef200dc0090a52000c27584850aae200c13b862902620cac3fc82ff0796006c46588cd0f2a2c3200dc003095a01a2009c00909d614a400188df11c2003c51382110da200444d083a708ce2c8c1c0813e80230594004400f82c6002612480111622003c4cf80091642000c0098b4705b22c02009cb010e7e00445888069001e267c0048b2111b6237400183ef0016057c5128357074a09f401082b9066d0046007899f05f208d2007c0091642000c0078a2509fa0be47af8b0100162c445a3868b10be09cc1098068801f00245808b21001e03a407b800b00d2236c46e80030dee0d9429882130d863c7c135884f09862cbc13b8011162205d45a383830f6d0046097885c801f2c045908003032e0c4c5888021056601a41db8b471d5e1cfc1668d0a801300244cf800f162200441ca8399066e2d1c58080690da20e9c5128f7100160dc446d88dd000614c425c826710c2141c1b6830b026a0a840094011874e28947b8800b06e2236c46e8003160201a429881fd0a0e2d1c1de801104ce1d1c009c06d0afa027c00940118006) (ReplayFast.packedGroup 3 0x200240068007000a05944d284fd001613ac29481050ff2239c4748011000608bc07480f101ea00a41238b3b154e11d43dc4005801a0be4008800900063d7c1ab83a500d2042c0078e87002605944c989950e7e0ae44c7800509ea002c11e899a802700240b2886c801f004c006c01f000e0054007800d145500560048037003e004400380090006003c51581fd0e7e3abc1408a1b059a01a437b82b31a163d9c07b800a80270dc40284011801200440b28990802300240578163142d003639f80e4800b04c4643800504f9001e00481650012058c0098967002604c419589930006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23752 : (runProg 6 (evenMask 217) (s23752,get4 s23752 0) p23752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h70 h78 h90 h92 h96 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s23752 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1067 u22 22),Z5194,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1863,(R Z5748 u126 126),Z1863,Z1863⟩,⟨(R u113 Z2714 113),Z7795,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z194,Z4104,Z194,Z194⟩,⟨Z1190,Z5299,Z1190,Z1190⟩,⟨(R u8 Z2065 8),Z6784,(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2863⟩,⟨⟨(R u43 Z531 43),(R Z4436 u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1374,(R (R Z5438 u22 22) u90 90),Z1374,Z1374⟩,⟨(R u107 Z2275 107),Z7232,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z908 u22 22),Z4940,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1587,Z5576,Z1587,Z1587⟩,⟨(R u113 Z2518 113),Z7552,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3810,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u70 Z1129 70),(R Z5215 u22 22),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1890,Z5828,Z1890,Z1890⟩,(R Z2782 u126 126)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4228,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1231,(R Z5321 u22 22),Z1231,Z1231⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6829 u92 92),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2882⟩,⟨⟨Z593,Z4500,Z593,Z593⟩,⟨(R Z1411 u92 92),(R Z5459 u22 22),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2326 109),Z7402,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3235⟩,⟨⟨Z970,(R Z4962 u22 22),Z970,Z970⟩,⟨(R u96 Z1606 96),(R Z5618 u90 90),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2550 113),(R Z7643 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3842,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1152,(R Z5238 u90 90),Z1152,Z1152⟩,⟨(R u70 Z1984 70),Z5865,(R u70 Z1984 70),(R u70 Z1984 70)⟩,Z2819⟩,⟨⟨(R Z350 u72 72),Z4310,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1302 u90 90),(R Z5347 u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2212 43),Z6872,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2953⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z4652,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1488,(R Z5498 u22 22),Z1488,Z1488⟩,⟨Z2382,(R Z7451 u92 92),Z2382,Z2382⟩,(R u96 Z3299 96)⟩,⟨⟨Z996,(R Z4987 u90 90),Z996,Z996⟩,⟨(R u96 (R (R Z1676 u80 80) u92 92) 96),(R (R Z5648 u90 90) u126 126),(R u96 (R (R Z1676 u80 80) u92 92) 96),(R u96 (R (R Z1676 u80 80) u92 92) 96)⟩,⟨(R u113 Z2603 113),Z7702,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3599⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨Z1173,Z5262,Z1173,Z1173⟩,⟨Z2047,(R Z6456 u92 92),Z2047,Z2047⟩,Z2842⟩,⟨⟨(R u65 Z434 65),(R Z4356 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1320,Z5408,Z1320,Z1320⟩,⟨(R u107 Z2238 107),Z7149,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u16 Z784 16),(R Z4730 u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1516,Z5528,Z1516,Z1516⟩,⟨(R u49 Z2491 49),(R Z7522 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3418⟩,⟨⟨Z1021,(R Z5027 u126 126),Z1021,Z1021⟩,⟨Z1779,Z5694,Z1779,Z1779⟩,⟨(R u124 Z2665 124),(R Z7745 u92 92),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3761,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1077,Z5200,Z1077,Z1077⟩,⟨Z1875,Z5791,Z1875,Z1875⟩,⟨(R u113 Z2725 113),Z7837,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4120,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1194,(R Z5305 u126 126),Z1194,Z1194⟩,⟨(R u8 Z2069 8),(R Z6796 u92 92),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2867⟩,⟨⟨(R u107 Z548 107),(R Z4448 u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1383,(R Z5443 u22 22),Z1383,Z1383⟩,⟨(R u45 Z2300 45),Z7246,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3171⟩,⟨⟨Z932,Z4948,Z932,Z932⟩,⟨Z1591,(R Z5582 u126 126),Z1591,Z1591⟩,⟨Z2522,(R Z7588 u92 92),Z2522,Z2522⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3817,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u70 Z1135 70),(R (R Z5220 u22 22) u126 126),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u109 Z1930 109),(R Z5837 u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2786 u126 126)⟩,⟨⟨(R u8 Z309 8),Z4240,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1240,(R Z5326 u22 22),Z1240,Z1240⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6842 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2889⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4528,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1427,(R Z5473 u22 22),Z1427,Z1427⟩,⟨(R u45 Z2330 45),Z7428,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3258⟩,⟨⟨Z983,Z4967,Z983,Z983⟩,⟨Z1612,(R Z5625 u90 90),Z1612,Z1612⟩,⟨(R u113 Z2554 113),Z7667,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1156,(R Z5242 u90 90),Z1156,Z1156⟩,⟨(R u70 Z1989 70),Z6008,(R u70 Z1989 70),(R u70 Z1989 70)⟩,Z2827⟩,⟨⟨(R u8 Z359 8),(R (R Z4318 u22 22) u90 90),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1308,Z5352,Z1308,Z1308⟩,⟨(R u43 Z2222 43),Z7089,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 Z2975 124)⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4672,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1498,(R (R Z5504 u22 22) u126 126),Z1498,Z1498⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7456,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u124 (R u96 Z3309 96) 124)⟩,⟨⟨Z1000,Z4994,Z1000,Z1000⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5658,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2616 113),Z7711,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3613⟩⟩,⟨⟨⟨Z161,Z4056,Z161,Z161⟩,⟨Z1178,Z5267,Z1178,Z1178⟩,⟨Z2052,Z6599,Z2052,Z2052⟩,Z2847⟩,⟨⟨Z459,(R Z4368 u22 22),Z459,Z459⟩,⟨Z1324,Z5414,Z1324,Z1324⟩,⟨Z2242,Z7159,Z2242,Z2242⟩,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4923,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1541 u22 22) u32 32),Z5537,(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,⟨(R u49 Z2505 49),(R Z7528 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3464⟩,⟨⟨Z1028,(R Z5034 u126 126),Z1028,Z1028⟩,⟨Z1784,Z5701,Z1784,Z1784⟩,⟨(R u124 Z2672 124),Z7774,(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1093,(R Z5206 u126 126),Z1093,Z1093⟩,⟨Z1880,(R Z5809 u126 126),Z1880,Z1880⟩,Z2745⟩,⟨⟨(R u65 Z231 65),(R Z4196 u22 22),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1200,(R Z5312 u126 126),Z1200,Z1200⟩,⟨Z2083,Z6805,Z2083,Z2083⟩,Z2871⟩,⟨⟨(R u107 Z557 107),(R Z4456 u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1398,(R Z5449 u22 22),Z1398,Z1398⟩,⟨(R u45 Z2311 45),(R Z7251 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3180⟩,⟨⟨Z941,(R (R Z4953 u22 22) u90 90),Z941,Z941⟩,⟨Z1598,(R Z5589 u90 90),Z1598,Z1598⟩,⟨(R u49 Z2526 49),Z7602,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1139,Z5224,Z1139,Z1139⟩,⟨Z1955,Z5846,Z1955,Z1955⟩,Z2797⟩,⟨⟨Z341,Z4252,Z341,Z341⟩,⟨Z1254,Z5332,Z1254,Z1254⟩,⟨Z2177,Z6853,Z2177,Z2177⟩,Z2893⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4548 u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1439 u32 32) u60 60),(R (R Z5479 u22 22) u126 126),(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u45 Z2335 45),Z7441,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3264⟩,⟨⟨Z988,Z4973,Z988,Z988⟩,⟨(R u96 Z1653 96),(R Z5633 u90 90),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2558 113),(R Z7688 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1161,Z5249,Z1161,Z1161⟩,⟨Z2017,Z6304,Z2017,Z2017⟩,Z2834⟩,⟨⟨(R u8 Z363 8),(R Z4328 u22 22),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1312,Z5372,Z1312,Z1312⟩,⟨(R u107 Z2229 107),Z7112,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u43 Z3018 43)⟩,⟨⟨Z764,(R Z4686 u126 126),Z764,Z764⟩,⟨Z1505,(R Z5510 u90 90),Z1505,Z1505⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7460,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3322⟩,⟨⟨Z1004,Z5001,Z1004,Z1004⟩,⟨Z1754,Z5676,Z1754,Z1754⟩,⟨(R Z2650 u60 60),Z7732,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3635⟩⟩,⟨⟨⟨Z177,Z4068,Z177,Z177⟩,⟨Z1182,Z5286,Z1182,Z1182⟩,⟨(R u8 Z2056 8),Z6735,(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2852⟩,⟨⟨(R u78 Z486 78),Z4400,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1330,(R Z5426 u22 22),Z1330,Z1330⟩,⟨(R u43 Z2247 43),Z7191,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u124 (R Z3104 u92 92) 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4929,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 (R u78 Z1548 78) 96),Z5561,(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨(R u113 Z2509 113),Z7533,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3489⟩,⟨⟨(R Z1037 u92 92),Z5046,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u107 Z1827 107),Z5726,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2681,Z7783,Z2681,Z2681⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1125,(R Z5210 u22 22),Z1125,Z1125⟩,⟨Z1886,Z5819,Z1886,Z1886⟩,(R Z2759 u22 22)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4206,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u8 Z1211 8),(R Z5316 u22 22),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z2099 u72 72),Z6812,(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2877⟩,⟨⟨(R u16 Z577 16),(R Z4468 u90 90),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1407 u92 92),(R Z5455 u22 22),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2317 109),Z7263,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3211⟩,⟨⟨Z959,(R Z4958 u22 22),Z959,Z959⟩,⟨(R u96 Z1602 96),(R (R Z5596 u90 90) u126 126),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u49 Z2530 49),Z7622,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3829,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1148,Z5231,Z1148,Z1148⟩,⟨Z1975,Z5856,Z1975,Z1975⟩,Z2810⟩,⟨⟨Z346,(R Z4263 u90 90),Z346,Z346⟩,⟨Z1278,(R Z5341 u90 90),Z1278,Z1278⟩,⟨Z2202,Z6863,Z2202,Z2202⟩,(R u113 Z2928 113)⟩,⟨⟨(R u109 Z657 109),Z4626,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1471,(R (R Z5492 u22 22) u126 126),Z1471,Z1471⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7445 u92 92),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3278⟩,⟨⟨Z992,Z4978,Z992,Z992⟩,⟨(R u96 (R (R Z1672 u80 80) u92 92) 96),(R Z5642 u90 90),(R u96 (R (R Z1672 u80 80) u92 92) 96),(R u96 (R (R Z1672 u80 80) u92 92) 96)⟩,⟨(R u49 Z2588 49),(R Z7695 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1165,Z5254,Z1165,Z1165⟩,⟨Z2032,Z6378,Z2032,Z2032⟩,Z2838⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R Z4340 u22 22),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1316,Z5393,Z1316,Z1316⟩,⟨(R u107 Z2234 107),Z7137,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R Z774 u80 80),(R Z4702 u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1510,Z5521,Z1510,Z1510⟩,⟨(R Z2484 u80 80),(R Z7502 u92 92),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3337⟩,⟨⟨Z1009,Z5008,Z1009,Z1009⟩,⟨Z1769,(R Z5685 u126 126),Z1769,Z1769⟩,⟨(R Z2654 u60 60),(R Z7737 u92 92),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3652⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4088,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1186,Z5291,Z1186,Z1186⟩,⟨Z2060,Z6742,Z2060,Z2060⟩,Z2856⟩,⟨⟨(R u78 Z503 78),(R Z4422 u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1365,(R (R Z5432 u22 22) u90 90),Z1365,Z1365⟩,⟨(R u107 Z2270 107),Z7200,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z904 u22 22),Z4936,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1583,(R Z5570 u126 126),Z1583,Z1583⟩,⟨(R u113 Z2513 113),Z7537,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3496⟩,⟨⟨Z1062,(R Z5052 u126 126),Z1062,Z1062⟩,⟨Z1850,Z5742,Z1850,Z1850⟩,⟨(R u49 Z2700 49),Z7790,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1068,(R Z5195 u90 90),Z1068,Z1068⟩,⟨Z1866,Z5749,Z1866,Z1866⟩,⟨(R u113 Z2718 113),Z7796,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4108,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1191,(R Z5301 u126 126),Z1191,Z1191⟩,⟨Z2066,Z6787,Z2066,Z2066⟩,Z2864⟩,⟨⟨(R u107 Z542 107),(R Z4442 u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1377,(R (R Z5439 u22 22) u90 90),Z1377,Z1377⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7238 u92 92),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u109 Z3151 109)⟩,⟨⟨Z922,Z4941,Z922,Z922⟩,⟨Z1588,Z5577,Z1588,Z1588⟩,⟨(R u113 Z2519 113),Z7553,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3811,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u70 Z1131 70),(R Z5216 u22 22),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u45 Z1892 45),(R Z5830 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2783⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z4232,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R u96 Z1232 96),(R Z5322 u22 22),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6833,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2885⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4506 u126 126),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1415,(R Z5460 u22 22),Z1415,Z1415⟩,⟨(R u109 Z2327 109),Z7405,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3236⟩,⟨⟨Z971,(R (R Z4964 u22 22) u126 126),Z971,Z971⟩,⟨(R u96 Z1607 96),(R Z5619 u90 90),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2551 113),(R Z7646 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3843,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1153,(R Z5239 u90 90),Z1153,Z1153⟩,⟨(R u70 Z1985 70),(R Z5868 u126 126),(R u70 Z1985 70),(R u70 Z1985 70)⟩,Z2821⟩,⟨⟨(R Z351 u72 72),Z4312,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R Z1304 u90 90),(R Z5348 u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2213 43),Z6873,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2965⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4656,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1489,(R Z5499 u22 22),Z1489,Z1489⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7452 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u96 Z3300 96)⟩,⟨⟨Z997,(R (R Z4989 u90 90) u126 126),Z997,Z997⟩,⟨(R u96 (R (R Z1677 u80 80) u92 92) 96),(R Z5649 u90 90),(R u96 (R (R Z1677 u80 80) u92 92) 96),(R u96 (R (R Z1677 u80 80) u92 92) 96)⟩,⟨(R u113 Z2604 113),Z7703,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3601⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3884,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1175,Z5263,Z1175,Z1175⟩,⟨Z2048,Z6504,Z2048,Z2048⟩,Z2843⟩,⟨⟨(R u65 Z437 65),(R (R Z4362 u22 22) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1321,(R Z5410 u126 126),Z1321,Z1321⟩,⟨(R u107 Z2239 107),Z7152,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4732 u126 126),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1519,(R Z5530 u126 126),Z1519,Z1519⟩,⟨(R u49 Z2492 49),(R Z7523 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3437⟩,⟨⟨Z1022,Z5030,Z1022,Z1022⟩,⟨Z1780,Z5697,Z1780,Z1780⟩,⟨(R u124 Z2668 124),(R Z7758 u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3762,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1089,Z5202,Z1089,Z1089⟩,⟨Z1876,Z5792,Z1876,Z1876⟩,⟨(R u113 Z2726 113),Z7839,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4190,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1197,Z5306,Z1197,Z1197⟩,⟨Z2076,Z6797,Z2076,Z2076⟩,Z2868⟩,⟨⟨(R u107 Z551 107),(R Z4450 u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1385,(R Z5445 u22 22),Z1385,Z1385⟩,⟨(R u45 Z2301 45),Z7247,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3173⟩,⟨⟨(R Z933 u90 90),(R Z4950 u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1592,Z5583,Z1592,Z1592⟩,⟨(R u49 Z2523 49),(R Z7596 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3521⟩⟩,⟨⟨⟨Z35,Z3818,Z35,Z35⟩,⟨Z1136,(R Z5221 u22 22),Z1136,Z1136⟩,⟨(R u109 Z1931 109),Z5839,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2787⟩,⟨⟨(R u8 Z310 8),(R Z4246 u126 126),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u96 Z1242 96),(R Z5327 u90 90),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2155,(R Z6846 u92 92),Z2155,Z2155⟩,Z2890⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4534,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1434 u32 32),(R Z5474 u22 22),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u45 Z2331 45),(R Z7434 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3260⟩,⟨⟨Z984,Z4968,Z984,Z984⟩,⟨Z1614,(R Z5627 u90 90),Z1614,Z1614⟩,⟨(R u113 Z2555 113),Z7673,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1158,(R Z5243 u90 90),Z1158,Z1158⟩,⟨Z1990,Z6148,Z1990,Z1990⟩,Z2830⟩,⟨⟨(R u8 Z360 8),(R Z4322 u22 22),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1309,Z5358,Z1309,Z1309⟩,⟨(R u43 Z2224 43),Z7092,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u124 Z2986 124)⟩,⟨⟨Z724,Z4676,Z724,Z724⟩,⟨Z1499,(R Z5505 u22 22),Z1499,Z1499⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7457,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u96 Z3310 96)⟩,⟨⟨Z1001,Z4997,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5659,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2617 113),Z7719,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3620⟩⟩,⟨⟨⟨Z165,Z4060,Z165,Z165⟩,⟨Z1179,Z5280,Z1179,Z1179⟩,⟨(R u8 Z2053 8),Z6600,(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2848⟩,⟨⟨Z475,(R Z4370 u90 90),Z475,Z475⟩,⟨Z1325,(R (R Z5418 u22 22) u90 90),Z1325,Z1325⟩,⟨(R u43 Z2243 43),Z7160,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u124 (R Z3101 u92 92) 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4924 u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1543 u14 14) u22 22) u32 32),Z5538,(R (R (R Z1543 u14 14) u22 22) u32 32),(R (R (R Z1543 u14 14) u22 22) u32 32)⟩,⟨(R u113 Z2506 113),(R Z7529 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3465⟩,⟨⟨Z1031,Z5035,Z1031,Z1031⟩,⟨(R u43 Z1789 43),(R Z5703 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2673,Z7775,Z2673,Z2673⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3769,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1094,Z5207,Z1094,Z1094⟩,⟨Z1882,Z5810,Z1882,Z1882⟩,Z2748⟩,⟨⟨(R u65 Z232 65),Z4200,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1201,(R Z5313 u22 22),Z1201,Z1201⟩,⟨Z2089,Z6806,Z2089,Z2089⟩,Z2872⟩,⟨⟨(R u107 Z558 107),(R (R Z4462 u90 90) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1400,(R Z5450 u22 22),Z1400,Z1400⟩,⟨(R u45 Z2312 45),(R Z7255 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3181⟩,⟨⟨Z954,(R Z4954 u22 22),Z954,Z954⟩,⟨(R u96 Z1599 96),(R Z5591 u90 90),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u49 Z2527 49),Z7604,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u70 Z1140 70),Z5227,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1964,(R Z5852 u126 126),Z1964,Z1964⟩,Z2801⟩,⟨⟨Z342,(R Z4254 u22 22),Z342,Z342⟩,⟨Z1255,Z5335,Z1255,Z1255⟩,⟨Z2178,Z6855,Z2178,Z2178⟩,(R u49 Z2902 49)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4592,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1466,(R Z5480 u22 22),Z1466,Z1466⟩,⟨(R u45 Z2337 45),Z7442,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3266⟩,⟨⟨Z989,Z4974,Z989,Z989⟩,⟨(R u96 Z1655 96),(R (R Z5636 u90 90) u126 126),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2575,(R Z7689 u92 92),Z2575,Z2575⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1162,Z5250,Z1162,Z1162⟩,⟨Z2018,(R Z6312 u92 92),Z2018,Z2018⟩,Z2835⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R Z4334 u22 22),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1313,Z5382,Z1313,Z1313⟩,⟨(R u107 Z2230 107),Z7125,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z767,(R Z4688 u126 126),Z767,Z767⟩,⟨Z1506,(R Z5515 u90 90),Z1506,Z1506⟩,⟨Z2435,Z7478,Z2435,Z2435⟩,Z3324⟩,⟨⟨Z1005,Z5004,Z1005,Z1005⟩,⟨Z1755,Z5681,Z1755,Z1755⟩,⟨Z2651,(R Z7733 u92 92),Z2651,Z2651⟩,Z3637⟩⟩,⟨⟨⟨Z187,(R Z4072 u90 90),Z187,Z187⟩,⟨Z1183,Z5287,Z1183,Z1183⟩,⟨Z2057,Z6736,Z2057,Z2057⟩,Z2853⟩,⟨⟨(R u78 Z492 78),Z4402,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1360,(R (R Z5429 u22 22) u126 126),Z1360,Z1360⟩,⟨(R u43 Z2249 43),(R Z7192 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3105⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4932,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u78 Z1553 78),Z5562,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u113 Z2510 113),Z7534,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3491⟩,⟨⟨(R Z1039 u92 92),Z5047,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1833,Z5727,Z1833,Z1833⟩,⟨(R u49 Z2682 49),Z7784,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3797,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1126,(R Z5211 u22 22),Z1126,Z1126⟩,⟨Z1887,Z5823,Z1887,Z1887⟩,Z2764⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z4208,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u8 Z1220 8),(R Z5318 u22 22),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2100 u72 72),(R Z6819 u92 92),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2878⟩,⟨⟨Z579,Z4488,Z579,Z579⟩,⟨(R Z1408 u92 92),(R Z5456 u22 22),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2322 109),Z7264,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3220⟩,⟨⟨Z960,(R Z4959 u22 22),Z960,Z960⟩,⟨(R u96 Z1603 96),(R Z5601 u90 90),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u49 Z2531 49),(R Z7633 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1149,(R Z5233 u126 126),Z1149,Z1149⟩,⟨(R u70 Z1979 70),(R Z5858 u126 126),(R u70 Z1979 70),(R u70 Z1979 70)⟩,Z2815⟩,⟨⟨(R Z347 u72 72),(R Z4264 u90 90),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1292,(R Z5344 u90 90),Z1292,Z1292⟩,⟨Z2203,Z6869,Z2203,Z2203⟩,(R u113 Z2934 113)⟩,⟨⟨(R u109 Z659 109),Z4628,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1477,(R Z5493 u22 22),Z1477,Z1477⟩,⟨(R u109 Z2360 109),(R Z7447 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u124 Z3295 124)⟩,⟨⟨Z993,(R Z4979 u90 90),Z993,Z993⟩,⟨(R u96 (R Z1673 u92 92) 96),(R Z5643 u90 90),(R u96 (R Z1673 u92 92) 96),(R u96 (R Z1673 u92 92) 96)⟩,⟨(R u49 Z2590 49),(R Z7696 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1166,(R Z5256 u126 126),Z1166,Z1166⟩,⟨Z2043,Z6380,Z2043,Z2043⟩,Z2839⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R Z4350 u22 22),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1317,Z5398,Z1317,Z1317⟩,⟨(R u107 Z2235 107),Z7139,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z775 u80 80),(R Z4704 u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1513,Z5524,Z1513,Z1513⟩,⟨(R Z2485 u80 80),Z7506,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3357⟩,⟨⟨Z1016,(R Z5010 u126 126),Z1016,Z1016⟩,⟨Z1771,Z5688,Z1771,Z1771⟩,⟨(R u124 Z2659 124),(R Z7738 u92 92),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3654⟩⟩,⟨⟨⟨Z191,Z4092,Z191,Z191⟩,⟨Z1187,Z5293,Z1187,Z1187⟩,⟨(R u8 Z2062 8),Z6745,(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2857⟩,⟨⟨(R Z509 u90 90),(R Z4424 u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1368,(R (R Z5434 u22 22) u90 90),Z1368,Z1368⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7205 u92 92),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z905 u22 22),(R Z4937 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1584,Z5572,Z1584,Z1584⟩,⟨(R u113 Z2515 113),Z7538,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3498⟩,⟨⟨(R Z1063 u22 22),Z5053,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1853,Z5743,Z1853,Z1853⟩,⟨(R u113 Z2708 113),Z7791,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1070,Z5196,Z1070,Z1070⟩,⟨Z1869,(R Z5752 u126 126),Z1869,Z1869⟩,⟨(R u113 Z2719 113),Z7833,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4114 u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1192,Z5302,Z1192,Z1192⟩,⟨(R u8 Z2067 8),Z6793,(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2865⟩,⟨⟨(R u107 Z545 107),(R Z4444 u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1381,(R (R (R Z5441 u22 22) u90 90) u126 126),Z1381,Z1381⟩,⟨(R u107 Z2277 107),Z7239,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z930 u90 90),Z4944,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1589,(R Z5579 u126 126),Z1589,Z1589⟩,⟨(R u113 Z2520 113),Z7554,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3813,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1133 70),(R Z5217 u22 22),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u45 Z1899 45),Z5831,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R Z2784 u126 126)⟩,⟨⟨Z300,Z4234,Z300,Z300⟩,⟨(R u96 Z1236 96),(R Z5323 u22 22),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6838,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2887⟩,⟨⟨(R Z613 u80 80),(R Z4508 u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1416,(R (R Z5462 u22 22) u126 126),Z1416,Z1416⟩,⟨(R u109 Z2328 109),Z7408,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3237⟩,⟨⟨Z979,(R Z4965 u22 22),Z979,Z979⟩,⟨(R u96 Z1608 96),(R Z5620 u90 90),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2552 113),Z7654,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3847,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1154,(R Z5240 u90 90),Z1154,Z1154⟩,⟨Z1986,(R Z5871 u126 126),Z1986,Z1986⟩,Z2822⟩,⟨⟨Z352,(R Z4314 u22 22),Z352,Z352⟩,⟨(R Z1305 u90 90),(R (R Z5350 u90 90) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2214 43),Z7073,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4660,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1493,(R (R Z5501 u22 22) u126 126),Z1493,Z1493⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7453,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u124 Z3307 124)⟩,⟨⟨Z998,(R Z4990 u90 90),Z998,Z998⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5652 u90 90) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2605 113),Z7704,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3606⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3885,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1176,Z5264,Z1176,Z1176⟩,⟨Z2049,Z6597,Z2049,Z2049⟩,Z2844⟩,⟨⟨(R u65 Z440 65),(R (R Z4364 u22 22) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,Z5411,Z1322,Z1322⟩,⟨(R u107 Z2240 107),Z7155,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4921,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1526,Z5531,Z1526,Z1526⟩,⟨(R u49 Z2495 49),(R Z7525 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3460⟩,⟨⟨Z1025,Z5031,Z1025,Z1025⟩,⟨Z1781,Z5698,Z1781,Z1781⟩,⟨(R u124 Z2669 124),(R Z7764 u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1090,Z5203,Z1090,Z1090⟩,⟨Z1877,Z5798,Z1877,Z1877⟩,⟨Z2734,Z7842,Z2734,Z2734⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4192,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1198,(R Z5308 u126 126),Z1198,Z1198⟩,⟨Z2078,Z6798,Z2078,Z2078⟩,Z2869⟩,⟨⟨(R u107 Z554 107),(R Z4452 u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1386,(R Z5447 u22 22),Z1386,Z1386⟩,⟨(R u45 Z2309 45),(R Z7248 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3176⟩,⟨⟨(R Z934 u90 90),Z4951,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1593 u32 32),(R Z5586 u126 126),(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨(R u49 Z2524 49),Z7597,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3820,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u70 Z1137 70),(R Z5222 u90 90),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1943,(R Z5841 u126 126),Z1943,Z1943⟩,Z2795⟩,⟨⟨Z320,(R Z4248 u126 126),Z320,Z320⟩,⟨(R u96 Z1245 96),Z5328,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2175,Z6850,Z2175,Z2175⟩,Z2891⟩,⟨⟨(R u45 Z633 45),Z4536,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1435 u32 32) u60 60),(R Z5475 u22 22),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u45 Z2332 45),Z7435,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3262⟩,⟨⟨Z985,Z4970,Z985,Z985⟩,⟨Z1616,(R Z5631 u90 90),Z1616,Z1616⟩,⟨(R u113 Z2556 113),Z7675,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1159,(R Z5246 u90 90),Z1159,Z1159⟩,⟨Z1996,Z6160,Z1996,Z1996⟩,Z2831⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R Z4324 u22 22),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1310,Z5362,Z1310,Z1310⟩,⟨(R u43 Z2225 43),Z7098,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u16 Z732 16),Z4678,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1503,(R (R Z5508 u22 22) u126 126),Z1503,Z1503⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7458,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3318⟩,⟨⟨Z1002,Z4998,Z1002,Z1002⟩,⟨Z1731,(R Z5661 u126 126),Z1731,Z1731⟩,⟨Z2628,Z7720,Z2628,Z2628⟩,Z3632⟩⟩,⟨⟨⟨Z175,(R Z4062 u22 22),Z175,Z175⟩,⟨Z1180,(R Z5283 u126 126),Z1180,Z1180⟩,⟨Z2054,Z6664,Z2054,Z2054⟩,Z2849⟩,⟨⟨(R Z480 u14 14),Z4396,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1326,(R Z5419 u22 22),Z1326,Z1326⟩,⟨(R u43 Z2244 43),Z7164,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u124 (R Z3102 u92 92) 124)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4925,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u32 32),(R Z5540 u126 126),(R (R (R Z1545 u14 14) u22 22) u32 32),(R (R (R Z1545 u14 14) u22 22) u32 32)⟩,⟨(R u113 Z2507 113),(R Z7530 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3467⟩,⟨⟨Z1034,Z5043,Z1034,Z1034⟩,⟨(R u107 Z1815 107),Z5704,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u124 Z2674 124),Z7781,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1122,(R Z5208 u22 22),Z1122,Z1122⟩,⟨Z1884,Z5817,Z1884,Z1884⟩,(R Z2756 u22 22)⟩,⟨⟨(R u65 Z233 65),(R Z4202 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u8 Z1207 8),(R (R Z5314 u22 22) u90 90),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2092,Z6809,Z2092,Z2092⟩,Z2873⟩,⟨⟨Z559,(R (R Z4464 u90 90) u126 126),Z559,Z559⟩,⟨Z1401,(R (R Z5452 u22 22) u126 126),Z1401,Z1401⟩,⟨(R u109 Z2315 109),(R Z7256 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3182⟩,⟨⟨Z957,(R Z4955 u22 22),Z957,Z957⟩,⟨(R u96 Z1600 96),(R Z5592 u90 90),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u49 Z2528 49),Z7609,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u70 Z1141 70),Z5229,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R Z1967 u6 6),Z5853,(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2807⟩,⟨⟨Z343,(R Z4256 u22 22),Z343,Z343⟩,⟨Z1258,Z5339,Z1258,Z1258⟩,⟨Z2200,Z6857,Z2200,Z2200⟩,Z2916⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4604,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1467,(R Z5483 u22 22),Z1467,Z1467⟩,⟨(R u109 Z2356 109),Z7443,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3267⟩,⟨⟨Z990,Z4975,Z990,Z990⟩,⟨(R u96 Z1660 96),(R Z5637 u90 90),(R u96 Z1660 96),(R u96 Z1660 96)⟩,⟨(R u49 Z2576 49),(R Z7691 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1163,Z5252,Z1163,Z1163⟩,⟨Z2020,Z6356,Z2020,Z2020⟩,Z2836⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z4336 u22 22),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1314,Z5390,Z1314,Z1314⟩,⟨(R u107 Z2232 107),(R Z7128 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R Z772 u80 80),Z4694,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1507,(R Z5516 u90 90),Z1507,Z1507⟩,⟨(R u16 Z2455 16),Z7484,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3326⟩,⟨⟨Z1007,Z5006,Z1007,Z1007⟩,⟨Z1756,Z5682,Z1756,Z1756⟩,⟨(R Z2652 u60 60),(R Z7735 u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3639⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4076,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1184,Z5288,Z1184,Z1184⟩,⟨(R u8 Z2058 8),Z6739,(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2854⟩,⟨⟨(R u78 Z496 78),Z4404,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1361,(R Z5430 u22 22),Z1361,Z1361⟩,⟨(R u43 Z2251 43),Z7193,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4933,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 (R u78 Z1559 78) 96),Z5566,(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨(R u113 Z2511 113),Z7535,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3493⟩,⟨⟨(R Z1040 u92 92),(R Z5049 u126 126),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1837,Z5733,Z1837,Z1837⟩,⟨(R u49 Z2688 49),Z7786,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1127 70),(R Z5213 u22 22),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1888,(R Z5826 u126 126),Z1888,Z1888⟩,Z2772⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4212,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R (R Z1223 u22 22) u32 32),(R Z5319 u22 22),(R (R Z1223 u22 22) u32 32),(R (R Z1223 u22 22) u32 32)⟩,⟨(R Z2101 u72 72),Z6821,(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2879⟩,⟨⟨(R u16 Z582 16),Z4496,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1409 u92 92),(R Z5457 u22 22),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2323 109),Z7282,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3232⟩,⟨⟨Z962,(R Z4960 u22 22),Z962,Z962⟩,⟨(R u96 Z1604 96),(R Z5603 u90 90),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u49 Z2532 49),Z7634,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3831,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1150,Z5234,Z1150,Z1150⟩,⟨Z1980,Z5859,Z1980,Z1980⟩,Z2816⟩,⟨⟨(R Z348 u72 72),Z4294,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1293,(R Z5345 u90 90),Z1293,Z1293⟩,⟨Z2204,Z6870,Z2204,Z2204⟩,(R u113 Z2937 113)⟩,⟨⟨(R u109 Z660 109),Z4631,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1483,(R Z5494 u22 22),Z1483,Z1483⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7449 u92 92),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u124 Z3296 124)⟩,⟨⟨Z994,(R Z4983 u90 90),Z994,Z994⟩,⟨(R u96 (R (R Z1674 u80 80) u92 92) 96),(R (R Z5645 u90 90) u126 126),(R u96 (R (R Z1674 u80 80) u92 92) 96),(R u96 (R (R Z1674 u80 80) u92 92) 96)⟩,⟨(R u49 Z2591 49),Z7697,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,Z5257,Z1167,Z1167⟩,⟨Z2044,Z6428,Z2044,Z2044⟩,Z2840⟩,⟨⟨Z406,(R Z4352 u22 22),Z406,Z406⟩,⟨Z1318,Z5399,Z1318,Z1318⟩,⟨(R u107 Z2236 107),Z7142,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u107 Z3044 107)⟩,⟨⟨Z776,Z4706,Z776,Z776⟩,⟨Z1514,Z5526,Z1514,Z1514⟩,⟨(R Z2486 u80 80),(R Z7512 u92 92),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3399⟩,⟨⟨Z1018,Z5011,Z1018,Z1018⟩,⟨Z1772,Z5689,Z1772,Z1772⟩,⟨(R u124 Z2662 124),(R Z7739 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3671⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4096,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1188,Z5297,Z1188,Z1188⟩,⟨Z2063,Z6758,Z2063,Z2063⟩,Z2858⟩,⟨⟨Z512,(R Z4426 u90 90),Z512,Z512⟩,⟨Z1369,(R (R Z5436 u22 22) u90 90),Z1369,Z1369⟩,⟨(R u107 Z2272 107),Z7206,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z906 u22 22),Z4938,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1585,Z5573,Z1585,Z1585⟩,⟨(R u113 Z2516 113),Z7540,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3500⟩,⟨⟨(R Z1064 u22 22),(R Z5056 u126 126),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1856,(R Z5745 u126 126),Z1856,Z1856⟩,⟨(R u113 Z2712 113),Z7792,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3760,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1076,Z5197,Z1076,Z1076⟩,⟨Z1873,Z5789,Z1873,Z1873⟩,⟨(R u113 Z2720 113),Z7834,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4116 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1193,Z5303,Z1193,Z1193⟩,⟨(R u8 Z2068 8),Z6794,(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2866⟩,⟨⟨(R u107 Z547 107),(R Z4446 u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1382,(R (R Z5442 u22 22) u90 90),Z1382,Z1382⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7242,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3169⟩,⟨⟨(R Z931 u90 90),Z4947,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1590,Z5580,Z1590,Z1590⟩,⟨(R u113 Z2521 113),Z7558,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3816,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1134,(R Z5218 u22 22),Z1134,Z1134⟩,⟨(R u109 Z1918 109),(R Z5833 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2785 u126 126)⟩,⟨⟨(R u8 Z308 8),Z4236,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u96 Z1238 96),(R (R Z5325 u22 22) u126 126),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6839 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2888⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4524,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1421,(R Z5463 u22 22),Z1421,Z1421⟩,⟨Z2329,Z7414,Z2329,Z2329⟩,Z3246⟩,⟨⟨Z982,(R Z4966 u90 90),Z982,Z982⟩,⟨Z1610,(R Z5624 u90 90),Z1610,Z1610⟩,⟨(R u113 Z2553 113),Z7659,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1155,(R Z5241 u90 90),Z1155,Z1155⟩,⟨(R u70 Z1988 70),Z6006,(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2823⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z4316 u22 22),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1306,(R Z5351 u90 90),Z1306,Z1306⟩,⟨(R u43 Z2217 43),Z7086,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R Z2972 u60 60)⟩,⟨⟨(R u78 Z716 78),(R Z4668 u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1497,(R Z5502 u22 22),Z1497,Z1497⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7455,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u124 (R u96 Z3308 96) 124)⟩,⟨⟨Z999,Z4991,Z999,Z999⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5655,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2614 113),Z7709,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3608⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3886,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1177,(R Z5266 u126 126),Z1177,Z1177⟩,⟨Z2051,Z6598,Z2051,Z2051⟩,Z2846⟩,⟨⟨(R u65 Z446 65),(R Z4366 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1323,(R Z5413 u126 126),Z1323,Z1323⟩,⟨(R u107 Z2241 107),Z7158,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4922 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u32 32),Z5536,(R (R (R Z1540 u14 14) u22 22) u32 32),(R (R (R Z1540 u14 14) u22 22) u32 32)⟩,⟨(R u49 Z2496 49),(R Z7527 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3462⟩,⟨⟨Z1027,Z5032,Z1027,Z1027⟩,⟨Z1782,(R Z5700 u126 126),Z1782,Z1782⟩,⟨(R u124 Z2671 124),Z7773,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1091,Z5204,Z1091,Z1091⟩,⟨Z1879,Z5807,Z1879,Z1879⟩,Z2736⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4194 u22 22),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1199,Z5309,Z1199,Z1199⟩,⟨Z2081,Z6800,Z2081,Z2081⟩,Z2870⟩,⟨⟨(R u107 Z556 107),(R Z4454 u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1397,(R Z5448 u22 22),Z1397,Z1397⟩,⟨(R u45 Z2310 45),(R Z7249 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3179⟩,⟨⟨Z936,(R Z4952 u22 22),Z936,Z936⟩,⟨(R Z1594 u32 32),(R Z5587 u90 90),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u49 Z2525 49),Z7599,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u70 Z1138 70),Z5223,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1944,Z5843,Z1944,Z1944⟩,Z2796⟩,⟨⟨Z340,Z4250,Z340,Z340⟩,⟨(R Z1250 u72 72),Z5329,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2176,Z6851,Z2176,Z2176⟩,Z2892⟩,⟨⟨(R u45 Z634 45),Z4540,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1437 u60 60),(R Z5476 u22 22),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2334 45),Z7438,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3263⟩,⟨⟨Z986,Z4971,Z986,Z986⟩,⟨Z1624,(R Z5632 u90 90),Z1624,Z1624⟩,⟨(R u113 Z2557 113),Z7677,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1160,Z5247,Z1160,Z1160⟩,⟨Z2006,Z6296,Z2006,Z2006⟩,Z2833⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z4326 u22 22),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1311,Z5368,Z1311,Z1311⟩,⟨(R u107 Z2228 107),Z7101,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2999⟩,⟨⟨Z750,Z4680,Z750,Z750⟩,⟨Z1504,(R Z5509 u90 90),Z1504,Z1504⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7459,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3320⟩,⟨⟨Z1003,(R Z5000 u126 126),Z1003,Z1003⟩,⟨Z1742,Z5662,Z1742,Z1742⟩,⟨Z2647,Z7722,Z2647,Z2647⟩,Z3633⟩⟩,⟨⟨⟨Z176,(R Z4064 u22 22),Z176,Z176⟩,⟨Z1181,Z5284,Z1181,Z1181⟩,⟨Z2055,Z6734,Z2055,Z2055⟩,Z2851⟩,⟨⟨Z483,Z4398,Z483,Z483⟩,⟨Z1327,(R Z5420 u22 22),Z1327,Z1327⟩,⟨(R u43 Z2246 43),Z7171,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u124 (R Z3103 u92 92) 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4926,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1547 96),Z5541,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u113 Z2508 113),Z7531,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3488⟩,⟨⟨(R Z1036 u92 92),(R Z5045 u126 126),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z1819 107),(R Z5707 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2677,Z7782,Z2677,Z2677⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u70 Z1124 70),(R (R Z5209 u22 22) u90 90),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1885,Z5818,Z1885,Z1885⟩,(R Z2757 u22 22)⟩,⟨⟨(R u65 Z239 65),(R Z4204 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1208,(R Z5315 u22 22),Z1208,Z1208⟩,⟨(R Z2097 u72 72),Z6810,(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2876⟩,⟨⟨Z565,(R Z4466 u90 90),Z565,Z565⟩,⟨Z1403,(R Z5453 u22 22),Z1403,Z1403⟩,⟨(R u109 Z2316 109),Z7257,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3184⟩,⟨⟨Z958,(R Z4957 u22 22),Z958,Z958⟩,⟨(R u96 Z1601 96),(R Z5593 u90 90),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u49 Z2529 49),Z7620,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1143,Z5230,Z1143,Z1143⟩,⟨Z1970,(R Z5855 u126 126),Z1970,Z1970⟩,Z2809⟩,⟨⟨Z344,(R Z4262 u90 90),Z344,Z344⟩,⟨Z1276,(R Z5340 u90 90),Z1276,Z1276⟩,⟨Z2201,Z6862,Z2201,Z2201⟩,(R u113 Z2924 113)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4608,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1468,(R Z5489 u22 22),Z1468,Z1468⟩,⟨(R u109 Z2357 109),(R Z7444 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3272⟩,⟨⟨Z991,(R Z4977 u126 126),Z991,Z991⟩,⟨(R u96 Z1666 96),(R (R Z5641 u90 90) u126 126),(R u96 Z1666 96),(R u96 Z1666 96)⟩,⟨(R u49 Z2579 49),(R Z7694 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1164,Z5253,Z1164,Z1164⟩,⟨Z2021,(R Z6364 u92 92),Z2021,Z2021⟩,Z2837⟩,⟨⟨(R u8 Z372 8),(R Z4338 u22 22),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1315,Z5392,Z1315,Z1315⟩,⟨(R u107 Z2233 107),(R Z7134 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R Z773 u80 80),Z4696,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1509,(R (R Z5519 u90 90) u126 126),Z1509,Z1509⟩,⟨Z2456,Z7492,Z2456,Z2456⟩,Z3328⟩,⟨⟨Z1008,Z5007,Z1008,Z1008⟩,⟨Z1768,Z5683,Z1768,Z1768⟩,⟨(R Z2653 u60 60),(R Z7736 u92 92),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3641⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4080,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1185,(R Z5290 u126 126),Z1185,Z1185⟩,⟨(R u8 Z2059 8),Z6740,(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2855⟩,⟨⟨(R u78 Z498 78),Z4420,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1362,(R (R Z5431 u22 22) u90 90),Z1362,Z1362⟩,⟨(R u107 Z2269 107),Z7196,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u45 Z3115 45)⟩,⟨⟨Z898,(R Z4935 u126 126),Z898,Z898⟩,⟨Z1572,Z5568,Z1572,Z1572⟩,⟨(R u113 Z2512 113),Z7536,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3495⟩,⟨⟨(R Z1041 u92 92),Z5050,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1849,Z5738,Z1849,Z1849⟩,⟨(R u49 Z2694 49),Z7787,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1128,(R Z5214 u22 22),Z1128,Z1128⟩,⟨Z1889,Z5827,Z1889,Z1889⟩,(R Z2781 u126 126)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4224,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u96 Z1229 96),(R Z5320 u22 22),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6823,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2881⟩,⟨⟨Z589,Z4498,Z589,Z589⟩,⟨(R Z1410 u92 92),(R Z5458 u22 22),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2325 109),(R Z7401 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3234⟩,⟨⟨Z967,(R Z4961 u22 22),Z967,Z967⟩,⟨(R u96 Z1605 96),(R (R Z5606 u90 90) u126 126),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2549 113),Z7637,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1151,(R Z5235 u90 90),Z1151,Z1151⟩,⟨(R u70 Z1982 70),(R Z5864 u126 126),(R u70 Z1982 70),(R u70 Z1982 70)⟩,Z2818⟩,⟨⟨(R Z349 u72 72),Z4296,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1301 u90 90),(R Z5346 u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2206,Z6871,Z2206,Z2206⟩,Z2946⟩,⟨⟨(R u78 Z703 78),Z4636,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1487,(R (R Z5497 u22 22) u126 126),Z1487,Z1487⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7450 u92 92),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u124 (R u96 Z3297 96) 124)⟩,⟨⟨Z995,(R Z4986 u90 90),Z995,Z995⟩,⟨(R u96 (R Z1675 u80 80) 96),(R Z5646 u90 90),(R u96 (R Z1675 u80 80) 96),(R u96 (R Z1675 u80 80) 96)⟩,⟨(R u113 Z2602 113),Z7701,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1172,Z5260,Z1172,Z1172⟩,⟨Z2046,(R Z6454 u92 92),Z2046,Z2046⟩,Z2841⟩,⟨⟨(R u1 Z414 1),(R Z4354 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1319,Z5403,Z1319,Z1319⟩,⟨(R u107 Z2237 107),Z7144,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4708,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1515,Z5527,Z1515,Z1515⟩,⟨(R u49 Z2490 49),Z7513,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3417⟩,⟨⟨Z1019,Z5024,Z1019,Z1019⟩,⟨Z1778,(R Z5691 u126 126),Z1778,Z1778⟩,⟨(R u124 Z2663 124),(R Z7740 u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3672⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4100,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1189,Z5298,Z1189,Z1189⟩,⟨(R u8 Z2064 8),(R Z6783 u92 92),(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2859⟩,⟨⟨(R u43 Z522 43),(R Z4434 u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1371,(R (R Z5437 u22 22) u90 90),Z1371,Z1371⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7228 u92 92),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u109 Z3147 109)⟩,⟨⟨Z907,(R Z4939 u90 90),Z907,Z907⟩,⟨Z1586,(R Z5575 u126 126),Z1586,Z1586⟩,⟨(R u113 Z2517 113),Z7545,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3501⟩,⟨⟨(R Z1065 u22 22),(R Z5193 u22 22),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1862,Z5746,Z1862,Z1862⟩,⟨(R u113 Z2713 113),Z7793,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23752 ok23752)
