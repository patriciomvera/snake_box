import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s12443 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 12249124504285802504260) (lf 3506497) (lf 1080980466318344232)) (node (lf 12282175639) (lf 6510288969) (lf 15033983072) (lf 6789167505832317108232)) (node (lf 1053937981793255562) (lf 15503777959) (lf 13422362664) (lf 8781505959779352690736)) (node (lf 136901614297241) (lf 141303956283625) (lf 14228095060) (lf 136901614297241))) (node (node (lf 1122437) (lf 53331750412365) (lf 3473749) (lf 900815587818078254)) (node (lf 118759605084296) (lf 778267) (lf 900827140072210486) (lf 7010564466812788293646)) (node (lf 91276186993368266130636814) (lf 7181262891) (lf 16643981356) (lf 91276186993368266130636814)) (node (lf 34638576082975) (lf 17249034479) (lf 1116976278525018136) (lf 34638576082975))) (node (node (lf 900803497552822404) (lf 132506252353737) (lf 3457393) (lf 1080976068271767616)) (node (lf 352291) (lf 1843297) (lf 136352529088632) (lf 9002803831672416895012)) (node (lf 1450158) (lf 16175194347) (lf 123157516910646) (lf 1450158)) (node (lf 97926681115941660810297348) (lf 70926621089857) (lf 1116979577059868702) (lf 97926681115941660810297348))) (node (node (lf 96217938911367) (lf 974919) (lf 3539325) (lf 950356289807319082)) (node (lf 31338833174565) (lf 1597603) (lf 10603560990) (lf 9002803834970951778346)) (node (lf 30239992635415) (lf 13724936101522781798484) (lf 16107044928) (lf 30239992635415)) (node (lf 110514274869385) (lf 3359007) (lf 9150666011339979096094) (lf 110514274869385)))) (node (node (node (lf 1597573) (lf 14027432133) (lf 3342661) (lf 1008906378532012076)) (node (lf 1253401) (lf 8120901657) (lf 1597564) (lf 9445525674049088651272)) (node (lf 59926672416805) (lf 66528037642281) (lf 16107044904) (lf 9445795912016963928112)) (node (lf 11584834533905444192282) (lf 9445854497302006923448) (lf 136355548954736) (lf 11584834533905444192282))) (node (node (lf 1613957) (lf 62128917192783) (lf 3490135) (lf 1080959575597252654)) (node (lf 86441664369572064459407374) (lf 104576584825608356753915930) (lf 1080973874818842696) (lf 801737494051029012)) (node (lf 7010555477762724118670) (lf 16040943819) (lf 11677466670) (lf 7010555477762724118670)) (node (lf 12819226783) (lf 140754267586798) (lf 918817891968090136) (lf 12819226783))) (node (node (lf 1138699) (lf 1745107) (lf 3408249) (lf 1117024657037197376)) (node (lf 1400995) (lf 17181712600) (lf 100065759117336) (lf 7010555472807673069606)) (node (lf 1466419) (lf 16040911023) (lf 524346) (lf 1466419)) (node (lf 7822338331541218279556) (lf 17249018081) (lf 918821190502809630) (lf 7822338331541218279556))) (node (node (lf 3422724115) (lf 2023641) (lf 10201096216) (lf 1044951123838697520)) (node (lf 57727649128487) (lf 7315693605) (lf 10603724830) (lf 6789203556619568693296)) (node (lf 9076626847213796245654) (lf 1117027414004498644) (lf 123158724870216) (lf 9076626847213796245654)) (node (lf 128107132035209) (lf 3162411) (lf 100059450884136) (lf 128107132035209)))) (node (node (node (lf 1204363) (lf 61028331806791) (lf 3391821) (lf 1117002666804314156)) (node (lf 3825410057) (lf 14564368537) (lf 900827138058944536) (lf 6494001589552452780046)) (node (lf 61027123601455) (lf 136905372803303) (lf 12214255660) (lf 9445777908613570691140)) (node (lf 1564735) (lf 2056427) (lf 711652308303462424) (lf 1564735))) (node (node (lf 11208302727) (lf 62128917192777) (lf 3318163) (lf 1008906378532094006)) (node (lf 104464276177038) (lf 6510321741) (lf 1008922877850550356) (lf 1062946276330831892)) (node (lf 26941189365801) (lf 1941613) (lf 136351119769646) (lf 26941189365801)) (node (lf 565315) (lf 2105473) (lf 8855392002071987912728) (lf 565315))) (node (node (lf 1663115) (lf 102762974726248130400632900) (lf 3539321) (lf 8265096218100487585864)) (node (lf 30239724216359) (lf 1925349) (lf 112160387203096) (lf 9002803832771928522790)) (node (lf 1466533) (lf 62129722695761) (lf 16107044922) (lf 1466533)) (node (lf 5302198343) (lf 3285391) (lf 783713200473751582) (lf 5302198343))) (node (node (lf 1243039678052057092) (lf 1630359) (lf 1597484) (lf 765686706262409224)) (node (lf 57728185999397) (lf 15638241445) (lf 116558836432926) (lf 8707664940288851722288)) (node (lf 35737953558553) (lf 2040055) (lf 131955086458956) (lf 35737953558553)) (node (lf 5302231115) (lf 3359031) (lf 4295442472) (lf 5302231115)))) (node (node (node (lf 1089541) (lf 1071971074416656582) (lf 3408207) (lf 819750793585803310)) (node (lf 118757524684936) (lf 16711885001) (lf 1116999920173121560) (lf 7010555459613533536270)) (node (lf 34637770743823) (lf 1117024664621465800) (lf 13690830892) (lf 9445831973799331790956)) (node (lf 35738356211759) (lf 14020102025499227553884) (lf 819738698689380376) (lf 35738356211759))) (node (node (lf 13356032135) (lf 123709085573321) (lf 3260771) (lf 131948912050234)) (node (lf 6510092313) (lf 8389369933) (lf 1117015865977405536) (lf 8560036937906308562980)) (node (lf 35737416605737) (lf 68726792233005) (lf 109963377180726) (lf 35737416605737)) (node (lf 1663171) (lf 70926889525345) (lf 900806791724859422) (lf 1663171))) (node (node (lf 1679493) (lf 134154915848402) (lf 3416479) (lf 1117024657305698416)) (node (lf 1035927981531652258) (lf 1892547) (lf 131951596797976) (lf 7010555475006696325162)) (node (lf 2007205) (lf 7852679219) (lf 13690830912) (lf 2007205)) (node (lf 57729796874311) (lf 3277077) (lf 1008893184392511518) (lf 57729796874311))) (node (node (lf 3691175943) (lf 6510288981) (lf 1597504) (lf 8560027915313891016712)) (node (lf 90068884478223274941366282) (lf 7047274567) (lf 10604216350) (lf 8781478938181588418608)) (node (lf 66524816023593) (lf 113643749955258445950943288) (lf 13825441870) (lf 66524816023593)) (node (lf 59928551710789) (lf 3375425) (lf 136347495432232) (lf 59928551710789))))) (node (node (node (node (lf 1106053) (lf 14027432139) (lf 3522881) (lf 1117024657037197352)) (node (lf 10671546515) (lf 8120967257) (lf 16107462768) (lf 9445498652451324379144)) (node (lf 26941055131685) (lf 9076870068535266164902) (lf 13690830888) (lf 8707746005082144538672)) (node (lf 16711622809) (lf 9445854497302812360920) (lf 131956428636256) (lf 16711622809))) (node (node (lf 11074084997) (lf 62127843434573) (lf 3490133) (lf 918829986595995694)) (node (lf 3959676955) (lf 679963) (lf 13087244352) (lf 792724797103849492)) (node (lf 91277957943850287122169870) (lf 16846266603) (lf 1015852) (lf 91277957943850287122169870)) (node (lf 105015642808479) (lf 17249034431) (lf 83571205570584) (lf 105015642808479))) (node (node (lf 109960357789828) (lf 1080978823360118984) (lf 3482023) (lf 112158508154944)) (node (lf 417827) (lf 106390194929471084095537232) (lf 86871619387416) (lf 9003074047650059616292)) (node (lf 16107577518) (lf 16175194319) (lf 131953610063926) (lf 16107577518)) (node (lf 97926681115943859833552900) (lf 70926620958785) (lf 86869740421150) (lf 97926681115943859833552900))) (node (node (lf 113811198828687) (lf 103367511432038938879508502) (lf 3383707) (lf 950357389721616432)) (node (lf 22542605918217) (lf 8929278100447367282850) (lf 95668115193886) (lf 9445525692740786323498)) (node (lf 93696104730989123407855638) (lf 16712114419) (lf 16643981376) (lf 93696104730989123407855638)) (node (lf 114912455614601) (lf 3244321) (lf 136347495268392) (lf 114912455614601)))) (node (node (node (lf 1138823) (lf 15906513101) (lf 3293511) (lf 1116992771199516716)) (node (lf 1677893641) (lf 15101272277) (lf 89620398571544) (lf 8707691939896383438856)) (node (lf 1351139265060642858) (lf 62129453998121) (lf 16643981352) (lf 8781505960878864318514)) (node (lf 11585104751532957909034) (lf 2056315) (lf 16107143280) (lf 11585104751532957909034))) (node (node (lf 1105927) (lf 53331750395977) (lf 3359067) (lf 100059853570102)) (node (lf 10671538318) (lf 2056395) (lf 1117002671837872200) (lf 855780690384781332)) (node (lf 8781505959783715651750) (lf 16040943787) (lf 112161863598126) (lf 8781505959783715651750)) (node (lf 105015575691422) (lf 140754267586750) (lf 1008889885857677336) (lf 105015575691422))) (node (node (lf 2885804043) (lf 1728707) (lf 3424633) (lf 131949717749824)) (node (lf 1466531) (lf 17181712592) (lf 10201022488) (lf 7231916401692590342182)) (node (lf 11289920813158002606098) (lf 16040714415) (lf 13690830906) (lf 11289920813158002606098)) (node (lf 8412634141899923931268) (lf 17248952545) (lf 954849988058644510) (lf 8412634141899923931268))) (node (node (lf 1243006692703223812) (lf 1777815) (lf 13087473688) (lf 1062965522348212272)) (node (lf 57727112241161) (lf 7852564549) (lf 109961766567966) (lf 7010564485504485965872)) (node (lf 9076653869361651826838) (lf 8121147507) (lf 13422788680) (lf 9076653869361651826838)) (node (lf 8560262142083443769540) (lf 3457325) (lf 100059853537320) (lf 8560262142083443769540)))) (node (node (node (lf 1335435) (lf 61028197523471) (lf 3440973) (lf 1117004865827602476)) (node (lf 84628054252196339615170568) (lf 15101272265) (lf 1008913529116033048) (lf 6494019603950962294798)) (node (lf 61026184060943) (lf 136905372803301) (lf 475180) (lf 9445777915210640457808)) (node (lf 35738356244535) (lf 114852675792889672658419804) (lf 8855148807692109463576) (lf 35738356244535))) (node (node (lf 13355786375) (lf 114912858317001) (lf 3408225) (lf 9150485880549023481910)) (node (lf 4362330137) (lf 8389402717) (lf 1080980471888609364) (lf 1062950674377408532)) (node (lf 35737416622125) (lf 68727060930637) (lf 11677958190) (lf 35737416622125)) (node (lf 581699) (lf 70926889590897) (lf 9150666008041444212760) (lf 581699))) (node (node (lf 11476787339) (lf 102762974726248130400632852) (lf 3187075) (lf 1117002667073142856)) (node (lf 30239724199943) (lf 1990885) (lf 113259898847256) (lf 9445795906519405789222)) (node (lf 2007219) (lf 111225898279995991998988336) (lf 16643981370) (lf 2007219)) (node (lf 98531217785703672605851654) (lf 3318163) (lf 783713200876404766) (lf 98531217785703672605851654))) (node (node (lf 1237015) (lf 2023575) (lf 13087719478) (lf 1062924286098046984)) (node (lf 57727112224777) (lf 16443613413) (lf 123155906297886) (lf 8781451916583824146480)) (node (lf 66524816023607) (lf 2023607) (lf 136353133035596) (lf 66524816023607)) (node (lf 13893214411) (lf 3359035) (lf 113254932676648) (lf 13893214411)))) (node (node (node (lf 2483200005) (lf 1071970524325265550) (lf 3375445) (lf 819750793988456494)) (node (lf 118759605084310) (lf 14564270233) (lf 900827138461597726) (lf 8560081961807954444302)) (node (lf 61027123585067) (lf 1117024664621449416) (lf 14227767340) (lf 61027123585067)) (node (lf 35738356211743) (lf 14020088513050675347548) (lf 918817891967926296) (lf 35738356211743))) (node (node (lf 1122313) (lf 132506252353743) (lf 3309929) (lf 1117002666804314170)) (node (lf 158333969612824) (lf 794719) (lf 123158389555296) (lf 9002776810074652622884)) (node (lf 62125695672361) (lf 131957302051044) (lf 112162400469046) (lf 62125695672361)) (node (lf 1613893) (lf 70926889525313) (lf 918821190502776862) (lf 1613893))) (node (node (lf 13691338884) (lf 134154714497220) (lf 3441021) (lf 950356287928270862)) (node (lf 1035923583015338118) (lf 1990891) (lf 136349643374616) (lf 7231916403891613597738)) (node (lf 134152768077988) (lf 2007157) (lf 13825065024) (lf 134152768077988)) (node (lf 57729259986953) (lf 3293461) (lf 1008893184392560670) (lf 57729259986953))) (node (node (lf 10268893331) (lf 5973385289) (lf 13691805772) (lf 6494001586253917896712)) (node (lf 95668988559498) (lf 15638257831) (lf 360488) (lf 7231979457584931782704)) (node (lf 66524816023577) (lf 113643749955258445950812216) (lf 123159530176596) (lf 66524816023577)) (node (lf 100344827939109294114947140) (lf 3408193) (lf 8322023464) (lf 100344827939109294114947140))))) (node (node (node (node (lf 1138821) (lf 13758980293) (lf 3547567) (lf 131949717749800)) (node (lf 10671546503) (lf 6510288921) (lf 16107724912) (lf 7010555456314998652936)) (node (lf 59926672416811) (lf 1908841) (lf 14227767336) (lf 8707908134668730171440)) (node (lf 136351858475160) (lf 9445854497302812229816) (lf 136354475212896) (lf 136351858475160))) (node (node (lf 13221568645) (lf 53331750412361) (lf 3359063) (lf 954858784151830574)) (node (lf 1302559) (lf 1007691) (lf 954873085252239432) (lf 792726996127137812)) (node (lf 105015105904783) (lf 15906726091) (lf 100067235512366) (lf 105015105904783)) (node (lf 12819292335) (lf 17248936127) (lf 8264961083723387158552) (lf 12819292335))) (node (node (lf 109961364447366) (lf 1080987069898670280) (lf 3309941) (lf 1008922871206674496)) (node (lf 1351843) (lf 140752589619408) (lf 10200907800) (lf 9445795905419894161444)) (node (lf 16107577518) (lf 16175194287) (lf 136351656640566) (lf 16107577518)) (node (lf 117111747322053) (lf 70926084087873) (lf 783713199668428830) (lf 117111747322053))) (node (node (lf 927828394254614662) (lf 1777875) (lf 10200834072) (lf 950363986791481392)) (node (lf 57727112241189) (lf 1876069) (lf 100066161770526) (lf 8781451913285289263146)) (node (lf 93696104730989123407757334) (lf 16712114405) (lf 1015872) (lf 93696104730989123407757334)) (node (lf 114912455598217) (lf 3178789) (lf 95661806960680) (lf 114912455598217)))) (node (node (node (lf 1335431) (lf 15906480325) (lf 3424585) (lf 123151745237036)) (node (lf 3825410069) (lf 14564368585) (lf 107212584615960) (lf 9003074032256896827400)) (node (lf 1433647) (lf 66527500509225) (lf 1015848) (lf 9445777902016500924472)) (node (lf 11585104751532957909018) (lf 8389615675) (lf 16644014200) (lf 11585104751532957909018))) (node (node (lf 2617368583) (lf 62127843418185) (lf 3391835) (lf 1080963973643714614)) (node (lf 12751986838) (lf 16778936522) (lf 109964250021960) (lf 882802288551657492)) (node (lf 8781442908838841073806) (lf 16846250155) (lf 116559910174766) (lf 8781442908838841073806)) (node (lf 4362592313) (lf 140753999085758) (lf 1116976278525181976) (lf 4362592313))) (node (node (lf 1171595) (lf 1744981) (lf 3449251) (lf 8855355999663247949896)) (node (lf 10773348923200854310916) (lf 106994141370981130044981282) (lf 10201071640) (lf 8560081975002093977638)) (node (lf 1089971177395601554) (lf 1974385) (lf 14227767354) (lf 1089971177395601554)) (node (lf 8412670170696942895236) (lf 141303889133792) (lf 1008893184392396830) (lf 8412670170696942895236))) (node (node (lf 10182981044251920580612) (lf 1728663) (lf 13087522846) (lf 1098994319367241776)) (node (lf 26940786647049) (lf 15906709733) (lf 112160789856286) (lf 7231925414389403238448)) (node (lf 1515577) (lf 8121147495) (lf 116561923440716) (lf 1515577)) (node (lf 8560262138234951729288) (lf 3359023) (lf 1008906378532012072) (lf 8560262138234951729288)))) (node (node (node (lf 1597579) (lf 100948774286038799349235726) (lf 3457357) (lf 1008922871206674476)) (node (lf 101715094462601) (lf 16711950553) (lf 1080953530968047640) (lf 6567833601843698991118)) (node (lf 34637770743847) (lf 136905372803273) (lf 524332) (lf 9445795929609149972560)) (node (lf 35738356244527) (lf 14020102025499227619436) (lf 783709901133512728) (lf 35738356244527))) (node (node (lf 11208351879) (lf 123709085573325) (lf 3490145) (lf 116553870213178)) (node (lf 6509813785) (lf 6241820749) (lf 116561319788628) (lf 1153049056546455572)) (node (lf 35737416622121) (lf 68727060930605) (lf 12214288438) (lf 35737416622121)) (node (lf 1614019) (lf 70926889590881) (lf 819741997224230942) (lf 1614019))) (node (node (lf 13624500363) (lf 1098997070630109380) (lf 3375485) (lf 9150666036628746534988)) (node (lf 127005338427527) (lf 1876163) (lf 116558433779736) (lf 6567833617236861780010)) (node (lf 1515685) (lf 111225898279994892218925104) (lf 1015866) (lf 1515685)) (node (lf 13893181639) (lf 3178773) (lf 8264925058224903012382) (lf 13893181639))) (node (node (lf 3691192343) (lf 1108004269683425430) (lf 1597498) (lf 6125057697579801018376)) (node (lf 57727649128457) (lf 15906676933) (lf 131951999451166) (lf 7010591507102250238000)) (node (lf 66524279136297) (lf 2039929) (lf 13691224140) (lf 66524279136297)) (node (lf 8634004080183119200394) (lf 3522875) (lf 116553870213160) (lf 8634004080183119200394)))) (node (node (node (lf 4630683653) (lf 1712209) (lf 3391829) (lf 95661807058990)) (node (lf 972878684850667656) (lf 16711884953) (lf 116561319460908) (lf 8707655914397899292686)) (node (lf 61026049810447) (lf 7315742763) (lf 15033172012) (lf 61026049810447)) (node (lf 35738356146207) (lf 14020102025498824900700) (lf 954846689523761176) (lf 35738356146207))) (node (node (lf 40134926082057) (lf 123709085556937) (lf 3285391) (lf 1117002666804314176)) (node (lf 303139) (lf 778319) (lf 1117024662070427760) (lf 7010555471708161441828)) (node (lf 62126769446957) (lf 131957302051020) (lf 113261912113206) (lf 62126769446957)) (node (lf 46734412161093) (lf 70926889394241) (lf 1008893184392364062) (lf 46734412161093))) (node (node (lf 1171471) (lf 974937) (lf 3473789) (lf 116010288283668)) (node (lf 1035927981061849222) (lf 1925315) (lf 10201563160) (lf 8560081977201117233194)) (node (lf 1499191) (lf 68727597867093) (lf 14227767360) (lf 1499191)) (node (lf 99135754527527676485877828) (lf 3326229) (lf 8855337962174994251806) (lf 99135754527527676485877828))) (node (node (lf 10671562903) (lf 8120901717) (lf 13826023502) (lf 8560036922513145774088)) (node (lf 128654538793122) (lf 16040911015) (lf 12214255656) (lf 8560145030894435418160)) (node (lf 66524279021593) (lf 113643749955258445145505848) (lf 131955623329876) (lf 66524279021593)) (node (lf 12249052440094493458500) (lf 3440961) (lf 918844280247222312) (lf 12249052440094493458500))))) (node (node (node (node (lf 1335429) (lf 130306155323589) (lf 3260741) (lf 1008901980485435436)) (node (lf 12282224791) (lf 8120901705) (lf 16644595832) (lf 8560081958509419560968)) (node (lf 59926403964965) (lf 66528037642313) (lf 15033172008) (lf 9003074054247129382960)) (node (lf 34638576115755) (lf 9187586568371679461560) (lf 15033401440) (lf 34638576115755))) (node (node (lf 1351813) (lf 62127843434569) (lf 3424599) (lf 1008901980485582894)) (node (lf 4228112399) (lf 1007643) (lf 1008916280780783688) (lf 828755793682972692)) (node (lf 105015105872015) (lf 16846282987) (lf 11677417518) (lf 105015105872015)) (node (lf 12819292319) (lf 16846282943) (lf 1080947480969297944) (lf 12819292319))) (node (node (lf 109961364447364) (lf 696403) (lf 3252619) (lf 1080980466318344256)) (node (lf 1368227) (lf 15101264080) (lf 95667712540696) (lf 6494019617145101828134)) (node (lf 1966257) (lf 16040943791) (lf 12214829110) (lf 1966257)) (node (lf 117111747289221) (lf 17249018097) (lf 86865311268894) (lf 117111747289221))) (node (node (lf 927837190347636870) (lf 1777863) (lf 10939990040) (lf 950367285326413872)) (node (lf 26940786663433) (lf 7047258149) (lf 10603675678) (lf 9003074050948594499626)) (node (lf 9076653869361651925142) (lf 16712114389) (lf 116561655005256) (lf 9076653869361651925142)) (node (lf 128106595131529) (lf 3260709) (lf 1008901980485435432) (lf 128106595131529)))) (node (node (node (lf 1597575) (lf 1062963875027697860) (lf 3457353) (lf 1080973869248479276)) (node (lf 31337759285257) (lf 16711885013) (lf 89620398735384) (lf 6493992582353198022670)) (node (lf 34637904994347) (lf 108807456308923179341512744) (lf 11677319212) (lf 9445795916415010439224)) (node (lf 11585104751532957843482) (lf 2056435) (lf 711652306961285144) (lf 11585104751532957843482))) (node (node (lf 9597689991) (lf 62128917192781) (lf 3490139) (lf 954863182198341686)) (node (lf 12751986830) (lf 6510321749) (lf 1117004870861127756) (lf 1044931877552914452)) (node (lf 8781505959783715651726) (lf 15772246187) (lf 123156980039726) (lf 8781505959783715651726)) (node (lf 11806492703664705568816) (lf 137455464202430) (lf 7822320290746845429784) (lf 11806492703664705568816))) (node (node (lf 1400971) (lf 64327135043605) (lf 3506553) (lf 9150503904843137646664)) (node (lf 125355399856260) (lf 1892581) (lf 109961363914776) (lf 8781442903887011250214)) (node (lf 1515699) (lf 62129856946281) (lf 15033172026) (lf 1515699)) (node (lf 1630279) (lf 3162371) (lf 6715398556030482104350) (lf 1630279))) (node (node (lf 10182981044251920580612) (lf 2023623) (lf 1335340) (lf 1153037514895786032)) (node (lf 57727649128485) (lf 15638241477) (lf 113260301500446) (lf 8560090987698906873904)) (node (lf 35737953558569) (lf 8121147447) (lf 123158993305676) (lf 35737953558569)) (node (lf 1663051) (lf 3277107) (lf 100063880069160) (lf 1663051)))) (node (node (node (lf 7158066364012550996100) (lf 131405666967755) (lf 3490125) (lf 1117024657037197356)) (node (lf 101165338640520) (lf 15101272217) (lf 1080971123154092056) (lf 6789194530728616263694)) (node (lf 25841409253391) (lf 9150666052579048063176) (lf 13422362668) (lf 9445831971600308535400)) (node (lf 35738356244511) (lf 14020102025499227619420) (lf 783709901133545496) (lf 35738356244511))) (node (node (lf 11208417415) (lf 132505178595533) (lf 3514795) (lf 123151745286202)) (node (lf 6510092319) (lf 8389369941) (lf 1080987068958376032) (lf 6494001601647080685604)) (node (lf 62126769446959) (lf 62129722466349) (lf 12214337590) (lf 62126769446959)) (node (lf 1630403) (lf 70926889590849) (lf 86865311236126) (lf 1630403))) (node (node (lf 1679499) (lf 118761551708356) (lf 3391869) (lf 1117009264142909524)) (node (lf 819750800901554310) (lf 1990887) (lf 123155503644696) (lf 6789194546121779052586)) (node (lf 2007225) (lf 9445818464107210014928) (lf 13422362688) (lf 2007225)) (node (lf 1646665) (lf 3227925) (lf 819741997492781086) (lf 1646665))) (node (node (lf 3691241495) (lf 1777753) (lf 1335360) (lf 6493992579054663139336)) (node (lf 32438747504683) (lf 16443547845) (lf 136350046027806) (lf 8707691961886615994416)) (node (lf 66524279136281) (lf 113643749955258445950943320) (lf 116562057658446) (lf 66524279136281)) (node (lf 1679437) (lf 3350935) (lf 123151745286184) (lf 1679437)))) (node (node (node (lf 4630814725) (lf 44535523156041) (lf 3424597) (lf 1008901980485533742)) (node (lf 972878684850667656) (lf 1007709) (lf 136352529055788) (lf 8781442890692871716878)) (node (lf 34637770711055) (lf 7449960491) (lf 16107044908) (lf 34637770711055)) (node (lf 34638576148511) (lf 17249034487) (lf 1008889885857513496) (lf 34638576148511))) (node (node (lf 110511187370119) (lf 132506252353741) (lf 3441009) (lf 1008918473160097856)) (node (lf 319523) (lf 778271) (lf 131954482577520) (lf 8560081973902582349860)) (node (lf 62126769446953) (lf 131957302001868) (lf 116560447045686) (lf 62126769446953)) (node (lf 55531042054213) (lf 70926621089889) (lf 1080950779504033822) (lf 55531042054213))) (node (node (lf 96217938911371) (lf 729111) (lf 3506557) (lf 950356289404665892)) (node (lf 26940786663461) (lf 1990851) (lf 10603528222) (lf 8707655929791062081578)) (node (lf 34638307680295) (lf 66528306045013) (lf 15033172032) (lf 34638307680295)) (node (lf 99135754527527676485877768) (lf 3424537) (lf 9150485867354883948574) (lf 99135754527527676485877768))) (node (node (lf 10268893319) (lf 5973385241) (lf 15033720928) (lf 6494019600652427411464)) (node (lf 128654337392778) (lf 16577781927) (lf 524328) (lf 8707718983484380266544)) (node (lf 12416639129) (lf 113643749955257345633878072) (lf 136353669906516) (lf 12416639129)) (node (lf 12249124504285802504266) (lf 3473729) (lf 1080976068271767592) (lf 12249124504285802504266))))))
set_option maxRecDepth 524288 in
private def p12443 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa2c0fa449986ba1c5a223c1b507390c3e1ae818a81db1264183849081c70c3c25b40df81ca038c06f86b901da19f2206c1b5036e0a6c0f6439d852207d2071c0e50d0e1afc07186cc872b0b8c1ca83b9078a128a1cac48105c5077e11381df081a0d52153c2790585062e15b844704a506260c582a703110a7e1ca829f07390bc62fc85f506ba17ea011c2f10046033a253c1e90085035616c80d5002d10ee17d80dc85df0bec01880dc806b00d406b41e78062035a0e6c11900960302012c1e705de00940e6441584f6105207ac281044a0b0a077c28105660b0a075c287060e0a92072c0e501de03a407a867481cb03ac07980e50cf503ae0758676865713ec30785c10c2d0c3e25c8307094d041635d86c3020a1b0217cc32b01f903ae07586b685630a2c16441d385620b0a0d9c1b305f2074c21d830e86030a341804085815a020c1358085015e07d40268029002d1d4e02680668ea309ac13881ec8107020c056474f86f6115c1ce4431810a10c22d7c27d050e16ba205c40b06f91d361c6833307311d2e03180ae882b0ad40de841485530aa422f474986720e623a3c313058508ee11d82ca8e8b08fc165473f86ba0dea39ec00500811cee0dc82ac8e6305f4184837e889f11541c9441584a2105410041fd856a07f420a825088130e34204440b8816113a1fac3f508c11c7e03f8042843300a40fa41d583aa0862152c4290e7e0772030c333054a07ea02fc05f00c2005a367c31f015606a40334679861a1cf2188c29d03060dc418845df86e20ea221ac73f085210d2231c07d0155027e03e809e88b306ec0f6445380fe1d12226c183012d081612482ad03ea00a41028438889700a40a64447870a0e4a221c411040110f60ff82a5854a0e4a21cc71b00b510de0bb873a886b0d741838434882b10542104215842a02aa218c083002d10be17b814c885b07cc10c421580ba08521dfc3bf0e3d07760ee837684c300041ea41dd84c20772215c1d503d5101601281f484df0bcc17a838304de07aa188c3c70621045e159873081cf04e436740bf817e045a06fc0e701bd052e05e85de81f3030c0a540c1818203e20e1c1b10385085615e821484a7091c1294251848e0942161c2bb058502a615f80a887eb10141fa42a9886e0aa2205c43708150f5e22383d6882b110c20a43eb88860faa131c44d04c510a6226844a884f1164213441188b21042204c46308510fce23183f287db118c1f643f787ee10220e9c43103a50f6621e83d88003114c00042cd88720b32154c42f055110a621582a8884f10b41544263884e098a205c42904c5074e20581d287cf0aec33c431f80fa02b20c0c18107cd096e060831e839b06d40e640dd818e037207dc0c901f5036e06380da81b3031c06c40d7818e035a12bc24904b507d61248256839706e40fa41c9836a07220a6c1b503950406064810081fb032407e40cb8196053211ec2930479028614980a08e8b005c3a1c07b01310d9e14982c8851f0ec414a4241852609041634259851e09241b38258887f09cc04d440d887e103220bc45f071310dc20b43858846117a188c38507120d8c188423d847a0b1a398c283076a1cc23a0c17506de0dea398c731072d1cbe0bf872e86530ca40d7473f889a103239ec1750e770dbc1be460f86120c3430741df83a2077a39cc355089610fe226843e8e6f09c404c4423886e108a39ac29705911b3e09f851e8d2305941f883f884bf097c12e81648603092418044418886110208ec6c70d22047436746c98d0a1b2407186bc82cf05fc0b3473186f6115e39884568e6711141fd4345868a0f32391c2490e451cc622c8448886b10d41bb472f81021cb6148809a8e57091c1ae82528e530a5c393c08102fe026a0d3c087034e02b22f0c2490bc11c9612381bd04a10fc623183f0884b118c21282628e470a4412c42c584820a4c1624403880a100a390c2870e3f0c1c1be4679850208c416146118e36005a14ac295059110d613081de87bf11341ef4343868608621d6c24904b10d26176833a84ab092412a4313886e10d2023c1a9068a0eb2022c0450006011a188c31306210d1e1a3834905c518161c683968c070a7404d43e7853a0f9a300c299062a0e222f1c29507920b22222c45908ad107e226841e87df01f404d43418e3e115a188c37106220b8c1c8834107510f9e040809a82cf02041b981668603071412b42ff86020bfc13a433f818e0c0419f40ff8192013c07f43db86e209d218fc31f023a012c07c41178096045c07c43d387b210f41f340cd817a03321e7c205055907060d8824f03810d861468274867f00e406e4001879e0002192c04f067e03fc19682ac80e30d8403883d308890c8e191832505590f461e883ee819f031406743d387a60f6a1f4c45307d1178614682588bbf0ba400d80cc867f0cbc02a80fe867b0a2c16342d1867a0b4419f43e188c60f822eec4cf0aae02cc27545c18bc60c2c30845b98c0a180c1ae8600881f099402a82ac8653112c22683fc86330c642dc85df0612177218dc443081d0c6618c85c1060e16fa18cc30b061a1782167c31b059e0c6206fc0e901be19e2193c329064e0ab204ec29b0139107622c841c8e3f116421941fd83e207f21cfc275073e0ab2050c23d0589025e050826b012d1c762b18585016e13da38dc0510559) (ReplayFast.packedGroup 6 0x8f40e784cb0bba13640518197071a0a1c183834501d6135412382b70c0a115422f845b07e610242118429031e0634190825304a20ddc03481bf06da0dac16680f881d70cf4251821d03761314075833508b60a7a1a2c35b06ba19ec26a431b816619d2186c1330a65059e182825c829306941868167071605240c6431786ba1812186c373034a0d120cec19d0c310bd611f82c681cf039c3708508857f0adc39541c5838a0e72154c32904b90a9615b8604849b0934326830d0bfd093618483070bf9084e11a867d0859077611a82c6839f0f2c3a240d9839e1162054c22d03b9027606c809d01520a5c0fb839d049a0b1a054c0a90aba036404e8297058e07dc109839d049b0eb4111c14d03ca055c04b421381b2027439480a9049a036404e873501521ca410982230a7e0dbc2c085670a9a1c8422b8616849b05cc29f4223879615f2109c0d9013a1ca4054853f02e602a404e82410afa160429e854c83fb066c316417d837a084a054c1fd01b2027439480a90e6a0f2c13e824d0aca158429b854906ba0ccc0ba82a502f907f606c809d0e5202a439a83cb056a09f42b285610a6e15241ae833306de0e3422940a9844607f41ae80a902f205cc2f740a981b2027439a83cb044607f4054876106ba09f42b582f70a8e0c1c1b7837d08a2100c17a40a981b2027439a83cb044607f41ae827d048e17e4154858b05ee15542bc836f00ee02a429141fd8446027406c873507960a5c163821d057e07740fe81730a720aa615a82470bf20aa20fec0d9013a0a5c163821d057e077413e831706360ccc0fe850086370c5c06c809d052e0b1c10e82bf03ba15aa18bc0d9013a0a5c163821d057e088c39a83cb056a09f412385f905520bdc1b7837b08921144208844508060c5c17ac50d035d0afe06c809d04461cd41e582b50b16150c17b85510a1201dc07441fd827e0c240fe42a5856a091c2fc85f105ea17ca0eec2b5037a0c1c0ee4223813a1ca406c421384fa0ad412841fd8e720dfa0f0c17902e617b204ec55f0b0e0ae404e857b06ba141c0f080d90ebe07f204ec587057203640fe829b0abe0e741d6835b0a0e02740f0c541033601dc2a780e986de05e4302845508b611841f884290806059412e80e9035d0276040837302fe0d840f0809c83bb0a1c0ee41fd8b0e15a414381fd0af61a1c2a741fd83fa0362054c0a304460afc35d813d07f20ffc1f08425088202a41098352843f1ccc0d741ff86de1d3a0fec1f70299036621780d900c213720eec2510842107418d844903b9018603080d9043e13541ae81fd03fe134a10fc06101b207f426986b903ff090426c84cb04460ccc0f882b903fe18120fec5f900c303640fe843d0b5e0ae426a84cf037a0d74183822d054a01820fec1fd01b213620fec0d9040210f42d784d5099e134c0de835d043e07f221ec1f7072507fe22f838903fd107e183843688370ccc19b852288271044222843c87270a2c10c810081b302cc06c423b86e606941d740d981b215920bec38d057215740be824706ba106c20f840908b607c41c9855b06661584100c3cb047505f615c855d0aae0d7439240618826116c03040d981b205f427f40d984020ae42a4855d048e0d7406c844904ba17ec12085f90ac2156c19982f583e20bd22fdc557061a13fa100c33d094619ec10e81bb06b60ac41e585490ac20e3419982008b570dbc0b9837a885f10bc05286770b55179e15c8748885f02cc2af439786ba0e5a1d5c5e7026613ea1a2c3ab068a0eba18bc3330bf507e616a82d9062d07a6001805a81b30afc051838d03f1035e0f482ce806f035c06c803705fd040614583ad085e128a02ac05502011a2e339868a87b70f6c22e472b84fa1caa3aec2ad064e1d72359c27d051216c2339c08d012219ca227c0f70215080615c8201082e0e4a17ac38d0812113a179c2f305ea095a345c6b301161a2a204c2bf0811194613e82870ca1088611081d288a7114c1bd404f809e016a3b2c0f702621b8a3a4c38d0e91062e046818a8ec70ce40ff476186ba162a3afc29b0e4d0de6010816b006300c402141f9888a107415c827d06ba09440fc83788ebb0d2c0e5475b86720a7a0fcc1f907251d661ad87228eaf03dc0c7450d827e14323aac45704b9165e09b813d0b2d1d3618383090a011d1e0d78733053d1b9e39c837c8dc304fc09e84fa88a7115c1c940178192013c00b4353866e0d4a084c26b08a50416132826d0131040e08286e10212040c37346e18e0e041c370473784ca09b404d443f84d210fa06ac0d501b91cc613387368d8700bc0108042829b0e74148814c8d8302dc27c442789e20f4605b857a86f3091c15a8426859b0f44166425d86f209741bf440981461022187c27d061d14f60cb861708c2100c0d786bb027e13ea154c2bf0a6a14f42a185470e9a0e3405181f105510bde0cb819b0a6900fe03f803f013105361d682f70432053235dc13d035d1ae61ad867a8d0f0ae41ae81bd0c0a0e14128467d84ce0b1a33dc28b0759068e04381a3015919de2618675816e135a30bc2b90e990efe144873085db0a041df426f85da09ba192c0c90649035606380d4886f0a2421b42a7855e0a9a2d7c2890b5d0f6e220835486c309241b041b7849606dc14e83da8c1f1d1c22f45fb857210f22fcc29304720b1a2e0c1b50947)) (q (ReplayFast.packedGroup 6 0x66c319404b8d5e1afc38286dd0dde052c1e9806a808713ec08185b9005a010c024c31902261c12021c197033617a2015c0df09f600ac2dc810280670e8438d81cb055900ae095802b005b1bf4380834f0dfd00ae00285b7032616d200fc50b09be006e04e8502802302741264005832e03aa000c001004200bc021823d009a016a000c735079600141688000800b0bcc105800185e60cb439a83cb01ae0a5c02a87290042029c00d800503ae078c11e805b009e004c130801100a200ac39b843f08720e441c783a30742032c09781e706060b8c172801f00021a9435586a901fe1a8a000c01d0001007e36d86ed0df603fc3654005800a070c021805b012a05540198203003d00ae04a8155003f197c1cf400180b60124008804f01121cdc1f78439071e0e8c1d080cb025e079c000810f0dd604540d686e8800306c4061806900d60f541ee800107ee00b40e086b702b21b4200dc2f3065a1cd41e580d70e52015414b801f0cd21abc382832500361b740258107017e0c740a586cd07ca00dc1f4810d0181007e1798021014e00ac35886ad003e01ba015c0c9064a0a5c39a82f300aa0b9c05e8021014e022400d806f0dbe1c0c025802b03861bdc11e80f108720e8c1d086ff025e04640d685e4805706c40ab814f0e0e1bc4127806900d601b41ee802b07ee010c0eb81c081930bcc01080a70cce1974335801d00dd029e10481e5029a0722037c2e705e60a5c39a80210112029c00281c30086016c04a8157029e00cc0fb820904060e7c33686630cce01bc32e40a785e60a5c39a83cb00aa1ca401081e3047a016c027804900a203243308439073e0e8c03e8095014e1b5c078811281930b9c083831d09f6033407883e507d2096c0e680c1042a043404a822b0cca0e7a053c0a70db1005e39a8017033a0e94064401780f601fc0ce8017018e04a2064c0c7019204b208ac61d0ba6067c30d40ff830e04540af861880ab196c39a83cb065a0bcc14b81ed042e1a7407f871b055a080c0e5869f042e1a7402a86930e4e08ac08d86988457054405581aa82a3020403e81aa81ff0e441d183a101fe1a6434f86930237046c2878151020e1a3a10bc20b05a105460aa81510d2e1a540d681870c3907b60f6839107460e8407f812e83db196c38d82ad04060b4410b869d04760c94349812d00b6000c0148027004207b4347843b020e0cac34d419d80f6067210bc3a10eb9072e19382170395085637a83a50df1074e20b839a8137026c2ae41cf850208ac2f381bf8682074a07ac38d0ead026e07a84f10b02036c0d3809b0a9903d61e880db8b02036c27885e300c215fa06dc5e30afe036c2be83c1034e160407a854c81b7036c12085670796073c10082c9059615b42bb826b043a07440f8821481b7178c2bf8581076e106422281cf0ada15342f3851a807300e406d40f58a7e03d42bf8173032606fc2b682cd08c2100c13341bf8a7e03d42bf8173032606fc133c6bb0a3506fe1fe84290a7e03d42bf836f02e6026c390823d0acd03d62f1809b865e15ec15983bd0a7e064c21380b909aa01f418f809b046e099c13b829b0afe159c0b9836f035214b419f81af07fa1004214831305da0b0c07a857d045615dc0df856c867f04d4282432f8af605b429f80b909aa141421383bd03260c7c19781af026a06a4296432f80fa02ac02e831f03260fe41f681a90a5a04d4068812101ee146a196c3c90e690bce14b82c685d301f411bc1830c0504062028100841b0bcc12b83ad041a0a34225406f849e01a4037414b820e052a030c3b700c100160058005008502fe17480cd07ca0fa418e80be8387026c38f809680df01bc11b81c28643131418dc0b309c101ae034806a85f7145405c851c85ef19dc2664261802a002402d40138026001c02d41ed867e037417d81ec8227170c2df83330b7504461d581350272181a029c05301f5043e08786eb0de6046c36a410f8226044408786e482271c2c08986a081fb0cb407e406d84c201b2119c23308550bd615983b903e90b361dd861684df0a64137422384f2088a157c2830ca100fe14d803e80ab0cbc02a4287856a110a13dc27b0869094e15982af0cad092e125873a8463155c1188560846f0f642034223855e09420fac38d066a0e620e3c1c703e907560f9823303a906fe0f9823706850676136807f0c210576115862082930d6c2d540f982e605ec2d240eb83360672074c28902ee0dbc20540a984fa1cfa03bc35d0151018603080f9052e03ac05b809d058e087417b815d047a0bd40df822300ee094c0b981af07fa10a41b780e90a121c8428040e981d21d340b981af05520ff41ae84290292159a074c57d0aa20adc1ae80e884a70a5c17a80e6844714442a185390a7e04f419a830706ba0f6c14f41bf852e0b1c104839c82bb14ec2a5815d0ada063e13e82b706ba16ac0c6c4570c0905761ce82230e450526143867881f3018407580b7014a02742a0856f02e6066c28e8507027206bc1fe84290292109c13e80f882931c8c180835b0ad20a1c3a0406181d60c6c05980a500c213242688345039e05cc0cd823d09b2177418382a9027a131207cc35d0b5503ae0758729016e03ac3978375014a109c15b835d0a9e14740518197071a181422a83f30292063c07b852e81d70c6c0ae80b3014a0184234846509a2) (q (ReplayFast.packedGroup 6 0x154a02fc1a900a2020c00a805e819f09ac05640cd869600541a340c98a6a065429240c7826e1492062c0fd0bbd02be14183c505660e340d783fb07fa1004222842906260e641be8351058502461fa80f480bf017c057408d8122022c0468680812319c404886a680a7014c05540878a1208bc2814055810e015430540c3826a06ba05ac2f7016a02e4060c0b309e502d62af80b509d102fe300829902ae0e0a05ec3b9045e06fc30b40b186660f6c1664095824a014a043c17b00aa166203dc265055901de1ae817c80870bac021407385160402038c3b304f50196156826d015900ae1a5802a80a306a43a5404786ba097200ac01508e9006e06881310d8d005623c805100ca011c00a8071090a0f04240829300e608f4163847308f608741b781730b82122400d80da80e701ec2364071890a00dc240823d08f501a60348316802b11e400a806f817211aa00ac479002a003c043809480d3115c054406580de121a028c05100de011c23c847d05ba0b7c17082d905aa0f340328069072a01c425c84ab04a6130411480ef086611140fa849e80e30b7c17082d500a20b7416c847d00de11e402383cd00ca01a41ca836903f201c407184bb093212c2038c2df05c20b5402882dd05b211f40378479008e0f340328069072a0da40fc81b500e212b425a83070e221c5c12786b480e311f40378479008e01441e6806500d208a415782df05c20b5416e82d9072a0acc1618433088a18140fa835d093901a625484bd096e12fc259822507860a9c1ae806908650196037847d036a01c425484bd096e12fc11283c3056603bc21984450c0a0d6c03280b9092d01c6037847d036a06e416e82df05c20b6416a839500e212e425584c1045203bc1c682b3086611141668399095e0cc4122820e80e301c416f82e105aa0b7416c839500de07e423e8447092612440768225048a1c4a038c2df05c20b5416e82d9072a01bc0fc81b502f6095c03881570e1901c605c80e280a3011c23c806f00a212ac25483c10002124425582890b8212b425280b306ba0a9424d845b034e10a42d584a080a3011c23c847d03a2000403782bd002a003c038807b0496170403b8067035202b41358073059211ac1d88487090a026c239830700a101de05580af04d60e8c1644071800201c2023c47901620004023807180e211aa023c3cb002a003c164826904d6011c03b40b1890202c400a800f00ce11e405c8095015e11ac0a880aa816311e424080b9012a004423540a7832a1d5a043c07d0d9d01be23c806f08d600040438480813305bc09f81ae810f021c04ac0b708d9021e037846b00fa06da03dc087002a003c0d1807780ce02aa038c0b308d901b61b8806c80df178c05c848080db0f1c0234069888a0a92032c29104a9018e191834880b70ecc03b404d809a07a43a9405582e205cc2d04051848e03a2027c09d0a4100ce0008517009e0144019404b84fa0d740ff40338916123411e859b052614540248367058e08742d183c90b42012c0d3859902e60dbc00d80330b3901460278293058e08741b3823d0a321454190852308de11c402483c9034e1484288817b06de006c01980da809f090428f404b8b4601842c740498a2a012429083b70a45012614785230a3a0ef428a402980520f3c21c4043849e0074034835900e101060108040806f0f0404e4033810a0924158828b09460cf410c8209074610e2015c1a900c60ebc155821b04e202c2013c07b046d007e18382a880370ad419980a906ba104c224400180021cd41e581468033151c03084e480031cd41e58001002f039c28a84ff02761582008c1a9063d0016274809d0ab10006000829701321cd400283a300220314013819d05aa033a008c001020a0c9400081050e6a00141d1871b0e520a5c04c807d03560e9403f874307960cb4179801900220b3c21d8239002d006602c823501aa005e032812c80230bcc3948001052e1d0c04c807f0e6a00141d2807d035604141d1871b012e05b439883cb07620cb40448011048601943a8840d0052005a008c21d058208e416881ab003e006c06f80dd01aa0b5c00c80cb0096004418c401b8036012200fc1ab0a16037c06e80d505ae0064065804b0656064406f8127043607bc01581af07f61044222801f0caa1964016c2b90ec5007e185864f0c76185c329400580020a5c04c807d00fe041404b87290e6a0f2c1d8832d05e602241608217064a05540ab814f0e46001428a810305e2007c063803701ba10ec16c82fd025e013408480650032016411c804b06320044015c63d0616192200fc32d052e1cd4000809702ae1c8c0028105064a0bcc1e5821702aa145408182f1013201f403f872901be1b24167823d047200cc0958753022a015408f811c800b000404b8155020a0c9414b809900fa01fc394873507960ec419682f3058200ac167843b047a00cc09580050d92007a002c005005a175c0ca85ce805b064c0cc85d08057000404b81570e460554082832505e60a5c39a83cb042e026403e807f0e520cb4016823500ae080c03282ad074200ac0978036805b000404b81570e46053c0aa8105064a0bcc14b87350796085c04c807d00fe1d0c394832d011200cc0158037025e013403280d504720064021804b063200b4027868501e61af2027c19703f900b601683090616) (ReplayFast.packedGroup 6 0x158418383b30a920e3404d803b021e023c187400d80020a5400684db01d6003426d84dd076e000405084cf05960b2411f828b0996136404d838d060e043c0b981a709910036006801302560edc0924013801a04ac00080a10e8a049400080e302f601840ae8319071a043a006c001059608fc006811b07760f042c6400d80020b2413580ad03520644145809b04ee0b2c11f81a700260284006801f0a42053c2c4401f82f60d74011814f003e143c09b80f28047154407a8542801b163409a8522800b0d7415b818d01510006002800d00021332002c02f008e001425180d900e500161e48023079600bc00683b1058215842b1809b000a069c29b817702a500be1e48089008e00bc1808044805f00340178562807715842a48557013e026a017c23d00460f2c006804700760ec42b085490aae026c1c6812708b601ec038855a805b181414f83350c71008e0068564802708f4001400d879200040068151001a00041e4812500020034095817b05120034000810d00260f241e5804700760ec4190815d027a0cd41c6802309da179c02f845f09d60e2414985f9058e13bc10e81f10059008e11e84eb0632077c08784ef020e026a009c3cb001a000409f400d801a011c000800305260b1c10e823d03ae069c1e4803b0762004c019809b00460cd401784db01621322017c2b7066a04f402781f508ba1184220840306aa020c184817b009613f2011c13d09ba151c2aa858d0aea09fc03a817106de064c19b86bb01e60fe41fd83fd07e20a1c1ef81630086024a006c0230796069c2a180470002000c11e81d707920ec400980330ae200342c583390162026a011c3cb034e150c00083c90762004c2c585510b12026c0c986b301a5003e08280ec801b035c2c4400b82b2008c1c340038006003c02040038082002c001800d005e046206cc1e5067901c61138070813f01c41c6845b024d011e08580470796052c081816d013e133428a816d01b1040e1e5814b05a2011c28a810302160ec416083c9000219cc089414b8792052c1e580470ac200040af823d0b5e011c28a810b076213342b28335013615241ae838d0315057e0238562813f0a5c04f410b8792011c1e583b10216069c0af864b0c92150c1b781650026191a0b2c2b706ba02a422484450c0a18e20afc10b034e0f2402383b10aca158c29b81530026026a0a9c04b066a1452009c14b0025042e02383cb0ac200041e480470762145416085650ac613340028549071a0cd411e810b0aae026c183810f821e049a002c0050ac5036616881030d15031e1ae809a816305cc025405f860e08b40584047818e03641e480010762011c26584c509b6054409e8335034e13240b9819300961d1c35c809a80ab016402f4047818e03641e583c900020ec402381a7029e00cc29085130a2201540eb836f00d2026c0a58392829f0cd404582d1047a052c04d82b7009e07d422d84610852100c041817b06ba012c12e83070a71022e19a815301360adc027838d03ea1184201808306ba0c3c045868b02ae1a32041c545010605c435d404f8aa614d40bd804a808f031c1e480d907960ec418d804f047a057419a810b01360adc0fa845b085202cc27b831902f6011a085c10b02a5013e0ae82c105a2053c027815301360adc0fa845b085202cc27b835d077e137a0aec55300c2139a0a9c67b02ae1a2a0a7c333066a17240308612818f03641e583c90002054c2d380010b66125424b814f034e150c0b9836f00d2031c2d8415381b20f2c1e48485090615442c4817b016613d40d3854306de01a404d80c7851608141d18084803f151429c80c7003d054607584da809f146402784e0829f164c03085b280f707cc0ee8213074201ea0a6c085013504fe0a6813f0b25053605984d881b3000406c83c90b1904fe05984f481b30f2c09f858b09ba04ac06c80138b820a2c10283a30026021206cc1a70a460ec409781a70a460ec414985f9058e08740bd8289027a15d42a385790aaa026c20d836f00ea064c15e82470dce1aec18283f907f6109406c82868297128c104833c827f148c1e583b1025608f409ac1a709ba162c097c17b0aaa15ac2a3841f0326114420186ba825b03dc33f411382261642095c4f901661372093c2b7072d049626d80b309ed0476311815d0c4d037e08e812501be049a092c1250abd002e005873c825314a429783bd0a65049e1dd8586824b0ee42b2411f81fa0ea208ec58301be158208cc4310155045608c8114823715842c483b70b15046608c858d0786161a08cc3b7077a161208ac5650ac60ed42af40218042129a01ec569007a141a089c5a9013a16b2087c35d0ea9043605980eb0bc6136a085c4a3040e0cf2084c2d305b60cea083c28b03b904161c280768207040c19a83370c85040e32583390c81040627f803d0aad039e1b7817306f9032607380c881ff064c0cc861e81a70d74079407981a601e40b240c382f2030a07ac36f00d103ce0b983290b5503c627380ed09f101a615b806881db0adc07640ef8522071a034c3b700d1012e15b804a81db0edc18b40eb89ba018426140e98e46055c39640e78326066429340e38562026a01cc1530071037e1e283bd0b150376191833a81b708741ab403982d209d417f80388133064c04c40d7827a148206ac45d07d6042a041c5450326)))) (q (q (ReplayFast.packedGroup 6 0xdcc0bf80810a1e148c08884fb0c1a05e40ca81af07f61114076861504920a4401c8722803b00441ba80050036012400c80150002078428785230c12044427d80ff06de06bc068860d00d20fe41fe861507e210a4391825f029100461ba80050036012400c80150002004400080f90a1e167c304811109f601d407f836f035e034434840118b3e02cc0d38010803300541ba80050a2a012429180610566007400f85c70b8a00640ca860509f6118420180c2803f01240d3807d01d21444289818f0135007605c84c4802b0dd4002801d002a148a00ec375000a00740d48001063e0bec2cf401d803606a41ba800501720c7c262401b86ea001428a401580060054270401986b60d7439185ca802b000c00680b700c2004600085cc801b1454001c00500061632002c0050006000400c8011061a005415d828307861b0403e8463063e069c074805300ba06442aa85330a8e026c07b817306de03cc123800d035e0d7c1a683f907fa10041f683f107e610a41898121024601e40c4837d054e03440b0826303b208440d940118032004400a80030d82001200cc00309ba005405c8004802b000c007c0010b0d00361e68014800b1594001c0030aa60014006801100fa014c23181a7000615140078530802b0514371400d801a000c00085850172136a007c0f70032142a006c0030ac50016000871d00070014001807d015a06440d3801101d20034141800f002a026c1ae801b0a6a007c293401b86ba0a0c076845b08c210a420185ab0a4a030c27e401580fa02b40558095034e004407480150c4a18d407b862f0c4a17d400cc0350282006a00ac1a705060d7400a845b0852006431587410be1006600881a7002a117c21182bf05060acc1ae8251003a06ec18982c308b610a422a83f306ba01f40568191015600d40a0801900ae00a4361809702da0554054825d06de03942f5402980fa02ac14d803f07de019c0b681670465006605280890002006408e80f7031201ac1eb83e30175006614d83ef02da02a41b78536802b0d7415986050a9100160148061001a000c0078001002a139c00c838d02e60dbc00281170eb2109a00ac02900c2000c00780010e5e005421384e709c603c40ca84610806030c26f4029801a000c01480310a92026c29b838d0e460dbc1ad802e80630d742a48537071a0dbc017c11702ea13fa014c00d0006003c397801509d2031c011c2b30a5215240d0860501460242006c003001e003403e81a7005e03a4000854f01360e34000827d06ba0adc1cb845b085216ac2a0400d8006003c0068001005e01842ec85d501ee04cc011856f006203b4014809a806300042ec819508c2100c06185bc801b00040078003001a018427940158e4e0dcc040817f034a0a6c1bc8096801b00042ed809d0c7e003431880150c8a00a61488723038a03bc0ab81c2802b0dbc0008637000a05d42fb400d8002027431f872706e602040bf81a50536025c0b580590061000e01980030082004c00780330006003405c838d034e0a0c159806f08ce032426484c702e60dbc0998069022e02bc0d7809b06b613641fe84010492021412b84290626083401480e705860e8c1d3830501b5003600180130066003c0d48051002a069c00680418172132a006c0b908ce13240b9836f000a0532001c0130066003c00080410a9e000426b838d0002069c07c82890a5e065409980f7090211fc2a081af06de01d407983f907fa01a41ad83f30852026c1d68257014e10dc1248085051a003401482a10546000c2b483a3084a076c34140418002153c00981a9006600040d380f900a2005423f8541010a0dbc034809a80770be40298273023d00de15982f50452183a019c02f001e00cc0098549006e0e340d384cd0a5214dc07b836f02ee045c002835b01360c041d68003001a061404640378a920e340d384cd0a6e15641b781770672073c02581170aae026c1ad85e0806715240098051002a06a4019800f034e00dc2478054806f11dc29b808506de05dc002809a806700bc007801300a2152414185590bce117c18982210ab500be000855e80470ce406a85e68027000405a400f80020452006c0fb01fa103a000c0010046003c00685230a3e0ac42f180330136016c290400d801e008c0008013001a158415883670bc6026c2ab805b0ac500360098339001a0b44000873505620b2c1b385e301360874017812509b616240d380030776022a017c3b706ba1c640ab870f082a05ec26740138aca178c00083670e6a0b042c6858b09ba00dc1e084f9034e04ba007c00100460ac42f180130066148c28a85210136003c28940138002008c2f1800d008200bc2b1833900020b2c10e82b1058a080404d85570a92156c1ae81bd002500be39a802f0402010c2f1803b09ed010e164827705620b141db809b06ba1d6c22f845b084610a403b85ab09d6069c29c403b859209ac01d40418aca000439a8041021a13e2020c001059209ac100800d007702ac01d804c80270e340f88012807706a406782c88047003400080230e6a1564017c0a50219008e000800d0aea1564164827704d6178c158809b09da069c05681a9032214642b9853b0a560d741db801f826603ca009c2b903a607ea006c0010e6a000414a800d0ac613342b28001014214543a282cb0562158410e83350aae) (ReplayFast.packedGroup 4 0xcd4227400d81720ba4262400b81720ef401584c50136132c2698279006d001605c85968007001400185208013002c008851500060dc40c183c70c02001c14e81c2800f001c00483108017004400580810a2a08dc001400b8002157c2b28011001a0dc40c180150002002c06f85610306096428a823704e20acc1b8829d002e0e1c1ad802d08be0c4c21183e701360a9c111821d037607ac2ab40178a2a0cd40c1825909d208dc03f844d004e0094177801706b60d8c1b2838108ee008c39b80cd0bbe0aac03180210e1e1b4c3628715041e03840434017804a056c0658109028e005c04d86b10e06093c383400b853a002c04b401580220ba400640118002157c26680130a92003400883c706e2006c036801909fe005428a8001020201140a08129026204b200cc3c705f2031200ac00d002201b41b883c7003613fc28a81010a5201140a081310d11004600080df0aca0a142a48019002213fc00e82850a2a00540a1862900761d9200ec2b30a2a0bd419a813b08be0054189814305861c24337821d04de0372008c2850032004405e85608023156428a8285002207cc0ea83a1074a019200dc315017d006628a8561050a0acc17a845f062608c4161401586e201b401580118ac200dc2ad400580020dd400280150032006c0248011003a)) (q (ReplayFast.packedGroup 3 0x400583bb0b05002e00280010b06000c12c80050012069c1c6800105f61504005809b066a064c0b882b7043e0e62005c13d0a390016001800500160f1c1b88013000f0a740c180070c02070a005c00b000a1b04004400b800a002400580b709cd002e0048005000602dc2708013053a1c9c27a83bd05ea118420184df01321392002c0090006001400682e90015003617480b9099602e41de806d00320f1c174800d0022131c07b81410dc50046174813302721652002c00500060ba4004800b81721372002c00305d2002405c84d9001202e400182e904b20dc40058005001a132c1de82b305d2131c0fa845d07d6) (q (ReplayFast.packedGroup 2 0xba41e38371003600040368111003200340a08045002203dc01e867e80230004297400d80021472005c003000a0024000800b001a160c00080110302135a008c001002215041dd80010a3a0adc0fa846108060264283401184b20004213400d80160224009400b80060004005800505d2135a005c0050012) (ReplayFast.packedGroup 1 0xa003c0008003000a153a001c003000a0024005800d00220f1c1b88007000219da008c00101810036001800b000a002400082e909ae)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12443 : (runProg 5 (evenMask 217) (s12443,get4 s12443 0) p12443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h72 h78 h84 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s12443 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z1969 u6 6),Z3618,(R Z5404 u84 84)⟩,⟨(R u107 Z548 107),(R u43 Z2247 43),(R (R Z4032 u8 8) u72 72),Z6808⟩,⟨(R Z1094 u93 93),(R u113 Z2617 113),(R (R (R Z4790 u8 8) u72 72) u84 84),Z7664⟩,⟨Z1449,Z3089,(R (R (R Z4892 u8 8) u72 72) u126 126),Z1449⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z2051,Z3712,(R Z5542 u96 96)⟩,⟨(R (R Z617 u74 74) u80 80),(R u45 Z2305 45),Z4480,Z7120⟩,⟨Z1169,(R u49 Z2700 49),(R (R (R Z4810 u8 8) u72 72) u86 86),Z1169⟩,⟨Z1586,(R u127 Z3239 127),(R Z4963 u86 86),Z1586⟩⟩,⟨⟨(R Z189 u72 72),Z2092,Z3829,(R Z5764 u96 96)⟩,⟨(R u49 (R u1 Z849 1) 49),Z2435,(R Z4724 u126 126),Z7432⟩,⟨(R (R (R (R Z1248 u72 72) u84 84) u86 86) u96 96),(R u127 Z2815 127),(R (R Z4844 u8 8) u72 72),(R (R (R (R Z1248 u72 72) u84 84) u86 86) u96 96)⟩,⟨Z1755,Z3282,(R Z5205 u84 84),Z1755⟩⟩,⟨⟨Z343,(R u43 Z2222 43),Z3879,Z6402⟩,⟨Z991,(R u113 Z2520 113),(R (R (R Z4769 u8 8) u72 72) u86 86),Z7576⟩,⟨Z1374,(R Z2971 u26 26),(R (R (R Z4864 u8 8) u72 72) u96 96),Z1374⟩,⟨Z1867,Z3460,Z5307,Z1867⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u70 Z1982 70),Z3641,(R Z5449 u86 86)⟩,⟨Z565,(R u43 Z2252 43),(R (R (R Z4044 u8 8) u72 72) u126 126),Z6828⟩,⟨Z1108,Z2646,(R (R (R Z4795 u8 8) u72 72) u84 84),Z7684⟩,⟨(R Z1487 u30 30),Z3103,(R (R Z4898 u8 8) u72 72),(R Z1487 u30 30)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z2057,Z3722,(R Z5547 u96 96)⟩,⟨Z750,(R u45 Z2312 45),Z4608,(R Z7227 u74 74)⟩,⟨Z1195,(R u113 Z2719 113),(R (R (R Z4816 u8 8) u72 72) u96 96),Z1195⟩,⟨(R u127 Z1618 127),(R u127 (R Z3258 u111 111) 127),(R Z5013 u96 96),(R u127 Z1618 127)⟩⟩,⟨⟨Z194,(R u109 (R u107 Z2129 107) 109),Z3859,(R Z5783 u96 96)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R Z4739 u8 8) u72 72),Z7504⟩,⟨Z1254,(R u127 Z2831 127),(R (R (R (R Z4849 u8 8) u72 72) u93 93) u96 96),Z1254⟩,⟨Z1779,(R u127 Z3296 127),(R Z5214 u86 86),Z1779⟩⟩,⟨⟨(R u1 Z414 1),(R u107 Z2229 107),(R (R Z3975 u8 8) u72 72),Z6474⟩,⟨Z996,(R u49 Z2529 49),(R (R (R Z4774 u8 8) u72 72) u96 96),Z7633⟩,⟨Z1410,(R Z2993 u126 126),(R (R Z4871 u8 8) u72 72),Z1410⟩,⟨Z1882,Z3517,(R (R Z5352 u84 84) u93 93),Z1882⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2002,Z3672,(R Z5478 u86 86)⟩,⟨(R u16 Z582 16),(R u107 Z2272 107),Z4088,Z7083⟩,⟨Z1157,Z2659,(R (R (R Z4801 u8 8) u72 72) u86 86),Z7826⟩,⟨Z1572,(R u127 (R u109 Z3145 109) 127),(R Z4927 u96 96),Z1572⟩⟩,⟨⟨(R u65 Z117 65),Z2066,Z3756,(R Z5667 u96 96)⟩,⟨(R (R Z776 u77 77) u111 111),(R u45 Z2331 45),Z4676,(R Z7234 u74 74)⟩,⟨Z1202,Z2734,(R (R Z4823 u8 8) u72 72),Z1202⟩,⟨(R u49 (R u1 Z1688 1) 49),Z3264,Z5043,(R u49 (R u1 Z1688 1) 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z2176,Z3864,Z5802⟩,⟨Z941,(R u113 Z2507 113),(R (R Z4743 u8 8) u72 72),Z7510⟩,⟨(R u94 (R u90 Z1338 90) 94),Z2852,(R (R (R Z4855 u8 8) u72 72) u93 93),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R u43 Z1789 43),Z3324,(R Z5224 u93 93),(R u43 Z1789 43)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R u107 Z2239 107),(R (R (R Z3992 u8 8) u72 72) u86 86),(R Z6751 u74 74)⟩,⟨Z1004,(R u113 Z2552 113),(R (R Z4778 u8 8) u72 72),Z7639⟩,⟨Z1419,(R u127 (R u107 Z3031 107) 127),(R (R Z4879 u8 8) u72 72),Z1419⟩,⟨(R u45 Z1892 45),Z3572,(R (R (R Z5363 u84 84) u93 93) u96 96),(R u45 Z1892 45)⟩⟩⟩,⟨⟨⟨Z35,(R Z2043 u111 111),Z3682,(R Z5521 u93 93)⟩,⟨(R (R Z613 u74 74) u80 80),(R u107 Z2276 107),Z4112,Z7110⟩,⟨Z1162,(R Z2679 u84 84),(R (R (R Z4805 u8 8) u72 72) u86 86),Z7851⟩,⟨Z1577,(R Z3182 u30 30),(R Z4954 u86 86),Z1577⟩⟩,⟨⟨(R u65 Z130 65),Z2080,Z3771,(R (R Z5713 u93 93) u96 96)⟩,⟨(R u16 Z796 16),(R u45 Z2337 45),Z4700,Z7406⟩,⟨Z1212,Z2754,(R (R Z4840 u8 8) u72 72),Z1212⟩,⟨(R u113 (R u65 Z1723 65) 113),Z3278,(R Z5199 u84 84),(R u113 (R u65 Z1723 65) 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z2204 u74 74) u110 110),Z3875,(R Z5869 u126 126)⟩,⟨(R Z984 u84 84),(R u113 Z2513 113),(R (R Z4747 u8 8) u72 72),Z7570⟩,⟨(R u94 (R u90 Z1351 90) 94),(R u49 Z2902 49),(R (R (R Z4860 u8 8) u72 72) u96 96),(R u94 (R u90 Z1351 90) 94)⟩,⟨Z1843,Z3417,(R Z5263 u93 93),Z1843⟩⟩,⟨⟨(R u43 Z532 43),(R u43 Z2243 43),(R (R (R Z4012 u8 8) u72 72) u96 96),Z6788⟩,⟨Z1065,(R u49 Z2578 49),(R (R (R Z4782 u8 8) u72 72) u126 126),Z7649⟩,⟨Z1431,Z3074,(R (R (R Z4887 u8 8) u72 72) u126 126),Z1431⟩,⟨Z1949,Z3614,(R (R Z5379 u84 84) u96 96),Z1949⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u70 Z1973 70),Z3619,(R Z5412 u84 84)⟩,⟨(R u107 Z551 107),(R u43 Z2248 43),(R (R Z4034 u8 8) u72 72),Z6817⟩,⟨Z1096,Z2626,(R (R (R Z4791 u8 8) u72 72) u84 84),Z7669⟩,⟨(R u90 Z1455 90),Z3099,(R (R Z4894 u8 8) u72 72),(R u90 Z1455 90)⟩⟩,⟨⟨(R u65 Z64 65),Z2052,Z3713,(R Z5543 u96 96)⟩,⟨(R u45 Z634 45),(R u45 Z2308 45),(R (R Z4584 u96 96) u126 126),(R Z7203 u74 74)⟩,⟨Z1172,(R u113 Z2712 113),(R (R (R (R Z4811 u8 8) u72 72) u86 86) u126 126),Z1172⟩,⟨Z1615,(R u127 Z3241 127),(R (R Z4964 u86 86) u126 126),Z1615⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z2098 u72 72),Z3830,(R (R Z5766 u96 96) u126 126)⟩,⟨(R u49 (R u1 Z850 1) 49),Z2456,(R (R Z4734 u8 8) u72 72),Z7484⟩,⟨(R (R (R Z1249 u84 84) u86 86) u96 96),(R u127 Z2821 127),(R (R Z4845 u8 8) u72 72),(R (R (R Z1249 u84 84) u86 86) u96 96)⟩,⟨Z1756,Z3283,(R (R Z5206 u84 84) u126 126),Z1756⟩⟩,⟨⟨Z346,(R u43 Z2225 43),Z3881,Z6450⟩,⟨Z992,(R u113 Z2521 113),(R (R Z4770 u8 8) u72 72),Z7577⟩,⟨Z1383,(R u90 Z2976 90),(R (R (R Z4865 u8 8) u72 72) u96 96),Z1383⟩,⟨Z1870,Z3471,(R (R Z5324 u84 84) u86 86),Z1870⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u70 Z1985 70),Z3649,(R Z5451 u86 86)⟩,⟨(R u16 Z576 16),(R u107 Z2269 107),(R Z4062 u86 86),Z6844⟩,⟨(R (R Z1119 u6 6) u30 30),Z2647,(R (R (R Z4796 u8 8) u72 72) u84 84),Z7709⟩,⟨(R Z1488 u30 30),Z3105,(R (R (R Z4899 u8 8) u72 72) u126 126),(R Z1488 u30 30)⟩⟩,⟨⟨Z88,Z2060,Z3733,(R (R Z5653 u93 93) u96 96)⟩,⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R u109 Z2325 109),Z4612,(R Z7230 u74 74)⟩,⟨Z1196,(R u113 Z2720 113),(R (R Z4818 u8 8) u72 72),Z1196⟩,⟨(R (R Z1619 u93 93) u96 96),(R u127 (R Z3260 u111 111) 127),(R Z5016 u96 96),(R (R Z1619 u93 93) u96 96)⟩⟩,⟨⟨(R u1 Z206 1),(R u109 (R u107 Z2139 107) 109),Z3860,(R (R Z5784 u96 96) u126 126)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z2485 u80 80) u110 110) u111 111),(R (R (R Z4740 u8 8) u72 72) u93 93),Z7505⟩,⟨(R Z1278 u26 26),(R u127 Z2833 127),(R (R (R Z4851 u8 8) u72 72) u93 93),(R Z1278 u26 26)⟩,⟨Z1780,(R u127 Z3298 127),(R Z5216 u86 86),Z1780⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R u107 Z2230 107),(R (R Z3976 u8 8) u72 72),Z6478⟩,⟨Z999,(R u49 Z2530 49),(R (R Z4775 u8 8) u72 72),Z7635⟩,⟨Z1411,(R u43 Z3002 43),(R (R (R Z4874 u8 8) u72 72) u126 126),Z1411⟩,⟨Z1884,Z3531,(R (R Z5353 u84 84) u96 96),Z1884⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2015,Z3674,(R Z5485 u86 86)⟩,⟨Z589,(R u107 Z2273 107),Z4104,Z7095⟩,⟨Z1158,Z2665,(R (R (R (R Z4802 u8 8) u72 72) u86 86) u93 93),Z7836⟩,⟨Z1573,Z3179,Z4933,Z1573⟩⟩,⟨⟨(R u65 Z118 65),Z2076,Z3759,Z5677⟩,⟨(R u16 Z783 16),(R u45 Z2332 45),Z4680,(R Z7253 u74 74)⟩,⟨Z1203,Z2748,(R (R (R Z4824 u8 8) u72 72) u126 126),Z1203⟩,⟨(R u49 (R u1 Z1694 1) 49),Z3275,Z5051,(R u49 (R u1 Z1694 1) 49)⟩⟩,⟨⟨(R u65 Z232 65),Z2178,Z3866,(R Z5814 u126 126)⟩,⟨Z953,(R u113 Z2508 113),(R (R Z4744 u8 8) u72 72),Z7563⟩,⟨(R u94 (R u90 Z1340 90) 94),Z2864,(R (R (R Z4856 u8 8) u72 72) u93 93),(R u94 (R u90 Z1340 90) 94)⟩,⟨Z1807,Z3326,(R Z5225 u96 96),Z1807⟩⟩,⟨⟨Z512,(R u107 Z2240 107),(R (R Z4004 u8 8) u72 72),(R Z6760 u74 74)⟩,⟨Z1005,(R u113 Z2553 113),(R (R Z4779 u8 8) u72 72),Z7640⟩,⟨Z1420,(R u127 (R u107 Z3044 107) 127),(R (R Z4880 u8 8) u72 72),Z1420⟩,⟨(R u109 Z1918 109),Z3589,(R (R Z5375 u84 84) u96 96),(R u109 Z1918 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z2048 u111 111),Z3707,(R Z5522 u96 96)⟩,⟨(R (R Z614 u74 74) u80 80),(R u107 Z2277 107),Z4220,Z7113⟩,⟨Z1163,(R Z2680 u84 84),(R (R (R Z4807 u8 8) u72 72) u86 86),Z1163⟩,⟨Z1578,(R Z3183 u30 30),(R Z4958 u86 86),Z1578⟩⟩,⟨⟨Z141,Z2083,Z3799,(R Z5722 u93 93)⟩,⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R u45 (R u43 Z2383 43) 45),(R Z4704 u126 126),Z7421⟩,⟨Z1214,(R (R Z2782 u86 86) u126 126),(R (R Z4841 u8 8) u72 72),Z1214⟩,⟨Z1731,Z3279,(R Z5200 u84 84),Z1731⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),(R (R Z2206 u74 74) u110 110),Z3876,Z6122⟩,⟨(R Z985 u84 84),(R u113 Z2515 113),(R (R Z4748 u8 8) u72 72),Z7571⟩,⟨(R u90 (R Z1357 u74 74) 90),Z2946,(R (R (R Z4861 u8 8) u72 72) u96 96),(R u90 (R Z1357 u74 74) 90)⟩,⟨Z1847,Z3418,(R Z5272 u96 96),Z1847⟩⟩,⟨⟨(R u107 Z542 107),(R u43 Z2244 43),(R (R Z4020 u8 8) u72 72),Z6794⟩,⟨(R (R Z1089 u86 86) u93 93),(R u113 Z2605 113),(R (R (R (R Z4784 u8 8) u72 72) u84 84) u86 86),Z7660⟩,⟨Z1432,Z3075,(R (R Z4889 u8 8) u72 72),Z1432⟩,⟨Z1964,Z3615,(R (R (R Z5380 u84 84) u96 96) u126 126),Z1964⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u70 Z1976 70),Z3620,(R (R Z5413 u84 84) u126 126)⟩,⟨(R u107 Z556 107),(R u43 Z2249 43),(R (R Z4036 u8 8) u72 72),Z6821⟩,⟨Z1099,Z2628,(R (R (R Z4793 u8 8) u72 72) u84 84),Z7678⟩,⟨(R (R Z1464 u84 84) u96 96),Z3101,(R (R Z4895 u8 8) u72 72),(R (R Z1464 u84 84) u96 96)⟩⟩,⟨⟨(R u65 Z65 65),Z2054,Z3716,(R Z5545 u96 96)⟩,⟨Z724,(R u45 Z2309 45),Z4600,(R Z7215 u74 74)⟩,⟨Z1188,(R u113 Z2713 113),(R (R Z4814 u8 8) u72 72),Z1188⟩,⟨(R u127 Z1616 127),(R u127 Z3246 127),Z4997,(R u127 Z1616 127)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R Z2100 u72 72),Z3848,(R Z5774 u96 96)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z2482 u110 110) u111 111),(R (R (R Z4736 u8 8) u72 72) u86 86),Z7485⟩,⟨(R (R (R Z1251 u72 72) u86 86) u96 96),(R u127 Z2822 127),(R (R Z4846 u8 8) u72 72),(R (R (R Z1251 u72 72) u86 86) u96 96)⟩,⟨Z1768,Z3284,(R Z5208 u86 86),Z1768⟩⟩,⟨⟨(R Z348 u72 72),(R u107 Z2226 107),(R (R Z3973 u8 8) u72 72),Z6462⟩,⟨Z993,Z2522,(R (R Z4772 u8 8) u72 72),Z7585⟩,⟨Z1385,(R u90 Z2987 90),(R (R (R (R Z4866 u8 8) u72 72) u96 96) u126 126),Z1385⟩,⟨Z1876,Z3488,(R (R Z5330 u84 84) u96 96),Z1876⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u70 Z1988 70),Z3654,(R (R Z5459 u86 86) u93 93)⟩,⟨(R u16 Z577 16),(R u107 Z2270 107),(R Z4064 u86 86),Z6879⟩,⟨Z1148,Z2648,(R (R (R (R Z4797 u8 8) u72 72) u84 84) u126 126),Z7762⟩,⟨(R Z1489 u30 30),(R u45 Z3115 45),(R (R (R Z4901 u8 8) u72 72) u126 126),(R Z1489 u30 30)⟩⟩,⟨⟨(R u1 Z100 1),Z2061,Z3735,(R Z5659 u93 93)⟩,⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R Z4616 u126 126),(R Z7231 u74 74)⟩,⟨Z1197,(R u113 Z2725 113),(R (R Z4820 u8 8) u72 72),Z1197⟩,⟨(R u16 Z1631 16),(R u127 (R Z3262 u111 111) 127),(R Z5018 u96 96),(R u16 Z1631 16)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z2155,Z3861,Z5792⟩,⟨(R Z908 u26 26),(R u49 Z2505 49),(R (R (R Z4741 u8 8) u72 72) u96 96),Z7507⟩,⟨(R Z1306 u93 93),Z2840,(R (R (R Z4853 u8 8) u72 72) u93 93),(R Z1306 u93 93)⟩,⟨Z1781,(R (R Z3316 u96 96) u126 126),(R Z5217 u86 86),Z1781⟩⟩,⟨⟨(R Z481 u14 14),(R u107 Z2234 107),(R (R Z3984 u8 8) u72 72),Z6486⟩,⟨Z1001,(R u113 Z2549 113),(R (R Z4776 u8 8) u72 72),Z7636⟩,⟨Z1413,(R u43 Z3007 43),(R (R Z4877 u8 8) u72 72),Z1413⟩,⟨Z1887,Z3536,(R Z5358 u84 84),Z1887⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2018,Z3675,(R Z5494 u86 86)⟩,⟨Z599,(R u107 Z2274 107),Z4106,Z7107⟩,⟨Z1159,Z2671,(R (R (R (R Z4803 u8 8) u72 72) u86 86) u96 96),Z7839⟩,⟨Z1574,(R Z3180 u30 30),(R Z4938 u84 84),Z1574⟩⟩,⟨⟨(R u65 Z126 65),Z2077,Z3762,(R (R Z5711 u93 93) u96 96)⟩,⟨(R u16 Z784 16),(R u45 Z2334 45),(R Z4688 u126 126),(R Z7286 u74 74)⟩,⟨Z1206,Z2749,(R (R (R Z4838 u8 8) u72 72) u93 93),Z1206⟩,⟨(R u113 (R u65 Z1714 65) 113),Z3276,(R Z5196 u84 84),(R u113 (R u65 Z1714 65) 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z2202 u110 110),Z3873,Z5832⟩,⟨Z981,(R u113 Z2509 113),(R (R Z4745 u8 8) u72 72),Z7567⟩,⟨(R u94 (R u90 Z1344 90) 94),Z2866,(R (R (R (R Z4857 u8 8) u72 72) u93 93) u126 126),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u107 Z1815 107),Z3412,Z5230,(R u107 Z1815 107)⟩⟩,⟨⟨(R u43 Z522 43),(R (R u107 Z2241 107) u111 111),(R (R (R Z4008 u8 8) u72 72) u93 93),Z6779⟩,⟨Z1008,(R u113 Z2554 113),(R (R Z4780 u8 8) u72 72),Z7644⟩,⟨Z1422,Z3052,(R (R (R Z4881 u8 8) u72 72) u126 126),Z1422⟩,⟨Z1939,Z3596,(R (R Z5376 u84 84) u96 96),Z1939⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2049,Z3708,(R (R Z5532 u93 93) u96 96)⟩,⟨(R Z615 u74 74),(R u107 Z2278 107),(R Z4348 u86 86),Z7114⟩,⟨Z1164,(R u49 Z2688 49),(R (R (R Z4808 u8 8) u72 72) u86 86),Z1164⟩,⟨Z1580,(R Z3184 u30 30),(R Z4960 u86 86),Z1580⟩⟩,⟨⟨Z161,Z2086,Z3823,(R Z5758 u96 96)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u45 (R u43 Z2393 43) 45),Z4712,Z7426⟩,⟨Z1216,(R (R Z2784 u86 86) u126 126),(R (R Z4842 u8 8) u72 72),Z1216⟩,⟨Z1742,Z3280,(R Z5203 u84 84),Z1742⟩⟩,⟨⟨Z300,(R u43 Z2213 43),Z3877,(R Z6186 u74 74)⟩,⟨(R Z986 u84 84),(R u113 Z2516 113),(R (R (R Z4749 u8 8) u72 72) u126 126),Z7573⟩,⟨Z1360,Z2958,(R (R (R Z4862 u8 8) u72 72) u96 96),Z1360⟩,⟨Z1858,Z3420,Z5281,Z1858⟩⟩,⟨⟨(R u107 Z545 107),(R u43 Z2245 43),(R (R Z4024 u8 8) u72 72),Z6801⟩,⟨(R (R Z1090 u86 86) u93 93),(R u113 Z2614 113),(R (R (R Z4787 u8 8) u72 72) u84 84),Z7662⟩,⟨Z1433,Z3077,(R (R Z4890 u8 8) u72 72),Z1433⟩,⟨(R Z1965 u6 6),Z3616,(R Z5382 u84 84),(R Z1965 u6 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1981,Z3637,(R Z5426 u86 86)⟩,⟨(R u107 Z557 107),(R u43 Z2250 43),(R (R Z4040 u8 8) u72 72),Z6824⟩,⟨Z1102,Z2645,(R (R (R Z4794 u8 8) u72 72) u84 84),Z7683⟩,⟨Z1477,Z3102,(R (R (R Z4896 u8 8) u72 72) u126 126),Z1477⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z2055,Z3719,(R Z5546 u96 96)⟩,⟨(R u16 Z732 16),(R u45 Z2311 45),Z4604,(R Z7217 u74 74)⟩,⟨Z1191,(R u113 Z2718 113),(R (R (R Z4815 u8 8) u72 72) u93 93),Z1191⟩,⟨(R u127 Z1617 127),(R u127 Z3252 127),(R Z5008 u93 93),(R u127 Z1617 127)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R u45 (R u43 Z2103 43) 45),Z3854,(R Z5775 u96 96)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R Z4737 u8 8) u72 72),Z7489⟩,⟨(R (R (R (R Z1253 u72 72) u84 84) u86 86) u96 96),(R u127 Z2828 127),(R (R (R Z4847 u8 8) u72 72) u126 126),(R (R (R (R Z1253 u72 72) u84 84) u86 86) u96 96)⟩,⟨Z1775,(R u127 Z3295 127),(R (R Z5211 u86 86) u93 93),Z1775⟩⟩,⟨⟨(R Z349 u72 72),(R u107 Z2228 107),(R (R Z3974 u8 8) u72 72),Z6466⟩,⟨Z995,(R u49 Z2526 49),(R (R (R Z4773 u8 8) u72 72) u93 93),Z7628⟩,⟨Z1409,(R u90 Z2988 90),(R (R Z4870 u8 8) u72 72),Z1409⟩,⟨Z1879,Z3493,(R Z5335 u84 84),Z1879⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1990 u110 110),Z3656,(R Z5477 u86 86)⟩,⟨Z579,(R u107 Z2271 107),(R Z4082 u96 96),Z7070⟩,⟨Z1150,Z2651,(R (R (R Z4799 u8 8) u72 72) u86 86),Z7765⟩,⟨(R Z1490 u30 30),(R u127 (R u109 Z3143 109) 127),(R Z4922 u86 86),(R Z1490 u30 30)⟩⟩,⟨⟨(R u65 Z115 65),Z2063,Z3739,(R Z5666 u96 96)⟩,⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R u45 Z2330 45),Z4640,(R Z7233 u74 74)⟩,⟨Z1198,(R u113 Z2726 113),(R (R Z4821 u8 8) u72 72),Z1198⟩,⟨(R Z1647 u30 30),(R u127 (R Z3263 u111 111) 127),Z5023,(R Z1647 u30 30)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z2175,Z3863,Z5793⟩,⟨(R (R Z932 u84 84) u86 86),(R u113 Z2506 113),(R (R Z4742 u8 8) u72 72),Z7509⟩,⟨(R u94 (R u90 Z1334 90) 94),Z2841,(R (R (R Z4854 u8 8) u72 72) u93 93),(R u94 (R u90 Z1334 90) 94)⟩,⟨Z1784,Z3317,Z5223,Z1784⟩⟩,⟨⟨(R Z483 u26 26),(R u107 Z2238 107),(R (R (R Z3990 u8 8) u72 72) u86 86),Z6490⟩,⟨Z1002,(R u113 Z2551 113),(R (R Z4777 u8 8) u72 72),Z7638⟩,⟨Z1418,(R u43 Z3009 43),(R (R Z4878 u8 8) u72 72),Z1418⟩,⟨Z1890,Z3559,(R (R Z5361 u84 84) u126 126),Z1890⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2025,Z3677,(R Z5503 u86 86)⟩,⟨(R (R Z612 u74 74) u80 80),(R u107 Z2275 107),Z4108,Z7108⟩,⟨Z1160,Z2675,(R (R (R Z4804 u8 8) u72 72) u86 86),Z7848⟩,⟨Z1575,(R Z3181 u30 30),(R Z4952 u86 86),Z1575⟩⟩,⟨⟨(R u65 Z128 65),Z2078,Z3763,(R (R Z5712 u93 93) u96 96)⟩,⟨(R u16 Z787 16),(R u45 Z2335 45),Z4696,Z7399⟩,⟨Z1210,Z2750,(R (R (R Z4839 u8 8) u72 72) u96 96),Z1210⟩,⟨(R u113 (R u65 Z1720 65) 113),Z3277,(R (R Z5197 u84 84) u93 93),(R u113 (R u65 Z1720 65) 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z2203 u74 74) u110 110),Z3874,(R Z5860 u126 126)⟩,⟨(R Z983 u84 84),(R u113 Z2512 113),(R (R Z4746 u8 8) u72 72),Z7568⟩,⟨(R u94 (R u90 Z1346 90) 94),Z2887,(R (R (R Z4859 u8 8) u72 72) u96 96),(R u94 (R u90 Z1346 90) 94)⟩,⟨Z1837,Z3415,(R Z5247 u93 93),Z1837⟩⟩,⟨⟨(R u43 Z531 43),Z2242,(R (R (R Z4010 u8 8) u72 72) u96 96),Z6781⟩,⟨Z1044,(R u113 Z2556 113),(R (R Z4781 u8 8) u72 72),Z7648⟩,⟨Z1423,Z3073,(R (R Z4883 u8 8) u72 72),Z1423⟩,⟨Z1943,Z3613,(R (R Z5377 u84 84) u96 96),Z1943⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2050,Z3710,(R Z5537 u93 93)⟩,⟨(R Z616 u80 80),(R u45 Z2300 45),(R Z4360 u86 86),Z7115⟩,⟨Z1165,(R u49 Z2694 49),(R (R (R Z4809 u8 8) u72 72) u86 86),Z1165⟩,⟨Z1584,(R u127 Z3238 127),(R Z4961 u86 86),Z1584⟩⟩,⟨⟨Z176,Z2089,Z3828,(R Z5763 u96 96)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u45 (R u43 Z2395 43) 45),(R Z4716 u126 126),Z7429⟩,⟨Z1219,(R (R Z2786 u86 86) u126 126),(R (R Z4843 u8 8) u72 72),Z1219⟩,⟨Z1745,Z3281,(R Z5204 u84 84),Z1745⟩⟩,⟨⟨Z340,(R u43 Z2214 43),Z3878,Z6302⟩,⟨Z990,(R u113 Z2518 113),(R (R (R Z4768 u8 8) u72 72) u84 84),Z7574⟩,⟨Z1371,Z2960,(R (R (R Z4863 u8 8) u72 72) u96 96),Z1371⟩,⟨Z1862,Z3434,Z5282,Z1862⟩⟩,⟨⟨(R u107 Z547 107),(R u43 Z2246 43),(R (R Z4030 u8 8) u72 72),Z6806⟩,⟨(R (R Z1093 u86 86) u93 93),(R u113 Z2616 113),(R (R (R (R Z4789 u8 8) u72 72) u84 84) u96 96),Z7663⟩,⟨(R u90 Z1442 90),Z3078,(R (R Z4891 u8 8) u72 72),(R u90 Z1442 90)⟩,⟨(R Z1967 u6 6),Z3617,(R Z5393 u84 84),(R Z1967 u6 6)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12443 ok12443)
