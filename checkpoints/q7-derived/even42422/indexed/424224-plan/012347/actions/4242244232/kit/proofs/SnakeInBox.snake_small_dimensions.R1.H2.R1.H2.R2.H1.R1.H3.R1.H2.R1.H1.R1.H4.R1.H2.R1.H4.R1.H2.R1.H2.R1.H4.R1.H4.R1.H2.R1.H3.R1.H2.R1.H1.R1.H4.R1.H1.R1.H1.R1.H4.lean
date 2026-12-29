import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s28986 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 200005) (lf 3589) (lf 3589)) (node (lf 20003) (lf 27688737816) (lf 20003) (lf 20003)) (node (lf 5840189336398889988) (lf 15348110221354) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124611) (lf 8386822127777830) (lf 124611) (lf 124611))) (node (node (lf 4758337232222555140) (lf 213919) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 15966585310344) (lf 8739764289181726) (lf 15966585310344) (lf 15966585310344)) (node (lf 28105348749) (lf 8317823746088968) (lf 28105348749) (lf 28105348749)) (lf 62773995)) (node (node (lf 74257) (lf 99884) (lf 74257) (lf 74257)) (node (lf 25950507665) (lf 15418957791284) (lf 25950507665) (lf 25950507665)) (node (lf 124627) (lf 6626363338413070) (lf 124627) (lf 124627)) (lf 64868023)) (node (node (lf 14430743) (lf 17474107496464) (lf 14430743) (lf 14430743)) (node (lf 25416259227) (lf 28507678796) (lf 25416259227) (lf 25416259227)) (node (lf 38427) (lf 12942120613930) (lf 38427) (lf 38427)) (lf 198921))) (node (node (node (lf 99979) (lf 215375) (lf 99979) (lf 99979)) (node (lf 30644978820) (lf 17477328719900) (lf 30644978820) (lf 30644978820)) (node (lf 52792967) (lf 16246163167282) (lf 52792967) (lf 52792967)) (node (lf 64344805) (lf 8600952555753514) (lf 64344805) (lf 64344805))) (node (node (lf 7048438653193348) (lf 42803216) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14641550885) (lf 7261197358891048) (lf 14641550885) (lf 14641550885)) (node (lf 8318658068973708) (lf 11428944694284) (lf 8318658068973708) (lf 8318658068973708)) (lf 62248653)) (node (node (lf 19499129481) (lf 13770116599866) (lf 19499129481) (lf 19499129481)) (node (lf 8201201189) (lf 66649140) (lf 8201201189) (lf 8201201189)) (node (lf 42567) (lf 16376749153300) (lf 42567) (lf 42567)) (lf 33484296408)) (node (node (lf 29165431433) (lf 27418204176) (lf 29165431433) (lf 29165431433)) (node (lf 8740166173) (lf 33344778336) (lf 8740166173) (lf 8740166173)) (node (lf 8811378329097370) (lf 16791485081650) (lf 8811378329097370) (lf 8811378329097370)) (lf 198933))) (node (node (node (lf 39129733) (lf 207763) (lf 39129733) (lf 39129733)) (node (lf 5513169417) (lf 14182002491420) (lf 5513169417) (lf 5513169417)) (node (lf 31325523593) (lf 11014210853896) (lf 31325523593) (lf 31325523593)) (node (lf 61198023) (lf 8597929972496434) (lf 61198023) (lf 61198023))) (node (node (lf 72205) (lf 51144732) (lf 72205) (lf 72205)) (node (lf 46487183) (lf 27400366124) (lf 46487183) (lf 46487183)) (node (lf 8389164252630158) (lf 6626088192068620) (lf 8389164252630158) (lf 8389164252630158)) (lf 30729779)) (node (node (lf 6203464102779016) (lf 51216448) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 16929599868054) (lf 8738943413551162) (lf 16929599868054) (lf 16929599868054)) (node (lf 126663) (lf 8315626333429780) (lf 126663) (lf 126663)) (lf 64346845)) (node (node (lf 12803069781130) (lf 6555171302161432) (lf 12803069781130) (lf 12803069781130)) (node (lf 95927) (lf 29972569102) (lf 95927) (lf 95927)) (node (lf 48671) (lf 6626091413294116) (lf 48671) (lf 48671)) (lf 220447))) (node (node (node (lf 43848327) (lf 203117) (lf 43848327) (lf 43848327)) (node (lf 14105727497) (lf 22590017566) (lf 14105727497) (lf 14105727497)) (node (lf 20747787) (lf 6625950216243208) (lf 20747787) (lf 20747787)) (lf 33481412265)) (node (node (lf 27418237572) (lf 13216058474526) (lf 27418237572) (lf 27418237572)) (node (lf 62738063) (lf 17483234322476) (lf 62738063) (lf 62738063)) (node (lf 30253883081) (lf 8597237677450252) (lf 30253883081) (lf 30253883081)) (lf 33484557013)) (node (node (lf 11422413333) (lf 66684542) (lf 11422413333) (lf 11422413333)) (node (lf 17060377) (lf 8740318608402496) (lf 17060377) (lf 17060377)) (node (lf 56994505) (lf 13491071125540) (lf 56994505) (lf 56994505)) (lf 33354337)) (node (node (lf 21650813585) (lf 17062862809112) (lf 21650813585) (lf 21650813585)) (node (lf 50690737) (lf 31733923948) (lf 50690737) (lf 50690737)) (node (lf 54887) (lf 8315765919867940) (lf 54887) (lf 54887)) (lf 198961)))) (node (node (node (node (lf 4650039322884967428) (lf 209221) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 85667) (lf 30104666136) (lf 85667) (lf 85667)) (node (lf 30791799493) (lf 14526160865322) (lf 30791799493) (lf 30791799493)) (node (lf 117349) (lf 7330466860392490) (lf 117349) (lf 117349))) (node (node (lf 20573393543) (lf 219519) (lf 20573393543) (lf 20573393543)) (node (lf 10488934528992266) (lf 30106239006) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 31864494789) (lf 6624438924614668) (lf 31864494789) (lf 31864494789)) (lf 65920747)) (node (node (lf 6581132809) (lf 26222821428) (lf 6581132809) (lf 6581132809)) (node (lf 5514450355327091730) (lf 17069305270324) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 6128983214411523140) (lf 8175712672446478) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 31780457)) (node (node (lf 41759383) (lf 24465402896) (lf 41759383) (lf 41759383)) (node (lf 65894059) (lf 28508203086) (lf 65894059) (lf 65894059)) (node (lf 113363) (lf 16240655521834) (lf 113363) (lf 113363)) (lf 198925))) (node (node (node (lf 68101) (lf 212309) (lf 68101) (lf 68101)) (node (lf 10351220159693830) (lf 24441808924) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 8106588688450694) (lf 15352409923644) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62245573) (lf 8597242509288496) (lf 62245573) (lf 62245573))) (node (node (lf 3938827) (lf 26212329496) (lf 3938827) (lf 3938827)) (node (lf 8200149541) (lf 26887622696) (lf 8200149541) (lf 8200149541)) (node (lf 14918915655) (lf 13490529011724) (lf 14918915655) (lf 14918915655)) (lf 17074804303)) (node (node (lf 23794622089) (lf 15419384053818) (lf 23794622089) (lf 23794622089)) (node (lf 30702133) (lf 25817546806) (lf 30702133) (lf 30702133)) (node (lf 6165082517612825622) (lf 6274108103346196) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 130811)) (node (node (lf 14863981684872) (lf 30102568976) (lf 14863981684872) (lf 14863981684872)) (node (lf 50690747) (lf 28361953288) (lf 50690747) (lf 50690747)) (node (lf 24422989) (lf 16243071440956) (lf 24422989) (lf 24422989)) (lf 214297))) (node (node (node (lf 43326085) (lf 220075) (lf 43326085) (lf 43326085)) (node (lf 14105727527) (lf 52465692) (lf 14105727527) (lf 14105727527)) (node (lf 31325522569) (lf 6624850704607240) (lf 31325522569) (lf 31325522569)) (node (lf 62770855) (lf 8317006091683900) (lf 62770855) (lf 62770855))) (node (node (lf 10342375949) (lf 26221245468) (lf 10342375949) (lf 10342375949)) (node (lf 62743207) (lf 47737900) (lf 62743207) (lf 62743207)) (node (lf 13040393805) (lf 6907838048785420) (lf 13040393805) (lf 13040393805)) (lf 65922739)) (node (node (lf 7330465535301768) (lf 53577292) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 31747637) (lf 8739905486232634) (lf 31747637) (lf 31747637)) (node (lf 111193) (lf 8597238751192084) (lf 111193) (lf 111193)) (lf 33618516188)) (node (node (lf 9998691925767188) (lf 8947708622027800) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 130747) (lf 14522665423892) (lf 130747) (lf 130747)) (node (lf 114335) (lf 6626366291203108) (lf 114335) (lf 114335)) (lf 204069))) (node (node (node (lf 43855495) (lf 209263) (lf 43855495) (lf 43855495)) (node (lf 31317118629) (lf 41445406) (lf 31317118629) (lf 31317118629)) (node (lf 61710027) (lf 6626362533106696) (lf 61710027) (lf 61710027)) (lf 33481396905)) (node (node (lf 9505142734590982) (lf 15419376713758) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 8737020457) (lf 13768341875764) (lf 8737020457) (lf 8737020457)) (node (lf 28105347729) (lf 8316449893414924) (lf 28105347729) (lf 28105347729)) (lf 33354359)) (node (node (lf 28628560531) (lf 8736188997316624) (lf 28628560531) (lf 28628560531)) (node (lf 10985779032510488) (lf 33336389696) (lf 10985779032510488) (lf 10985779032510488)) (node (lf 65389273) (lf 16377289169956) (lf 65389273) (lf 65389273)) (lf 197891)) (node (node (lf 30241275537) (lf 7190414149841944) (lf 30241275537) (lf 30241275537)) (node (lf 25953394848) (lf 15348108648484) (lf 25953394848) (lf 25953394848)) (node (lf 118501) (lf 8175715625236516) (lf 118501) (lf 118501)) (lf 199987)))) (node (node (node (node (lf 83589) (lf 216393) (lf 83589) (lf 83589)) (node (lf 5262036981152760836) (lf 34131213336) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 7473132551373956) (lf 16383600024618) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 27576869) (lf 8315766725174314) (lf 27576869) (lf 27576869))) (node (node (lf 22722974341) (lf 26210220048) (lf 22722974341) (lf 22722974341)) (node (lf 61699755) (lf 14591099693096) (lf 61699755) (lf 61699755)) (node (lf 31867640517) (lf 6202638773266444) (lf 31867640517) (lf 31867640517)) (lf 8812479994762410)) (node (node (lf 10876099081) (lf 99892) (lf 10876099081) (lf 10876099081)) (node (lf 16655125669538) (lf 54041652) (lf 16655125669538) (lf 16655125669538)) (node (lf 32939281045) (lf 11428946791444) (lf 32939281045) (lf 32939281045)) (lf 62057)) (node (node (lf 6414433838244998) (lf 7190825392963600) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8740173365) (lf 33340059726) (lf 8740173365) (lf 8740173365)) (node (lf 114379) (lf 13492681738288) (lf 114379) (lf 114379)) (lf 206095))) (node (node (node (lf 18092549) (lf 210263) (lf 18092549) (lf 18092549)) (node (lf 44387975) (lf 33317480476) (lf 44387975) (lf 44387975)) (node (lf 14112033289) (lf 16385215355964) (lf 14112033289) (lf 14112033289)) (node (lf 60132005) (lf 8316454725253168) (lf 60132005) (lf 60132005))) (node (node (lf 11279883) (lf 14590446446616) (lf 11279883) (lf 11279883)) (node (lf 14645748269) (lf 28498241576) (lf 14645748269) (lf 14645748269)) (node (lf 6020121941324106766) (lf 5992632050796556) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 66969323)) (node (node (lf 28089588361) (lf 14044585826368) (lf 28089588361) (lf 28089588361)) (node (lf 15719492133) (lf 27696602166) (lf 15719492133) (lf 15719492133)) (node (lf 126681) (lf 6626089265810452) (lf 126681) (lf 126681)) (lf 66975475)) (node (node (lf 8141339) (lf 20414740504) (lf 8141339) (lf 8141339)) (node (lf 50689695) (lf 14521858017292) (lf 50689695) (lf 50689695)) (node (lf 59095757) (lf 15969267273796) (lf 59095757) (lf 59095757)) (lf 217373))) (node (node (node (lf 51726981) (lf 207203) (lf 51726981) (lf 51726981)) (node (lf 12866085) (lf 17069842143260) (lf 12866085) (lf 12866085)) (node (lf 8177645701663940) (lf 11703821554696) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 119401) (lf 8388199470112828) (lf 119401) (lf 119401))) (node (node (lf 4830535840238408708) (lf 27691621404) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 87719) (lf 52465708) (lf 87719) (lf 87719)) (node (lf 13040393745) (lf 6274931663331340) (lf 13040393745) (lf 13040393745)) (lf 13096848487663668)) (node (node (lf 39660179) (lf 55658068) (lf 39660179) (lf 39660179)) (node (lf 14438937) (lf 34140126266) (lf 14438937) (lf 14438937)) (node (lf 23374361) (lf 8386819711858708) (lf 23374361) (lf 23374361)) (lf 17212680288444)) (node (node (lf 81439) (lf 14588952205336) (lf 81439) (lf 81439)) (node (lf 66940575) (lf 28363014180) (lf 66940575) (lf 66940575)) (node (lf 30255981217) (lf 8596691142857764) (lf 30255981217) (lf 30255981217)) (lf 200999))) (node (node (node (lf 9802355207) (lf 202101) (lf 9802355207) (lf 9802355207)) (node (lf 23800924809) (lf 25005945886) (lf 23800924809) (lf 23800924809)) (node (lf 10891856397) (lf 7330599735944200) (lf 10891856397) (lf 10891856397)) (lf 17073763356840)) (node (node (lf 27821153927) (lf 12529536101416) (lf 27821153927) (lf 27821153927)) (node (lf 10700453749739536) (lf 47737908) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 14390073069712) (lf 6624851509913614) (lf 14390073069712) (lf 14390073069712)) (lf 65400563)) (node (node (lf 28494080658) (lf 37763088) (lf 28494080658) (lf 28494080658)) (node (lf 11056284680606746) (lf 8739907365280840) (lf 11056284680606746) (lf 11056284680606746)) (node (lf 65385113) (lf 12254388970534) (lf 65385113) (lf 65385113)) (lf 201987)) (node (node (lf 30249665177) (lf 7472301445513240) (lf 30249665177) (lf 30249665177)) (node (lf 104131) (lf 15349719267364) (lf 104131) (lf 104131)) (node (lf 117411) (lf 8601226628356132) (lf 117411) (lf 117411)) (lf 212283)))) (node (node (node (node (lf 83591) (lf 216397) (lf 83591) (lf 83591)) (node (lf 5263726381305709572) (lf 13216704909340) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 101959) (lf 14525088692272) (lf 101959) (lf 101959)) (node (lf 30722629) (lf 8175716430542890) (lf 30722629) (lf 30722629))) (node (node (lf 27022140041) (lf 13216054804496) (lf 27022140041) (lf 27022140041)) (node (lf 6588487181) (lf 7893828866436136) (lf 6588487181) (lf 6588487181)) (node (lf 8318658068976836) (lf 7328538688497676) (lf 8318658068976836) (lf 8318658068976836)) (lf 12814616116631596)) (node (node (lf 9575649051678728) (lf 47793718) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 16017971) (lf 17483234322484) (lf 16017971) (lf 16017971)) (node (lf 8599858840176788) (lf 12940775290900) (lf 8599858840176788) (lf 8599858840176788)) (lf 33484826856)) (node (node (lf 9857674860046344) (lf 8950044010512400) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8202775069) (lf 8952252160589908) (lf 8202775069) (lf 8202775069)) (node (lf 108187) (lf 16791216646192) (lf 108187) (lf 108187)) (lf 216337))) (node (node (node (lf 9710085) (lf 212315) (lf 9710085) (lf 9710085)) (node (lf 8104935117636742) (lf 17066889341980) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 5912387943877872648) (lf 5779876012365832) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 31252071) (lf 8600953361059888) (lf 31252071) (lf 31252071))) (node (node (lf 53287563) (lf 51195928) (lf 53287563) (lf 53287563)) (node (lf 14641547789) (lf 8741140020903976) (lf 14641547789) (lf 14641547789)) (node (lf 32132402831) (lf 7329638200133644) (lf 32132402831) (lf 32132402831)) (lf 62770895)) (node (node (lf 23798817417) (lf 15419385626688) (lf 23798817417) (lf 23798817417)) (node (lf 14444071) (lf 8952248134058038) (lf 14444071) (lf 14444071)) (node (lf 108183) (lf 8315214016566292) (lf 108183) (lf 108183)) (lf 65918651)) (node (node (lf 15482395) (lf 15413589063704) (lf 15482395) (lf 15482395)) (node (lf 66945719) (lf 15348102357004) (lf 66945719) (lf 66945719)) (node (lf 113357) (lf 16248977021032) (lf 113357) (lf 113357)) (lf 213279))) (node (node (node (lf 10231303) (lf 207209) (lf 10231303) (lf 10231303)) (node (lf 27546149) (lf 55617564) (lf 27546149) (lf 27546149)) (node (lf 8177645701663880) (lf 14315161690120) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 6489412817325690920) (lf 8390123615475772) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 14038137640068) (lf 83484) (lf 14038137640068) (lf 14038137640068)) (node (lf 122539) (lf 54041644) (lf 122539) (lf 122539)) (node (lf 13040390673) (lf 8315625259687948) (lf 13040390673) (lf 13040390673)) (lf 33484564181)) (node (node (lf 47003283) (lf 58820192) (lf 47003283) (lf 47003283)) (node (lf 17066521) (lf 27430787136) (lf 17066521) (lf 17066521)) (node (lf 31765065) (lf 11704364717092) (lf 31765065) (lf 31765065)) (lf 17077956207)) (node (node (lf 19666394950670) (lf 13214557431832) (lf 19666394950670) (lf 19666394950670)) (node (lf 17070641) (lf 29976772656) (lf 17070641) (lf 17070641)) (node (lf 15491736379552) (lf 8174890991509540) (lf 15491736379552) (lf 15491736379552)) (lf 197931))) (node (node (node (lf 9808650761) (lf 215971) (lf 9808650761) (lf 9808650761)) (node (lf 12117354301576) (lf 25811255326) (lf 12117354301576) (lf 12117354301576)) (node (lf 5984585725245949964) (lf 8316449356544008) (lf 5984585725245949964) (lf 5984585725245949964)) (lf 28628523)) (node (node (lf 27824823947) (lf 51144748) (lf 27824823947) (lf 27824823947)) (node (lf 10700453749739536) (lf 48788532) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 43603) (lf 12116139991054) (lf 43603) (lf 43603)) (lf 66973427)) (node (node (lf 77335) (lf 22586347536) (lf 77335) (lf 77335)) (node (lf 65895099) (lf 33338486856) (lf 65895099) (lf 65895099)) (node (lf 47643) (lf 16240118650918) (lf 47643) (lf 47643)) (lf 208131)) (node (node (lf 15418974878872) (lf 8739488605966360) (lf 15418974878872) (lf 15418974878872)) (node (lf 13578312261) (lf 16797525927972) (lf 13578312261) (lf 13578312261)) (node (lf 118435) (lf 6909078489036838) (lf 118435) (lf 118435)) (lf 205117))))) (node (node (node (node (node (lf 5637) (lf 202053) (lf 5637) (lf 5637)) (node (lf 22051) (lf 7895888303269912) (lf 22051) (lf 22051)) (node (lf 5840189336935760900) (lf 14523744937002) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 124579) (lf 6274935689863210) (lf 124579) (lf 124579))) (node (node (lf 4758337233296296964) (lf 210303) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 15966585309320) (lf 27690310686) (lf 15966585309320) (lf 15966585309320)) (node (lf 31863445189) (lf 8388192490790920) (lf 31863445189) (lf 31863445189)) (lf 65919723)) (node (node (lf 2285640201) (lf 34134096940) (lf 2285640201) (lf 2285640201)) (node (lf 25816289424) (lf 50364468) (lf 25816289424) (lf 25816289424)) (node (lf 108179) (lf 6626775655276558) (lf 108179) (lf 108179)) (lf 8953906156129462)) (node (node (lf 8138247) (lf 13213483690000) (lf 8138247) (lf 8138247)) (node (lf 33738290859) (lf 30118297676) (lf 33738290859) (lf 33738290859)) (node (lf 63003) (lf 13491876431914) (lf 63003) (lf 63003)) (lf 201993))) (node (node (node (lf 83603) (lf 216399) (lf 83603) (lf 83603)) (node (lf 85543) (lf 22556) (lf 85543) (lf 85543)) (node (lf 60661447) (lf 16247773780018) (lf 60661447) (lf 60661447)) (node (lf 61196997) (lf 8601227433662506) (lf 61196997) (lf 61196997))) (node (node (lf 7048439726935172) (lf 51191824) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8199099917) (lf 7472303592996904) (lf 8199099917) (lf 8199099917)) (node (lf 106063) (lf 11703822603276) (lf 106063) (lf 106063)) (lf 62245581)) (node (node (lf 21647138445) (lf 14044994508858) (lf 21647138445) (lf 21647138445)) (node (lf 15717393957) (lf 25012237366) (lf 15717393957) (lf 15717393957)) (node (lf 42519) (lf 16789066016788) (lf 42519) (lf 42519)) (lf 128635)) (node (node (lf 29167530633) (lf 8739762410133520) (lf 29167530633) (lf 29167530633)) (node (lf 8201198109) (lf 34150087776) (lf 8201198109) (lf 8201198109)) (node (lf 25475669) (lf 13494292351036) (lf 25475669) (lf 25475669)) (lf 205077))) (node (node (node (lf 43324037) (lf 211297) (lf 43324037) (lf 43324037)) (node (lf 14103629349) (lf 14594320924700) (lf 14103629349) (lf 14103629349)) (node (lf 31327621829) (lf 6624438387743752) (lf 31327621829) (lf 31327621829)) (node (lf 61197991) (lf 8601228507404338) (lf 61197991) (lf 61197991))) (node (node (lf 3896777227) (lf 24470383644) (lf 3896777227) (lf 3896777227)) (node (lf 62743211) (lf 28476205100) (lf 62743211) (lf 62743211)) (node (lf 8389164117101710) (lf 6204150601765900) (lf 8389164117101710) (lf 8389164117101710)) (lf 64875251)) (node (node (lf 7330463521249416) (lf 52528712) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 17067573) (lf 26892341306) (lf 17067573) (lf 17067573)) (node (lf 102039) (lf 8597101312237588) (lf 102039) (lf 102039)) (lf 64346813)) (node (node (lf 8194894349) (lf 6766277536267288) (lf 8194894349) (lf 8194894349)) (node (lf 49114783) (lf 14522663851022) (lf 49114783) (lf 49114783)) (node (lf 115423) (lf 8174203796737060) (lf 115423) (lf 115423)) (lf 198949))) (node (node (node (lf 52236935) (lf 209261) (lf 52236935) (lf 52236935)) (node (lf 27546121) (lf 41441310) (lf 27546121) (lf 27546121)) (node (lf 54368971) (lf 7329637663262728) (lf 54368971) (lf 54368971)) (lf 31333388969)) (node (node (lf 73231) (lf 13426109218846) (lf 73231) (lf 73231)) (node (lf 122511) (lf 58769452) (lf 122511) (lf 122511)) (node (lf 28105872017) (lf 6909074999375884) (lf 28105872017) (lf 28105872017)) (lf 64342741)) (node (node (lf 11422415381) (lf 10464695169040) (lf 11422415381) (lf 11422415381)) (node (lf 31752729) (lf 8951424842508352) (lf 31752729) (lf 31752729)) (node (lf 65385173) (lf 14315704852516) (lf 65385173) (lf 65385173)) (lf 33354305)) (node (node (lf 25946308249) (lf 24467500056) (lf 25946308249) (lf 25946308249)) (node (lf 50690721) (lf 14522669618212) (lf 50690721) (lf 50690721)) (node (lf 58983) (lf 8597240898675748) (lf 58983) (lf 58983)) (lf 201009)))) (node (node (node (node (lf 69253) (lf 211273) (lf 69253) (lf 69253)) (node (lf 87715) (lf 8741137873420312) (lf 87715) (lf 87715)) (node (lf 28641168005) (lf 14527771484202) (lf 28641168005) (lf 28641168005)) (node (lf 28627557) (lf 8174891796815914) (lf 28627557) (lf 28627557))) (node (node (lf 22722974343) (lf 221567) (lf 22722974343) (lf 22722974343)) (node (lf 10492234943190562) (lf 33327476766) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 28105345677) (lf 11015017211916) (lf 28105345677) (lf 28105345677)) (lf 62772907)) (node (node (lf 10876100105) (lf 28505319476) (lf 10876100105) (lf 10876100105)) (node (lf 5516420680164066322) (lf 53516340) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 6128138514200037396) (lf 8316450161850382) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 31779433)) (node (node (lf 40185479) (lf 25002275856) (lf 40185479) (lf 40185479)) (node (lf 33737762475) (lf 8951426721556558) (lf 33737762475) (lf 33737762475)) (node (lf 113355) (lf 16790411339818) (lf 113355) (lf 113355)) (lf 203021))) (node (node (node (lf 3412485) (lf 214357) (lf 3412485) (lf 3412485)) (node (lf 5299825683971458054) (lf 24979728412) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 102985) (lf 15971287879740) (lf 102985) (lf 102985)) (node (lf 62245541) (lf 6909079831214128) (lf 62245541) (lf 62245541))) (node (node (lf 11278859) (lf 13424765463576) (lf 11278859) (lf 11278859)) (node (lf 6588484109) (lf 8739490753450024) (lf 6588484109) (lf 6588484109)) (node (lf 14918915599) (lf 15964430192652) (lf 14918915599) (lf 14918915599)) (lf 25168269071462)) (node (node (lf 28093784719) (lf 51213370) (lf 28093784719) (lf 28093784719)) (node (lf 13912597) (lf 8738942876680246) (lf 13912597) (lf 13912597)) (node (lf 111315) (lf 6625951826855956) (lf 111315) (lf 111315)) (lf 128755)) (node (node (lf 14864921996424) (lf 33323806736) (lf 14864921996424) (lf 14864921996424)) (node (lf 50428602) (lf 14522662278152) (lf 50428602) (lf 50428602)) (node (lf 24422941) (lf 16380510395452) (lf 24422941) (lf 24422941)) (lf 211229))) (node (node (node (lf 51714693) (lf 221537) (lf 51714693) (lf 51714693)) (node (lf 10767881) (lf 17069305270300) (lf 10767881) (lf 10767881)) (node (lf 31329723081) (lf 7328538151626760) (lf 31329723081) (lf 31329723081)) (node (lf 64868007) (lf 8387374836385852) (lf 64868007) (lf 64868007))) (node (node (lf 10346570253) (lf 26222821404) (lf 10346570253) (lf 10346570253)) (node (lf 90767) (lf 17479207775276) (lf 90767) (lf 90767)) (node (lf 10892384785) (lf 7330050516997132) (lf 10892384785) (lf 10892384785)) (lf 8813030826419378)) (node (node (lf 75283) (lf 14596220692558) (lf 75283) (lf 75283)) (node (lf 17067561) (lf 28502960186) (lf 17067561) (lf 17067561)) (node (lf 25473621) (lf 6909076073117716) (lf 25473621) (lf 25473621)) (lf 33618516156)) (node (node (lf 9998691925767180) (lf 11565286838296) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 66942623) (lf 14523470733332) (lf 66942623) (lf 66942623)) (node (lf 115297) (lf 7330053738222628) (lf 115297) (lf 115297)) (lf 207141))) (node (node (node (lf 52252295) (lf 218023) (lf 52252295) (lf 52252295)) (node (lf 23800925833) (lf 17063668115486) (lf 23800925833) (lf 23800925833)) (node (lf 54367883) (lf 7330049980126216) (lf 54367883) (lf 54367883)) (lf 17073763371208)) (node (node (lf 21378702987) (lf 42810398) (lf 21378702987) (lf 21378702987)) (node (lf 6588486161) (lf 14043220831284) (lf 6588486161) (lf 6588486161)) (node (lf 30253882001) (lf 8386818638116876) (lf 30253882001) (lf 30253882001)) (lf 31780407)) (node (node (lf 28628560517) (lf 10877012555792) (lf 28628560517) (lf 28628560517)) (node (lf 95803) (lf 34141699136) (lf 95803) (lf 95803)) (node (lf 59093657) (lf 16789606033444) (lf 59093657) (lf 59093657)) (lf 199555)) (node (node (lf 30249665183) (lf 7471889128649752) (lf 30249665183) (lf 30249665183)) (node (lf 35395) (lf 14523743364132) (lf 35395) (lf 35395)) (node (lf 120549) (lf 8316453114640420) (lf 120549) (lf 120549)) (lf 202041)))) (node (node (node (node (lf 99973) (lf 211277) (lf 99973) (lf 99973)) (node (lf 5263726381306497570) (lf 14589757504540) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8036082504795268) (lf 16795916888106) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 30726757) (lf 8597241703982122) (lf 30726757) (lf 30726757))) (node (node (lf 27022135941) (lf 13421542128656) (lf 27022135941) (lf 27022135941)) (node (lf 16105366963338) (lf 15415736559656) (lf 16105366963338) (lf 16105366963338)) (node (lf 29715958413) (lf 6273007517968396) (lf 29715958413) (lf 29715958413)) (lf 121453)) (node (node (lf 10884489741) (lf 13426115510326) (lf 10884489741) (lf 10884489741)) (node (lf 16654588003474) (lf 15421642156084) (lf 16654588003474) (lf 16654588003474)) (node (lf 8600134121530564) (lf 11703824700436) (lf 8600134121530564) (lf 8600134121530564)) (lf 33485089513)) (node (node (lf 78361) (lf 7261194137665552) (lf 78361) (lf 78361)) (node (lf 8740173357) (lf 34145369166) (lf 8740173357) (lf 8740173357)) (node (lf 128735) (lf 14317315465264) (lf 128735) (lf 128735)) (lf 211217))) (node (node (node (lf 5511685) (lf 214359) (lf 5511685) (lf 5511685)) (node (lf 60641959) (lf 13218583964700) (lf 60641959) (lf 60641959)) (node (lf 14114132489) (lf 16799283079276) (lf 14114132489) (lf 14114132489)) (node (lf 118375) (lf 8386823469955120) (lf 118375) (lf 118375))) (node (node (lf 37558923) (lf 14594741413912) (lf 37558923) (lf 37558923)) (node (lf 14642600461) (lf 8740315387177000) (lf 14642600461) (lf 14642600461)) (node (lf 6020685853485732878) (lf 6203738284902412) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 62772943)) (node (node (lf 23798817421) (lf 14044996081728) (lf 23798817421) (lf 23798817421)) (node (lf 15719492117) (lf 28501911606) (lf 15719492117) (lf 15719492117)) (node (lf 111255) (lf 6204151675507732) (lf 111255) (lf 111255)) (lf 66975467)) (node (node (lf 7616019) (lf 12527360030744) (lf 7616019) (lf 7616019)) (node (lf 66945723) (lf 15346491738124) (lf 66945723) (lf 66945723)) (node (lf 115421) (lf 16244145182788) (lf 115421) (lf 115421)) (lf 218397))) (node (node (node (lf 6907426824589445) (lf 199017) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 6587435529) (lf 14596199980060) (lf 6587435529) (lf 6587435529)) (node (lf 7614145052117128) (lf 12116138418184) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16267907625) (lf 8319479992864828) (lf 16267907625) (lf 16267907625))) (node (node (lf 27552717451) (lf 28496930844) (lf 27552717451) (lf 27552717451)) (node (lf 44912271) (lf 17481623703596) (lf 44912271) (lf 44912271)) (node (lf 13040392777) (lf 6626775386841100) (lf 13040392777) (lf 13040392777)) (lf 6705586425683814452)) (node (node (lf 40708755) (lf 55674452) (lf 40708755) (lf 40708755)) (node (lf 31747625) (lf 7191381591232576) (lf 31747625) (lf 31747625)) (node (lf 25473609) (lf 8597925945964564) (lf 25473609) (lf 25473609)) (lf 32811104444)) (node (node (lf 10069194215795726) (lf 15413589071896) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 130719) (lf 29973626916) (lf 130719) (lf 130719)) (node (lf 15491736383696) (lf 6274934884556836) (lf 15491736383696) (lf 15491736383696)) (lf 202023))) (node (node (node (lf 3359904261) (lf 205173) (lf 3359904261) (lf 3359904261)) (node (lf 31319216805) (lf 8738527338591262) (lf 31319216805) (lf 31319216805)) (node (lf 14651005453) (lf 6909074462504968) (lf 14651005453) (lf 14651005453)) (lf 17073762832552)) (node (node (lf 41755279) (lf 44123688) (lf 41755279) (lf 41755279)) (node (lf 20899323729960) (lf 17066889342004) (lf 20899323729960) (lf 20899323729960)) (node (lf 15421268400272) (lf 11291506264078) (lf 15421268400272) (lf 15421268400272)) (lf 66974455)) (node (node (lf 14588969297028) (lf 17061789054992) (lf 14588969297028) (lf 14588969297028)) (node (lf 49641139) (lf 28506630216) (lf 49641139) (lf 49641139)) (node (lf 8741146621743256) (lf 12941583743014) (lf 8741146621743256) (lf 8741146621743256)) (lf 203659)) (node (node (lf 30249665169) (lf 25809682456) (lf 30249665169) (lf 30249665169)) (node (lf 100933) (lf 16246159497252) (lf 100933) (lf 100933)) (node (lf 120551) (lf 6626366559638566) (lf 120551) (lf 120551)) (lf 215355)))) (node (node (node (node (lf 99975) (lf 221517) (lf 99975) (lf 99975)) (node (lf 22591915140) (lf 15415736553500) (lf 22591915140) (lf 22591915140)) (node (lf 20746823) (lf 15349722413104) (lf 20746823) (lf 20746823)) (node (lf 30722597) (lf 8316453919946794) (lf 30722597) (lf 30722597))) (node (node (lf 27022144137) (lf 13426105548816) (lf 27022144137) (lf 27022144137)) (node (lf 14642600491) (lf 24471694376) (lf 14642600491) (lf 14642600491)) (node (lf 7754883078391948) (lf 8313701114325004) (lf 7754883078391948) (lf 7754883078391948)) (lf 25028547090476)) (node (node (lf 9575653213215756) (lf 47744566) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 13919781) (lf 58769460) (lf 13919781) (lf 13919781)) (node (lf 8600133718083732) (lf 13490531108884) (lf 8600133718083732) (lf 8600133718083732)) (lf 33484826840)) (node (node (lf 20574972553) (lf 26881331216) (lf 20574972553) (lf 20574972553)) (node (lf 8202770973) (lf 33341632596) (lf 8202770973) (lf 8202770973)) (node (lf 128715) (lf 14317583900722) (lf 128715) (lf 128715)) (lf 220433))) (node (node (node (lf 18098693) (lf 215387) (lf 18098693) (lf 18098693)) (node (lf 86569) (lf 13219120837660) (lf 86569) (lf 86569)) (node (lf 5912387943877871624) (lf 6624300948789256) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29150759) (lf 8601228238968880) (lf 29150759) (lf 29150759))) (node (node (lf 44899979) (lf 26213891100) (lf 44899979) (lf 44899979)) (node (lf 14645746189) (lf 33330098216) (lf 14645746189) (lf 14645746189)) (node (lf 8389164252632262) (lf 8174063136557068) (lf 8389164252632262) (lf 8389164252632262)) (lf 66969295)) (node (node (lf 28093784713) (lf 50364451) (lf 28093784713) (lf 28093784713)) (node (lf 48064167) (lf 33333768246) (lf 48064167) (lf 48064167)) (node (lf 114375) (lf 8596688995374100) (lf 114375) (lf 114375)) (lf 65923821)) (node (node (lf 41760403) (lf 39860248) (lf 41760403) (lf 41760403)) (node (lf 98975) (lf 14525079255052) (lf 98975) (lf 98975)) (node (lf 49759) (lf 16798732839016) (lf 49759) (lf 49759)) (lf 215327))) (node (node (node (lf 4722237929827078151) (lf 209257) (lf 4722237929827078151) (lf 4722237929827078151)) (node (lf 14103628297) (lf 58769436) (lf 14103628297) (lf 14103628297)) (node (lf 8177645701662856) (lf 15964429144072) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 12674634408824872) (lf 8601235755161704) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 14038137640068) (lf 99868) (lf 14038137640068) (lf 14038137640068)) (node (lf 62740111) (lf 17482429013036) (lf 62740111) (lf 62740111)) (node (lf 28105874121) (lf 8597100238495756) (lf 28105874121) (lf 28105874121)) (lf 64349909)) (node (node (lf 76309) (lf 65095288) (lf 76309) (lf 76309)) (node (lf 31752757) (lf 27699223616) (lf 31752757) (lf 31752757)) (node (lf 23368217) (lf 12116681580580) (lf 23368217) (lf 23368217)) (lf 13449173917031518)) (node (node (lf 42286747) (lf 13764315342872) (lf 42286747) (lf 42286747)) (node (lf 33341) (lf 28374548560) (lf 33341) (lf 33341)) (node (lf 15491735330976) (lf 8315628480913444) (lf 15491735330976) (lf 15491735330976)) (lf 199979))) (node (node (node (lf 9808654857) (lf 199555) (lf 9808654857) (lf 9808654857)) (node (lf 15966585310372) (lf 8738939655454750) (lf 15966585310372) (lf 15966585310372)) (node (lf 5984586550283113484) (lf 8386818101245960) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 32300651)) (node (node (lf 27824823943) (lf 24470383660) (lf 27824823943) (lf 27824823943)) (node (lf 50684585) (lf 13769684058164) (lf 50684585) (lf 50684585)) (node (lf 42515) (lf 12940773718030) (lf 42515) (lf 42515)) (lf 64874167)) (node (node (lf 6565395) (lf 8737288508952592) (lf 6565395) (lf 6565395)) (node (lf 25416263339) (lf 34143796296) (lf 25416263339) (lf 25416263339)) (node (lf 42571) (lf 16789874468902) (lf 42571) (lf 42571)) (lf 209815)) (node (node (lf 15418974878864) (lf 7895338547451928) (lf 15418974878864) (lf 15418974878864)) (node (lf 11428727301) (lf 14522670142502) (lf 11428727301) (lf 11428727301)) (node (lf 124651) (lf 7331290957248550) (lf 124651) (lf 124651)) (lf 209815))))) (node (node (node (node (node (lf 34309) (lf 204101) (lf 34309) (lf 34309)) (node (lf 26147) (lf 28494047256) (lf 26147) (lf 26147)) (node (lf 28642218693) (lf 14525087119402) (lf 28642218693) (lf 28642218693)) (node (lf 100003) (lf 6626779413372970) (lf 100003) (lf 100003))) (node (node (lf 4758337233298133510) (lf 211867) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 87595) (lf 7895889108576286) (lf 87595) (lf 87595)) (node (lf 27567950477) (lf 8599298724896776) (lf 27567950477) (lf 27567950477)) (lf 62248651)) (node (node (lf 6581132813) (lf 34142485548) (lf 6581132813) (lf 6581132813)) (node (lf 91699) (lf 17068231524404) (lf 91699) (lf 91699)) (node (lf 109141) (lf 6626913094231054) (lf 109141) (lf 109141)) (lf 127609)) (node (node (lf 14433815) (lf 37775376) (lf 14433815) (lf 14433815)) (node (lf 49112747) (lf 33339535436) (lf 49112747) (lf 49112747)) (node (lf 6237280849675981850) (lf 14316510158890) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 206089))) (node (node (node (lf 99987) (lf 221519) (lf 99987) (lf 99987)) (node (lf 10347921624810502) (lf 33317476380) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 54365831) (lf 16795918985266) (lf 54365831) (lf 54365831)) (node (lf 61196965) (lf 6626917657633840) (lf 61196965) (lf 61196965))) (node (node (lf 7048439728771718) (lf 26212317208) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 14645746219) (lf 7894516061208616) (lf 14645746219) (lf 14645746219)) (node (lf 14919441995) (lf 12116139466764) (lf 14919441995) (lf 14919441995)) (lf 31871060172)) (node (node (lf 23794622093) (lf 14594750326842) (lf 23794622093) (lf 23794622093)) (node (lf 16017957) (lf 7190830493237302) (lf 16017957) (lf 16017957)) (node (lf 36375) (lf 5992633124538388) (lf 36375) (lf 36375)) (lf 33355323)) (node (node (lf 11015690987656) (lf 27686640656) (lf 11015690987656) (lf 11015690987656)) (node (lf 11122667829094444) (lf 8953903038656608) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 25475661) (lf 14318926078012) (lf 25475661) (lf 25475661)) (lf 211225))) (node (node (node (lf 51712645) (lf 213345) (lf 51712645) (lf 51712645)) (node (lf 12866087) (lf 50364444) (lf 12866087) (lf 12866087)) (node (lf 28104297097) (lf 7328125834763272) (lf 28104297097) (lf 28104297097)) (node (lf 64872167) (lf 7331843665856572) (lf 64872167) (lf 64872167))) (node (node (lf 3896777221) (lf 26220194844) (lf 3896777221) (lf 3896777221)) (node (lf 90791) (lf 26668) (lf 90791) (lf 90791)) (node (lf 107089) (lf 6274519346467852) (lf 107089) (lf 107089)) (lf 64349875)) (node (node (lf 7330465535302796) (lf 14595952257100) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 14445097) (lf 8739493169369146) (lf 14445097) (lf 14445097)) (node (lf 126615) (lf 6626913899537428) (lf 126615) (lf 126615)) (lf 64338621)) (node (node (lf 9996488740972556) (lf 7469964983286808) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 66942647) (lf 15349713500174) (lf 66942647) (lf 66942647)) (node (lf 114383) (lf 6204153822991396) (lf 114383) (lf 114383)) (lf 199973))) (node (node (node (lf 43851399) (lf 197999) (lf 43851399) (lf 43851399)) (node (lf 23800925861) (lf 13215362738206) (lf 23800925861) (lf 23800925861)) (node (lf 61709003) (lf 6626087655197704) (lf 61709003) (lf 61709003)) (lf 33481411241)) (node (node (lf 10611335695) (lf 14044987168798) (lf 10611335695) (lf 10611335695)) (node (lf 16378902432910) (lf 65073196) (lf 16378902432910) (lf 16378902432910)) (node (lf 30253883025) (lf 7331287467587596) (lf 30253883025) (lf 30253883025)) (lf 17075377129684)) (node (node (lf 4974933052512019460) (lf 10464699363344) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 31740441) (lf 30115151936) (lf 31740441) (lf 31740441)) (node (lf 56994457) (lf 15964972306468) (lf 56994457) (lf 56994457)) (lf 33342017)) (node (node (lf 30241275545) (lf 8738251655375896) (lf 30241275545) (lf 30241275545)) (node (lf 50684577) (lf 15347303339044) (lf 50684577) (lf 50684577)) (node (lf 58915) (lf 6909078220601380) (lf 58915) (lf 58915)) (lf 203057)))) (node (node (node (node (lf 71301) (lf 213321) (lf 71301) (lf 71301)) (node (lf 91811) (lf 8952244107526168) (lf 91811) (lf 91811)) (node (lf 30791801541) (lf 15971283161130) (lf 30791801541) (lf 30791801541)) (node (lf 30724709) (lf 8315629286219818) (lf 30724709) (lf 30724709))) (node (node (lf 27017941639) (lf 13420736819216) (lf 27017941639) (lf 27017941639)) (node (lf 10492233063875594) (lf 34132786206) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 29717011085) (lf 5780426305054732) (lf 29717011085) (lf 29717011085)) (lf 65918635)) (node (node (lf 10884489743) (lf 30115938356) (lf 10884489743) (lf 10884489743)) (node (lf 5516420955041973266) (lf 17069842143284) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 6128983214411523092) (lf 8386818906552334) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 62069)) (node (node (lf 48050839) (lf 8738525459543056) (lf 48050839) (lf 48050839)) (node (lf 8809037429298330) (lf 30118821966) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 128733) (lf 12255731147824) (lf 128733) (lf 128733)) (lf 197903))) (node (node (node (lf 5509637) (lf 217429) (lf 5509637) (lf 5509637)) (node (lf 10351222038742022) (lf 25786607644) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 14114132549) (lf 15972898492476) (lf 14114132549) (lf 14114132549)) (node (lf 64342725) (lf 7331292299425840) (lf 64342725) (lf 64342725))) (node (node (lf 19667467) (lf 13425302336536) (lf 19667467) (lf 19667467)) (node (lf 14642600485) (lf 27424495656) (lf 14642600485) (lf 14642600485)) (node (lf 14918913551) (lf 16239308101644) (lf 14918913551) (lf 14918913551)) (lf 25166254492750)) (node (node (lf 21647137417) (lf 13769707917376) (lf 21647137417) (lf 21647137417)) (node (lf 30698021) (lf 26891292726) (lf 30698021) (lf 30698021)) (node (lf 114393) (lf 8314801699702804) (lf 114393) (lf 114393)) (lf 128747)) (node (node (lf 14864921995400) (lf 34129116176) (lf 14864921995400) (lf 14864921995400)) (node (lf 50689719) (lf 14527762571272) (lf 50689719) (lf 50689719)) (node (lf 24418845) (lf 16792827258940) (lf 24418845) (lf 24418845)) (lf 212253))) (node (node (node (lf 43330181) (lf 197987) (lf 43330181) (lf 43330181)) (node (lf 27546151) (lf 14595931543580) (lf 27546151) (lf 27546151)) (node (lf 31327621769) (lf 11291504691208) (lf 31327621769) (lf 31327621769)) (node (lf 60657319) (lf 8177093236006972) (lf 60657319) (lf 60657319))) (node (node (lf 10346576397) (lf 27423184924) (lf 10346576397) (lf 10346576397)) (node (lf 122545) (lf 48788524) (lf 122545) (lf 122545)) (node (lf 13040393801) (lf 8315212942824460) (lf 13040393801) (lf 13040393801)) (lf 125557)) (node (node (lf 13380115) (lf 54101582) (lf 13380115) (lf 13380115)) (node (lf 17067545) (lf 30113579066) (lf 17067545) (lf 17067545)) (node (lf 23374409) (lf 8175713477752852) (lf 23374409) (lf 23374409)) (lf 33618507964)) (node (node (lf 5119330265992800268) (lf 22588444696) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 93855) (lf 16246155302932) (lf 93855) (lf 93855)) (node (lf 12391577405141072) (lf 8174478674646052) (lf 12391577405141072) (lf 12391577405141072)) (lf 208165))) (node (node (node (lf 70153) (lf 199029) (lf 70153) (lf 70153)) (node (lf 31319216807) (lf 7471615056047134) (lf 31319216807) (lf 31319216807)) (node (lf 105037) (lf 6626774849970184) (lf 105037) (lf 105037)) (lf 17073763371176)) (node (node (lf 38084235) (lf 51199006) (lf 38084235) (lf 38084235)) (node (lf 8737020433) (lf 14592978742324) (lf 8737020433) (lf 8737020433)) (node (lf 30253879953) (lf 8597924872222732) (lf 30253879953) (lf 30253879953)) (lf 33353271)) (node (node (lf 20440228996) (lf 13213483677712) (lf 20440228996) (lf 20440228996)) (node (lf 16524801587) (lf 27432884296) (lf 16524801587) (lf 16524801587)) (node (lf 65385161) (lf 11704633152550) (lf 65385161) (lf 65385161)) (lf 199939)) (node (node (lf 25946305169) (lf 25004373016) (lf 25946305169) (lf 25946305169)) (node (lf 101059) (lf 15348377084964) (lf 101059) (lf 101059)) (node (lf 124645) (lf 8386821859342372) (lf 124645) (lf 124645)) (lf 205113)))) (node (node (node (node (lf 71303) (lf 212301) (lf 71303) (lf 71303)) (node (lf 5263725831013024772) (lf 41434140) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8036632260609156) (lf 15348380230704) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 28625477) (lf 6909079025907754) (lf 28625477) (lf 28625477))) (node (node (lf 22722978441) (lf 26210232336) (lf 22722978441) (lf 22722978441)) (node (lf 6588487205) (lf 44066856) (lf 6588487205) (lf 6588487205)) (node (lf 31863442061) (lf 6624851241478156) (lf 31863442061) (lf 31863442061)) (lf 25028547102796)) (node (node (lf 10884489737) (lf 15417633194038) (lf 10884489737) (lf 10884489737)) (node (lf 16655124874386) (lf 55617588) (lf 16655124874386) (lf 16655124874386)) (node (lf 7755433910044820) (lf 12116141563924) (lf 7755433910044820) (lf 7755433910044820)) (lf 33484559065)) (node (node (lf 6565385) (lf 25807585296) (lf 6565385) (lf 6565385)) (node (lf 8740173341) (lf 30120394836) (lf 8740173341) (lf 8740173341)) (node (lf 108235) (lf 15966582919216) (lf 108235) (lf 108235)) (lf 213265))) (node (node (node (lf 9705989) (lf 221527) (lf 9705989) (lf 9705989)) (node (lf 31052354215) (lf 15417615608860) (lf 31052354215) (lf 31052354215)) (node (lf 5912387943877872708) (lf 5216926054750216) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 29151847) (lf 8597929704060976) (lf 29151847) (lf 29151847))) (node (node (lf 40704651) (lf 15415080173592) (lf 40704651) (lf 40704651)) (node (lf 8199096845) (lf 8951421621282856) (lf 8199096845) (lf 8199096845)) (node (lf 6020685853485730830) (lf 6274107029604364) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 34288291535)) (node (node (lf 28093784717) (lf 14182024780864) (lf 28093784717) (lf 28093784717)) (node (lf 15717386773) (lf 8951423500331062) (lf 15717386773) (lf 15717386773)) (node (lf 108231) (lf 6274520420209684) (lf 108231) (lf 108231)) (lf 66975419)) (node (node (lf 7616011) (lf 13214557419544) (lf 7616011) (lf 7616011)) (node (lf 98999) (lf 14522663326732) (lf 98999) (lf 98999)) (node (lf 58043085) (lf 16793901000772) (lf 58043085) (lf 58043085)) (lf 220445))) (node (node (node (lf 3936775) (lf 201065) (lf 3936775) (lf 3936775)) (node (lf 14105727525) (lf 54041628) (lf 14105727525) (lf 14105727525)) (node (lf 8177095005538440) (lf 12940772145160) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 12674634408839208) (lf 8389848737566780) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 27552717445) (lf 28505319452) (lf 27552717445) (lf 27552717445)) (node (lf 62740135) (lf 53516332) (lf 62740135) (lf 62740135)) (node (lf 10891858449) (lf 6908250365648908) (lf 10891858449) (lf 10891858449)) (lf 13096848483985460)) (node (node (lf 47000211) (lf 17483252431956) (lf 47000211) (lf 47000211)) (node (lf 31747609) (lf 26893914176) (lf 31747609) (lf 31747609)) (node (lf 31769177) (lf 8601224480872468) (lf 31769177) (lf 31769177)) (lf 130687)) (node (node (lf 19666394952726) (lf 39868440) (lf 19666394952726) (lf 19666394952726)) (node (lf 17480565746846) (lf 28364587050) (lf 17480565746846) (lf 17480565746846)) (node (lf 7931769028452512) (lf 6626778608066596) (lf 7931769028452512) (lf 7931769028452512)) (lf 207143))) (node (node (node (lf 5509489161) (lf 201079) (lf 5509489161) (lf 5509489161)) (node (lf 31317117577) (lf 7190827272011806) (lf 31317117577) (lf 31317117577)) (node (lf 14649952781) (lf 7331286930716680) (lf 14649952781) (lf 14649952781)) (lf 120427)) (node (node (lf 27824824975) (lf 51204136) (lf 27824824975) (lf 27824824975)) (node (lf 20897309151248) (lf 17479207775284) (lf 20897309151248) (lf 20897309151248)) (node (lf 15421268398224) (lf 11428945218574) (lf 15421268398224) (lf 15421268398224)) (lf 65400551)) (node (node (lf 28493292676) (lf 6766276462525456) (lf 28493292676) (lf 28493292676)) (node (lf 49641131) (lf 30117249096) (lf 49641131) (lf 49641131)) (node (lf 47699) (lf 13491339560998) (lf 47699) (lf 47699)) (lf 205711)) (node (node (lf 13215790084240) (lf 8738938850148376) (lf 13215790084240) (lf 13215790084240)) (node (lf 11428729413) (lf 16247770109988) (lf 11428729413) (lf 11428729413)) (node (lf 124647) (lf 6626778876502054) (lf 124647) (lf 124647)) (lf 219451)))) (node (node (node (node (lf 75403) (lf 210255) (lf 75403) (lf 75403)) (node (lf 30645766818) (lf 44060700) (lf 30645766818) (lf 30645766818)) (node (lf 54366919) (lf 16247773255728) (lf 54366919) (lf 54366919)) (node (lf 26511909) (lf 8386822664648746) (lf 26511909) (lf 26511909))) (node (node (lf 5921439234722948) (lf 14044983498768) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 8199099941) (lf 25008567336) (lf 8199099941) (lf 8199099941)) (node (lf 8318658068976780) (lf 8595176093132812) (lf 8318658068976780) (lf 8318658068976780)) (lf 12814616116631596)) (node (node (lf 9575653213215752) (lf 51211318) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 13919765) (lf 17484844941364) (lf 13919765) (lf 13919765)) (node (lf 45639) (lf 15964432289812) (lf 45639) (lf 45639)) (lf 17144231350488)) (node (node (lf 21649239689) (lf 8739487532224528) (lf 21649239689) (lf 21649239689)) (node (lf 8740170285) (lf 34146942036) (lf 8740170285) (lf 8740170285)) (node (lf 104091) (lf 15966851354674) (lf 104091) (lf 104091)) (lf 212243))) (node (node (node (lf 18106885) (lf 218459) (lf 18106885) (lf 18106885)) (node (lf 6587436581) (lf 48788508) (lf 6587436581) (lf 6587436581)) (node (lf 31325523653) (lf 6905775927597064) (lf 31325523653) (lf 31325523653)) (node (lf 62771943) (lf 7331292567861298) (lf 62771943) (lf 62771943))) (node (node (lf 44906123) (lf 42752028) (lf 44906123) (lf 44906123)) (node (lf 46487207) (lf 34135407656) (lf 46487207) (lf 46487207)) (node (lf 7825252091006094) (lf 8314800625960972) (lf 7825252091006094) (lf 7825252091006094)) (lf 17486886587598)) (node (node (lf 28097979017) (lf 50415168) (lf 28097979017) (lf 28097979017)) (node (lf 24608853655) (lf 34139077686) (lf 24608853655) (lf 24608853655)) (node (lf 126687) (lf 6274932737073172) (lf 126687) (lf 126687)) (lf 65923773)) (node (node (lf 41760395) (lf 17062862796824) (lf 41760395) (lf 41760395)) (node (lf 130753) (lf 15349712975884) (lf 130753) (lf 130753)) (node (lf 48719) (lf 16799269709932) (lf 48719) (lf 48719)) (lf 217375))) (node (node (node (lf 37556871) (lf 199021) (lf 37556871) (lf 37556871)) (node (lf 12866057) (lf 65073180) (lf 12866057) (lf 12866057)) (node (lf 104011) (lf 16239307053064) (lf 104011) (lf 104011)) (lf 12674634408300584)) (node (node (lf 27418237578) (lf 34142485532) (lf 27418237578) (lf 27418237578)) (node (lf 85647) (lf 15421642156076) (lf 85647) (lf 85647)) (node (lf 30253883085) (lf 6626912825795596) (lf 30253883085) (lf 30253883085)) (lf 65399525)) (node (node (lf 7121154581) (lf 65111672) (lf 7121154581) (lf 7121154581)) (node (lf 13914649) (lf 8739906291539008) (lf 13914649) (lf 13914649)) (node (lf 31765017) (lf 12254120535076) (lf 31765017) (lf 31765017)) (lf 66973423)) (node (node (lf 42286735) (lf 14588952209432) (lf 42286735) (lf 42286735)) (node (lf 17070641) (lf 29985161296) (lf 17070641) (lf 17070641)) (node (lf 52837) (lf 8597103459721252) (lf 52837) (lf 52837)) (lf 203051))) (node (node (node (lf 4757210232804084740) (lf 200059) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 8174891678910600) (lf 26885001246) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 5984586550283110412) (lf 7331836686534664) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 29152843)) (node (node (lf 54345359) (lf 26220194860) (lf 54345359) (lf 54345359)) (node (lf 46486161) (lf 14044563013684) (lf 46486161) (lf 46486161)) (node (lf 109267) (lf 6625951021549582) (lf 109267) (lf 109267)) (lf 66973415)) (node (node (lf 8139287) (lf 19341006864) (lf 8139287) (lf 8139287)) (node (lf 25416263323) (lf 8953899817431112) (lf 25416263323) (lf 25416263323)) (node (lf 42523) (lf 12117486886954) (lf 42523) (lf 42523)) (lf 214279)) (node (node (lf 15418974875792) (lf 27420301336) (lf 15418974875792) (lf 15418974875792)) (node (lf 5840189336936548930) (lf 15349719791654) (lf 5840189336936548930) (lf 5840189336936548930)) (node (lf 120515) (lf 8175715893671974) (lf 120515) (lf 120515)) (lf 222127))))) (node (node (node (node (node (lf 5639) (lf 206149) (lf 5639) (lf 5639)) (node (lf 84643) (lf 8740313239693336) (lf 84643) (lf 84643)) (node (lf 30789702341) (lf 15349720840234) (lf 30789702341) (lf 30789702341)) (node (lf 8530729332999330) (lf 6908254392180778) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 4758337233298133508) (lf 215423) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 7930664459) (lf 28495620126) (lf 7930664459) (lf 7930664459)) (node (lf 31863445133) (lf 11014211902476) (lf 31863445133) (lf 31863445133)) (lf 62248619)) (node (node (lf 10876100109) (lf 24470383668) (lf 10876100109) (lf 10876100109)) (node (lf 7933291059) (lf 52465716) (lf 7933291059) (lf 7933291059)) (node (lf 15725791765) (lf 7331287736023054) (lf 15725791765) (lf 15725791765)) (lf 31780469)) (node (node (lf 40185491) (lf 6767925729979408) (lf 40185491) (lf 40185491)) (node (lf 49108635) (lf 34144844876) (lf 49108635) (lf 49108635)) (node (lf 114397) (lf 15965777612842) (lf 114397) (lf 114397)) (lf 208137))) (node (node (node (lf 6836920372497540) (lf 211285) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 10351222039006754) (lf 34124355612) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 60657287) (lf 16797529598002) (lf 60657287) (lf 60657287)) (node (lf 64346853) (lf 8315767530480688) (lf 64346853) (lf 64346853))) (node (node (lf 7048439728771716) (lf 13421544225816) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 14641550861) (lf 25813876776) (lf 14641550861) (lf 14641550861)) (node (lf 14919441935) (lf 12940773193740) (lf 14919441935) (lf 14919441935)) (lf 122479)) (node (node (lf 28089589389) (lf 15418170064954) (lf 28089589389) (lf 28089589389)) (node (lf 16017941) (lf 7894517940256822) (lf 16017941) (lf 16017941)) (node (lf 60951) (lf 6203739358644244) (lf 60951) (lf 60951)) (lf 13308367842366522)) (node (node (lf 14864921996436) (lf 28491950096) (lf 14864921996436) (lf 14864921996436)) (node (lf 11122667827517468) (lf 34156379256) (lf 11122667827517468) (lf 11122667827517468)) (node (lf 25475613) (lf 15968193531964) (lf 25475613) (lf 25475613)) (lf 213273))) (node (node (node (lf 39131781) (lf 215393) (lf 39131781) (lf 39131781)) (node (lf 6587436553) (lf 17068231524380) (lf 6587436553) (lf 6587436553)) (node (lf 31329718981) (lf 11015016163336) (lf 31329718981) (lf 31329718981)) (node (lf 62770887) (lf 8176268602279996) (lf 62770887) (lf 62770887))) (node (node (lf 6047408653) (lf 25007256604) (lf 6047408653) (lf 6047408653)) (node (lf 46485135) (lf 34124359724) (lf 46485135) (lf 46485135)) (node (lf 10892384841) (lf 6626363069977612) (lf 10892384841) (lf 10892384841)) (lf 64874163)) (node (node (lf 7330465535302792) (lf 14595960645708) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 14445081) (lf 7473268081597498) (lf 14445081) (lf 14445081)) (node (lf 8670640303869078) (lf 8315763772384276) (lf 8670640303869078) (lf 8670640303869078)) (lf 62241469)) (node (node (lf 9998687764228108) (lf 21246262296) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 95903) (lf 28361959444) (lf 95903) (lf 95903)) (node (lf 130783) (lf 6274522567693348) (lf 130783) (lf 130783)) (lf 202021))) (node (node (node (lf 52240007) (lf 205711) (lf 52240007) (lf 52240007)) (node (lf 22726658697) (lf 14589757515806) (lf 22726658697) (lf 22726658697)) (node (lf 53843595) (lf 7329775102217224) (lf 53843595) (lf 53843595)) (lf 31332864681)) (node (node (lf 9501844199707654) (lf 14594742986782) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 90673) (lf 66649132) (lf 90673) (lf 90673)) (node (lf 30253882057) (lf 8175712404011020) (lf 30253882057) (lf 30253882057)) (lf 126583)) (node (node (lf 4974933053048890372) (lf 20438855696) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 10985777690333208) (lf 8741143242129472) (lf 10985777690333208) (lf 10985777690333208)) (node (lf 59093705) (lf 16239850215460) (lf 59093705) (lf 59093705)) (lf 31769153)) (node (node (lf 25946308241) (lf 7049676660438040) (lf 25946308241) (lf 25946308241)) (node (lf 25953657505) (lf 14523474927652) (lf 25953657505) (lf 25953657505)) (node (lf 6381115388755739682) (lf 7331290688813092) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 197939)))) (node (node (node (node (lf 75397) (lf 214345) (lf 75397) (lf 75397)) (node (lf 84517) (lf 33325903896) (lf 84517) (lf 84517)) (node (lf 8036632798268098) (lf 16246161070122) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 27576901) (lf 8597104265027626) (lf 27576901) (lf 27576901))) (node (node (lf 20573393541) (lf 21915252752) (lf 20573393541) (lf 20573393541)) (node (lf 10492234942923786) (lf 44062760) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 31864494733) (lf 5991532539160588) (lf 31864494733) (lf 31864494733)) (lf 61707947)) (node (node (lf 6581131785) (lf 83508) (lf 6581131785) (lf 6581131785)) (node (lf 12806297306258) (lf 14596199980084) (lf 12806297306258) (lf 12806297306258)) (node (lf 32941386389) (lf 11291507836948) (lf 32941386389) (lf 32941386389)) (lf 31779433)) (node (node (lf 48053911) (lf 7050087903559696) (lf 48053911) (lf 48053911)) (node (lf 96829) (lf 8741145121177678) (lf 96829) (lf 96829)) (node (lf 113307) (lf 12942925920304) (lf 113307) (lf 113307)) (lf 203023))) (node (node (node (lf 9703941) (lf 221525) (lf 9703941) (lf 9703941)) (node (lf 48059047) (lf 26652) (lf 48059047) (lf 48059047)) (node (lf 10890807817) (lf 16247776401468) (lf 10890807817) (lf 10890807817)) (node (lf 64342693) (lf 8175717235849264) (lf 64342693) (lf 64342693))) (node (node (lf 7085579) (lf 14044985595928) (lf 7085579) (lf 7085579)) (node (lf 8200149517) (lf 27692932136) (lf 8200149517) (lf 8200149517)) (node (lf 6020685853485732934) (lf 16789063919628) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 34288293583)) (node (node (lf 23794621065) (lf 13770118172736) (lf 23794621065) (lf 23794621065)) (node (lf 30698005) (lf 27428165686) (lf 30698005) (lf 30698005)) (node (lf 111303) (lf 8596276678510612) (lf 111303) (lf 111303)) (lf 128699)) (node (node (lf 79387) (lf 20412643352) (lf 79387) (lf 79387)) (node (lf 99003) (lf 14519710525452) (lf 99003) (lf 99003)) (node (lf 59095765) (lf 14319999819844) (lf 59095765) (lf 59095765)) (lf 215325))) (node (node (node (lf 51718789) (lf 200035) (lf 51718789) (lf 51718789)) (node (lf 14103629321) (lf 53516316) (lf 14103629321) (lf 14103629321)) (node (lf 31329718921) (lf 11428943645704) (lf 31329718921) (lf 31329718921)) (node (lf 8671741968485542) (lf 8317830725410876) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 4830535838627795972) (lf 27431573532) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 62743183) (lf 50364460) (lf 62743183) (lf 62743183)) (node (lf 10892382737) (lf 8596687921632268) (lf 10892382737) (lf 10892382737)) (lf 16271059509)) (node (node (lf 4938833749578622995) (lf 15421668114516) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 31752759) (lf 33334816826) (lf 31752759) (lf 31752759)) (node (lf 31765077) (lf 8316450967156756) (lf 31765077) (lf 31765077)) (lf 33616410812)) (node (node (lf 9998691925764108) (lf 20414748696) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 130743) (lf 16247765915668) (lf 130743) (lf 130743)) (node (lf 30257029793) (lf 8315216164049956) (lf 30257029793) (lf 30257029793)) (lf 197927))) (node (node (node (lf 3359904263) (lf 200053) (lf 3359904263) (lf 3359904263)) (node (lf 31317118601) (lf 24469072926) (lf 31317118601) (lf 31317118601)) (node (lf 14651005509) (lf 7330462296989704) (lf 14651005509) (lf 14651005509)) (lf 16042568028328)) (node (node (lf 38084231) (lf 17480961031198) (lf 38084231) (lf 38084231)) (node (lf 8737018385) (lf 15417615608884) (lf 8737018385) (lf 8737018385)) (node (lf 15421268400328) (lf 8601223407130636) (lf 15421268400328) (lf 15421268400328)) (lf 6741826535768509494)) (node (node (lf 14588969297028) (lf 13763241588752) (lf 14588969297028) (lf 14588969297028)) (node (lf 11056284680610842) (lf 27701320776) (lf 11056284680610842) (lf 11056284680610842)) (node (lf 56988313) (lf 12116950016038) (lf 56988313) (lf 56988313)) (lf 201607)) (node (node (lf 30241272465) (lf 7050088977301528) (lf 30241272465) (lf 30241272465)) (node (lf 102083) (lf 14525085546532) (lf 102083) (lf 102083)) (node (lf 117443) (lf 8597928093448228) (lf 117443) (lf 117443)) (lf 210235)))) (node (node (node (node (lf 75399) (lf 215373) (lf 75399) (lf 75399)) (node (lf 5263726380768838660) (lf 22562230300) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8036632797480068) (lf 12942905735216) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 28625445) (lf 7331291494119466) (lf 28625445) (lf 28625445))) (node (node (lf 27017945737) (lf 13425300239376) (lf 27017945737) (lf 27017945737)) (node (lf 8200149547) (lf 17065010292776) (lf 8200149547) (lf 8200149547)) (node (lf 31867640461) (lf 6906326220285964) (lf 31867640461) (lf 31867640461)) (lf 25028547102764)) (node (node (lf 9573450028423176) (lf 47737891) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 8527424342803602) (lf 17070915889204) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 8600134121530516) (lf 12253580518420) (lf 8600134121530516) (lf 8600134121530516)) (lf 17144231350488)) (node (node (lf 6564361) (lf 8738937776406544) (lf 6564361) (lf 6564361)) (node (lf 8202775085) (lf 8741145926484052) (lf 8202775085) (lf 8202775085)) (node (lf 128723) (lf 16241460828208) (lf 128723) (lf 128723)) (lf 215313))) (node (node (node (lf 18094597) (lf 210267) (lf 18094597) (lf 18094597)) (node (lf 60649127) (lf 47737884) (lf 60649127) (lf 60649127)) (node (lf 5911824443228325896) (lf 11013942417416) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 27577895) (lf 8317004481071152) (lf 27577895) (lf 27577895))) (node (node (lf 44898955) (lf 42807320) (lf 44898955) (lf 44898955)) (node (lf 14645746213) (lf 30108860456) (lf 14645746213) (lf 14645746213)) (node (lf 32132931215) (lf 6625950753114124) (lf 32132931215) (lf 32132931215)) (lf 66969319)) (node (node (lf 28097979021) (lf 14594751899712) (lf 28097979021) (lf 28097979021)) (node (lf 93751) (lf 30112530486) (lf 93751) (lf 93751)) (node (lf 126675) (lf 6626364143719444) (lf 126675) (lf 126675)) (lf 65922747)) (node (node (lf 15481371) (lf 14039194286104) (lf 15481371) (lf 15481371)) (node (lf 50687647) (lf 15347297047564) (lf 50687647) (lf 50687647)) (node (lf 113365) (lf 15970877886544) (lf 113365) (lf 113365)) (lf 210207))) (node (node (node (lf 10228231) (lf 202089) (lf 10228231) (lf 10228231)) (node (lf 10766857) (lf 17070110579740) (lf 10766857) (lf 10766857)) (node (lf 8177644761352328) (lf 13490527963144) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 12673603213496360) (lf 8600954971672636) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 19364385924) (lf 30115938332) (lf 19364385924) (lf 19364385924)) (node (lf 87695) (lf 17482160576556) (lf 87695) (lf 87695)) (node (lf 13040392721) (lf 8174887770284044) (lf 13040392721) (lf 13040392721)) (lf 65399539)) (node (node (lf 47001235) (lf 58803808) (lf 47001235) (lf 47001235)) (node (lf 17066537) (lf 8739493974675520) (lf 17066537) (lf 17066537)) (node (lf 25473561) (lf 11429486808100) (lf 25473561) (lf 25473561)) (lf 33355375)) (node (node (lf 19666394952718) (lf 12527360043032) (lf 19666394952718) (lf 19666394952718)) (node (lf 98881) (lf 29975199786) (lf 98881) (lf 98881)) (node (lf 15491736383648) (lf 7330466055086116) (lf 15491736383648) (lf 15491736383648)) (lf 208167))) (node (node (node (lf 9804456457) (lf 203659) (lf 9804456457) (lf 9804456457)) (node (lf 31319216777) (lf 7472302250819614) (lf 31319216777) (lf 31319216777)) (node (lf 5984022775292528652) (lf 8175711867140104) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 29153899)) (node (node (lf 54338191) (lf 42756140) (lf 54338191) (lf 54338191)) (node (lf 20899323727888) (lf 13219120837684) (lf 20899323727888) (lf 20899323727888)) (node (lf 15421267873936) (lf 11703823127566) (lf 15421267873936) (lf 15421267873936)) (lf 65400503)) (node (node (lf 28494080644) (lf 21244165136) (lf 28494080644) (lf 28494080644)) (node (lf 49641115) (lf 8741144315871304) (lf 49641115) (lf 49641115)) (node (lf 47691) (lf 15965240741926) (lf 47691) (lf 47691)) (lf 206083)) (node (node (lf 15414813339792) (lf 26883428376) (lf 15414813339792) (lf 15414813339792)) (node (lf 11427678725) (lf 16795915315236) (lf 11427678725) (lf 11427678725)) (node (lf 118467) (lf 8174891259944998) (lf 118467) (lf 118467)) (lf 203069)))) (node (node (node (node (lf 83595) (lf 213327) (lf 83595) (lf 83595)) (node (lf 15690632610948) (lf 17065010286620) (lf 15690632610948) (lf 15690632610948)) (node (lf 60658375) (lf 16795918460976) (lf 60658375) (lf 60658375)) (node (lf 62247653) (lf 8317003675764778) (lf 62247653) (lf 62247653))) (node (node (lf 7047339141565572) (lf 15419373043728) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 6051088909) (lf 7190828614189096) (lf 6051088909) (lf 6051088909)) (node (lf 8318657665534092) (lf 11291505739788) (lf 8318657665534092) (lf 8318657665534092)) (lf 25028545517612)) (node (node (lf 9575653213214728) (lf 13426116558906) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 30698035) (lf 65073204) (lf 30698035) (lf 30698035)) (node (lf 45591) (lf 16239310198804) (lf 45591) (lf 45591)) (lf 33484820696)) (node (node (lf 21649238665) (lf 7895337473710096) (lf 21649238665) (lf 21649238665)) (node (lf 8740170269) (lf 8953901428043860) (lf 8740170269) (lf 8740170269)) (node (lf 128667) (lf 16241729263666) (lf 128667) (lf 128667)) (lf 214291))) (node (node (node (lf 37032581) (lf 221531) (lf 37032581) (lf 37032581)) (node (lf 10767909) (lf 13769684058140) (lf 10767909) (lf 10767909)) (node (lf 31327621831) (lf 7327988395808776) (lf 31327621831) (lf 31327621831)) (node (lf 64869095) (lf 8175717504284722) (lf 64869095) (lf 64869095))) (node (node (lf 53302923) (lf 51140636) (lf 53302923) (lf 53302923)) (node (lf 90795) (lf 25786607660) (lf 90795) (lf 90795)) (node (lf 8389164252632206) (lf 8596275604768780) (lf 8389164252632206) (lf 8389164252632206)) (lf 32303731)) (node (node (lf 28097987217) (lf 50366016) (lf 28097987217) (lf 28097987217)) (node (lf 48058007) (lf 25818595386) (lf 48058007) (lf 48058007)) (node (lf 114327) (lf 6626776460582932) (lf 114327) (lf 114327)) (lf 65919677)) (node (node (lf 49102491) (lf 6414433812757528) (lf 49102491) (lf 49102491)) (node (lf 66945695) (lf 16795909023756) (lf 66945695) (lf 66945695)) (node (lf 65119) (lf 6203878945082404) (lf 65119) (lf 65119)) (lf 218399))) (node (node (node (lf 39654023) (lf 200045) (lf 39654023) (lf 39654023)) (node (lf 27550249) (lf 66649116) (lf 27550249) (lf 27550249)) (node (lf 20748875) (lf 16789062871048) (lf 20748875) (lf 20748875)) (lf 33481412297)) (node (node (lf 27417449604) (lf 12803741611038) (lf 27417449604) (lf 27417449604)) (node (lf 122535) (lf 55617580) (lf 122535) (lf 122535)) (node (lf 28105874065) (lf 8315762698642444) (lf 28105874065) (lf 28105874065)) (lf 65399509)) (node (node (lf 11416121877) (lf 66668158) (lf 11416121877) (lf 11416121877)) (node (lf 31746585) (lf 28504533056) (lf 31746585) (lf 31746585)) (node (lf 59093717) (lf 12941315307556) (lf 59093717) (lf 59093717)) (lf 17557085609182)) (node (node (lf 7821947101064334) (lf 39872536) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 33329) (lf 31730778220) (lf 33329) (lf 33329)) (node (lf 54885) (lf 6626916047021092) (lf 54885) (lf 54885)) (lf 208171))) (node (node (node (lf 4758336132710927364) (lf 201607) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 15965644998792) (lf 27421874206) (lf 15965644998792) (lf 15965644998792)) (node (lf 31864494795) (lf 8177086256685064) (lf 31864494795) (lf 31864494795)) (lf 29152811)) (node (node (lf 7258857692533894) (lf 83500) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 50684561) (lf 14594320924724) (lf 50684561) (lf 50684561)) (node (lf 108227) (lf 6626088460504078) (lf 108227) (lf 108227)) (lf 66973367)) (node (node (lf 6565383) (lf 37771280) (lf 6565383) (lf 6565383)) (node (lf 33738290867) (lf 27702369356) (lf 33738290867) (lf 33738290867)) (node (lf 63051) (lf 12254925841450) (lf 63051) (lf 63051)) (lf 216327)) (node (node (lf 18979) (lf 8739763483875352) (lf 18979) (lf 18979)) (node (lf 5840188786643076100) (lf 14523476500522) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 120483) (lf 8316453383075878) (lf 120483) (lf 120483)) (lf 198981))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x283840a360829a1868fce3b58f423ff82ce06688053a9d0f63f34e973a58b1a3a95db31f6882d769d00a439d0ce4394f4734b85e63bac97242f42cb0a68d821028ffe4028ed63ba8fce3d190e60b28615369c6aa36942cb36986aa0b2558323a95813f4c40e024843525cd0fe3f1443b1038439068cfd206886d610389726389d7a642865e7695d7b1039d79769d89602682aa1108bda18a5d6f1039d6d431c2aa15e4ef73bd90c5766d0f63e74fd310298e210198d61038fd2625809a0aa84422f68c5e18a9d9a64241a30688fa6642840e10d809a19798953e9c40e3178439068c1a225c98e13b9cee63e94973103863a18f9896642809a3178441033c7de03389723238851766c6f619498e9068c1a2625840e02684422f68c5e64282aa18a86521b998e9765cd063428b4175fc7b21795d7717998ff3e790f63f041a306898d63f4c40e75f4f13024987e006845a637840e157856663a9902147c6f676741a3068866e144865e64245131038c5e36284420078625068c65e642847611698de1038c5e362844200780260148092028862661f98fa05585321448fb23ed8ed63b78fa2068845e63341a31f5844e2ee8c6631d81a2303990623a8d02640445b1038f126258fd218e9d76193865e11698e263598ea642847613284e6362840631798ce63f844231b801e024857a189987e1b5866e113851e754cfa2438d0fe3ed4fd33f484ca116dd9263e840e10e845a10d451f055851e33c8e866404fd33f4990a4389d51763c40e1105d536408c5e103844202480a261f98fa25088ea560854e76950e33f4990a4388e8663a50e33f4990a317840e438857e635854655fd87e0248441438c71e7549d8e55f4fd36338f12625840e3f498e2765866e75c98ea76698fe1398c4a764843e63e80520248a0e61f83864385d731039d71766ce1e306849a31b9d9a32a5daf1f680a2318882576ac7da0288c6220a5d9b3878c1a3c4989610390aa3b790de7668da9769c57e6355d9f3438525765cf12625840e7659d9b28398fa0288c621105d976339d9a13998fe31b8e1e11d84027659d9d768cac628c5d9f30690da36a5d9b3c4989676498fa30c8a0e74498fe3878daa1268c6e10090da765ced63e7844d744c40e31284395d6d0f63ec50e363a8c321f59d523868daa43890e63b98eea3fb900a1d3880615d8546236990263595d73438d493f4c4023c498960a68d8219c86163f38ed64368fd276498fa30c8a0e3868da53f4c6721008d823c498960a686163f48ede3e8847613998fe31b844d3c4c40e0268f126408c56110509b43f8fd13c4cf1261f809a103975a11084363048c4a3188c5e13298fe64298ce42698d6575863e63882aa0ba82da2b28b6e74455d76428e1e11d95d606b826662c55d731b803a059988a75a8f9e3b590da0ba8a0a36a509b103809a10d8f1261f85fa2234f13349809a103818276598d611084364269d762f68c4a3188c5e132857663e894263a88ea3c4990a63f8e1e58698ce63886725758dee1a08a6638e5d97153909b0608d26026840e1108bda3188c5e63e990a23a909a63a8942560863e63882aa1b98629426cd261949582250cb7225050072db8a2d34ed0ee401457b3628629116c09a625809261f805200787d61038bda3048c4a3158c5e63f990264288ea28388063ff90063b58ee63e7909a430845a6358cf21538d39116c586160857a641988a6338cee31a80b21008bce1168d8219b86266385d9310380a2318843d763c7ca62c5d8b4309d8743b8f8d10ccc2e01c8431760cd1e05f852575ddd766259d7f193863a19798ea638990a1bd9d7b3178d8a18a801e1105d7702684422f68c5e642865218f98ea6388f131bd82aa18a41a33c48ffe06882c62015d731b99d6f18786220078bda1105d6b10180b21145d674428f6d758cc523a45d5f2948f7643c9065756d5164d581ca5c85d573628dc9753dd5675393422639349755d3365b689965b75d531ed98e9753c9aa26796fd752c0ae31b8451408c50213c8c4a3354ce74359021338cce62f48ce1751cb862b48bad750cb8626e88c625e5d032e29d01223c16e06b487b223887a2a348b739c8e6e30348ab22d8a5e22a5d3f1f68a22316882d74ecade0d45d372b7835574cd08a32ed1024144cb732e8bba32d5d2f2d58a1674ac38e749d056748d0f23d75d1f2d3838e2e69d1b3d691024225d1722f88ed744c40e11082ea3178a25743cdea3788e5a3035d0b2b38b862709cfe2c58ba5741cb8a20e88c626d8979740c83a2605cff20e9cfb2e189c225e5cf72e189ce2d88ba573cce5e3a85cef2b88355444cf7e42491110d6c36e1cc86dd0d2c35a299834973ac70205e8525739cc6a33f8d59738cc423355cdf3508d463035cdb2e083627345cd72a08a6204d88ad4f2d3ca73596561a396094f2d3ea4f286864f05cd71ac869a5795cd30c283a9733cb4a26b88ed732c16a05c8b41731cbfe2f59cc3026844172fc2aa1895cbb0ff8429) (ReplayFast.packedGroup 6 0x3298ab203c883626788717a4ca662a28e357a3cb723a45e8b2048a25401cdbe4015e876ff88e66605e832dc8e9d748c2be0e44f530cc8b5a0648f52748838d79fc36e1cc82ba0e45e7b064838d79dc2c62d58d9e6355e730c68aca0d35e6f2e19e5d79ac12e74d5e6704781120134fe34408fe1798c9f21fa8a11797cad62eb506344290622945e5b37c8dfa3034a2f2b28a2d411d0d64115e572e1909d0d6c60e0d65e53732804d793cdee38d5e2f1d49e2d792c0ee0cc5e470dd804d790caa626c8b9977bc9fa77b4f833fe8f8178fcb622758ba978ec12e3375e3743c8f5178ccdea3788c0d78bce5e3a65db72948f4a44290613dbddb63db5e2b3998e623035e2702382da00e81bd768c9fa7685e2307a8979787c9fa2da8a2d786c9fa28b5e172028a25784c9fa289451f340851d783c2aa1875e0b0db872a0e44fb73d68f4d053c3620be8fb60ea414b05280160535e073949dff2d98e9977dcc7a30f8cdd779cca238f5ddb3588d6e3035dd303b886d773c2be635c9f26355dc32b8834d76dd10a421588b2b89889075c37a07583bd441d10a4415d3f081838d642c64e0cc58df2e198dd641cb820dc83a9640c876414d0524409019415d0f241558fb41491023d358e341491023dc58df2b4909d635ca1a633d05643c8f5e0e4589731e8ebd622c31a0d3587f36b8dba3034f7f4248f7d3d6d1023d6509f2d98bad3fbc3627368fb70e48fb33db910a3d54f9f2b18e353e3c83621b442b01e8429235c8d673f4c9b0408f9e43d8f0125ccc9a3258a8d248cc1a3858ca9035c41232680d520bc08e06f464330f8cd9147cc3e35245173e390ee4308d2d116c41625c444309281ad002c00a06898c67739dfe002c44263881a263183fe00298ce16285a216f85ba63798d6641988a14a8fb63ee90ee3e3851d002c44263881a2631845a635800a640854220b400b145800a63a451711698d611098e206898c6190853a145400b11098e206898c6002882f18d851711698d606898c6145882e3e1988a43d85c67709905002c45a635844263881a263183fe14a98de165859a622990633f8c7675a8f9e3e890f643f8f8642789223a1990a30d8d8210b800a2f3492311098e206898c61918921116c1a2631841615f85b2637990631d845a3e790f63e18fb21558552156987e63a99021ba9d9d3ecc44263881a2631851f18d851706898c60ff8422109805201e807201a8c2e30d98fa625987e640990a24a9d3d110c1a263183fe14598de1288fee77d851e7748f8643d8f9e3ec98ce76d98d616b84426225db73ec98ce3fb9df61479dd23e190f606898c614598de1289dc220b9db53eccfee77d851e7748f8643d8fb206898c60ff85a216f85ba77998d5147c51663781a2631855214798e925cc16e14945e317889723e25dd306898c614598de1289dd13fbc6d61c286e606898c663a864a14598de635852a1ec84a23fb466305e8b41145c41a145866277698ea780c7c21d54663145857e6359df677f81a2631858a16598ce20b9889145ddfe06898c61b5870a1b998d663a864a14e86623e190f63ec851577fc1a2631847e16298cd070cc4e3a641bb06e801a070557f55f8f8d3fbcfee1985dfb2b88351774c1a263183fe109842230d9dd26425ddb0689dda6315df706898c6195865a625990a431c41a4315dc333f9dc1779d9066228fb733f9df5198c1a263183fe198482f02c83fe20b84522ee8bc21099de677d482f0ff8f9e3e890f643f8f863ed84262ef9df5198c426198842230b990a20b99013fcd0ce3fc5df70588519770cc767705df331d8d5577bcb5e28b5deb2b68cd238e490b2d09cca24281bd779d75a3e1500f420900d730dd9a3e1451706898c60ff859a730851524bc90e24b8b41778c2aa777c08e0b65ddb15a853a15b987e6359902767c16e7674843210804d775c7d62838801147c41a06898c6155852a156987e635990205b851d774c1a2631805201e807263e989628882aa0ba482f31381a2631805201e807201a98fa625987e1f68a2220b46630ff8c3619884253fbcf8e43b8fee1d25dcf12898dd772c09e28882e9035c0d611c4e430279d3d38cce322988e413b5ced63ec5dc73f290af43b90ad3b5ced63f085e5770c4063e78fb2114800e1465dbf3129d8d76ecb723a65db764185c66225cc333f99053b4ced200442cf08285e1068c2ce0689589110c0b211084513b6ceda004557f43b8fed116c40211480b216b98890b3c45a63782ce315990215898ea14d98d62f5840e159987e05b86ea14942cf11698de10382ce63a855e55f444331d85b264142cf10382ce01484410b3c45a637840e0b39902159957d3b7cede42f8d290b3c40e0b3957d437d0de43f90a93f3d8fe17b4f431f6882f24a882d3c4c7d630c8a0e20142cf24198960b389233a19909241c40e73042cf11698de14c98d61038d0e0b38441186c9222418b410b3c45a637853263581a2103801a0288f1214998fa63886d61f58c32)) (q (ReplayFast.packedGroup 6 0x284606f4128f820eb606b3d59d6640e9ffb7fe83a5819cc5a2076063233893d817c316050605b02a8011815c16606b60530c68355813c83a25d604b737a0474078e91810c3620e4603f025882180eca8a0d36037316882980cc1ca0eb5d4b20d9d4980bc82a314893980acf6e2e660276258cdd808c12a0d2601f394a01b3798ebd805c12a0d560132978a860d4600f3328c0d802cc6276c60072a283557ffdffe28660032859fff32e908a2e65ffb29289617fdc9927525ff30dc9cd17fbcb020e95feb20e89e5358cd6e358987d7f9cd023525fe33d6838d7f7cb627515fdb3978e9d7eac1927ea5fc320c9fc1640c7ea2d499022855fd702588257f4c2fa072833278d90417f3c8360729fce41058fb63e8a197f3cffa21c5fcb2b38bad21dcab63668a361f98e1e21d5fc711a8e023275fc303688ad7efd0323d850bf0be81ca42f5fbb3af8d4e0ec89667edd0463de5fb34078b417ebd0fe22b5fab2d68f5a40a838e2c088ed7e9c08e06b5fa373788ca24c412704988162295f9f33b8c1632b8d327e6d07642a5f97020813d7e4c03a0b6505321d905228450433dd904242f5f8f2b1900636f82b678483321f99f8b292886d7e1c83a25e5f834078e997dfc8362585f7b02288217ddd0d204f5f733138e397dbc16606f5f6b2b48ba57d9c2fa0d883a57d8ce7e2d05f5f40c90597bfcb521fa9efe2855f5b2af9e55443cefe4438eb57d5cc5a2095f5323189757d3cb662ec45e31789cb97d2cb022585f4717e828d7d0d05221b5f3f7619cb93bbcd263a54bcf3bb8bcd7cecb667cdcace2e95f2731188257c4c35e2d058fb63e83317aecb5e2af8ba57aace1a2865e430288c627635dcf3948ebd752c8be2575d2f2d39f35747cdbe442cac638c9e127868cca43e51033348e3143fca8238f50fb027882543dc8c625e50f336f8e3143bcada33488ae2a08e3943acb622e950d733488a9434c0820228a29031c0c62a350cf2069e11432cc4e3148e2e2a088a142fcb7a7c950b72b29f11204c9fa20450a32d59eb9053cb8205350932d59dcd0b2c63e0b2508327c9d2d41fcb7674745d31749ea941ecb76790442b30e8429185c49e75244330ff84310ebcb820eb444b1008449102c40a18546131028611114c402114444f100844d146c40614647ff1f587fd200c7d620047fb1f587f9201c7d620144270ff8425258cb7a2584a1b27c8a19284c9f228443a72e083a50eccb820ec4eb72df8eb525acb7a25a495f2de895d259cb7a259442f0ff842d108c3fe108506742490653d9d0923d94ee343b8ee13c1d0ee3c14fd743b8fd5393d0fe3934edb43f8ed9400d0fe4004f8b43f8f8941dd0fe42f40b743580b540cd0d640c4f334358f313bfd0f23bf429f43c829d3bcd0f23bc4f3b4408f393bed1023be502b44090293cfd10a3cf4fdf4428fdd3fdcff643450733fd90b5404cff64044f234208f213c2d0823c24fdb4338fd93b4d0f63b4506f43d90c93c6d0f63c64e4f43e8e4d377d0ea3774bcf4288bcd2c2d07e2c2506b41d8b09419d07a2c24f3f41b8b093ced0722c24a5341a8a513bfd066294429f3cf829d3becf3a0a740b73bf80b53bccefa02d40133bc80113b8cee2004445710084550eacb820ea5f372ab8b9b2dd8b997ccc03a18a5e172b08b6a7855e8b2db9e89625cb8e6255e3f2e19e3d7b9cae27b95e0f1069e0d427cb8e4274f1301d8f11755cc5e755457b1068579207c7da207482b1f68829365ca023655ceb1059ce910fc40e10f4437103843511cc41211c4bb32e18bb12ebcb862eb4bab2e18ba92e9cb862e94a3727e8a3528ac9fa28a4a3327e8a31208c7da20848271f6882525ecb8a25e4bb72e18bb5214c7de2144527105852525fcb8a25f49772e28975260cb8a26049872e289853afcb8e3af58c706898c518ac41a18a462f106862d189c41a189461f106861d188c41a1885cbf1069cbd0efcb920ef5d9f1059d9d760c4167605cf72b39cf57bdcac67bd5f2f0dc9ef17cac83e2a35f270e98b022585f2301f81397a2c9fa3719e89625cdfa6255f1f2e2883a2a35f1b61d998212799cd7c5cfe23dc5f130d383560b49e65075cb920755f0f2208a8d7c2cde638f5f073128cdd7c0c31a0d45eff41488697becb6226e89317bdcdbe38d5ef32e082fa0ea5eef2d582be7825eeb4ea82be56f5ecf7b395cd407ce5a3958c0d3fed0f24074f6b3fe8f697b9cdee38f5ee33928359788cb9220e89c67885edf1d58e997b6c1aa0134a1727c8a15289c1920e548132899e162048d497b5c0f208f5ed3547959e1ab95897b3cec65725ecb32995a17b1c83621c5e7b2d69e79401cac640158d72d598d57b0cae238d5ebf38f8c822a35ebb0b198d57adcde638d5eb30b183913bbc0124208eed28bc9fa2db8a2d734cb827345eaf3d68f293cdcffa3cd503b44290397aac5de4bf5ea72d99e5f2e183ca7975ea33b295cd401c9fa4015e9f27c8a9e0b18d9e2d58a19785c9fa7855e9b064899608d5e97) (ReplayFast.packedGroup 6 0x60d847a5fe6273020814189bc0aa040626b08180aa03e6267730a249898cc363608da1510d4363b29441897c0ae3d1625b0588519895c0ae115625333f8519893cc6a32b624b02c8f45891c0b2114624331e8b8a2e38d0235e4f4731d84512f0c25a1414bbb2ee8bc23d1623f0d88b4e0e3555f268955d88ed08682aca9682a623732ba23341c8fad88bc06a108622b2b88e3d889c64e1959bdd888cada2b88145887c05e72e621b7628d31884c15688462172229dad884ccfe17a90e2146620f17a98fe114620b2ee8bc234c6207040a2034048f0d78fcad60f79e3d4a3c83626689614a2d28e4a2804d87fca8a16f8ebd87ecd8a189615f01f824285756df5b796da26696fd87dc65618e9ba587cc65618e9bc15b7c99226996dd87bcac62db8dbe7845fb32dc9fb187ac892311808a20a53a726593a57dcca1a7499e797d7ca9a7d74f6f30f9f7128eca3a2928b9a3db83a9879d9a66ea857271861e33438c5635261df02481bd876cb6e2dc9db1875c02200f8b7206f61d3008803e06b5c173148c5a3a55b9b6ee856a66d59af66b9c326f4852a71759af66b852e1549b9966bdbb214e9c1565dd9766f499ce1559c5d65de1d266b855265d61d315a855e6ec555b4bc943a55b956255689ae0b19ffd873cb723518e9d7b2d51e7b295c9872c5fe06e597365c9bce14f99c965cc54614e9971665dc2e665856a6e5619f872a19e663854265b619f153a19d872d9d26f5853e70d61c7871854615a9b9d871d99a14e9979870c4861249ba986fc91e06e4af33158af210f61bb315843d86dcc1634a5fff2a59ffd0bbca960bb61b31cc90a186bc19208f61ab26e8ba5869c3e279561a355f8cd9867c5726e460bf82f8f71866dcca7e95d632db8dc67589e11865dd1a0e55be36e89be214d9bb9048d97e6f885666ee4117048811601361931509a3d863c3967ab8235862c4e210d5b8f6e3a18a713852a6f0618b14d85426e9618700e82e96e3dc22701855a6e36183732a14a06b617f78482e96a4da926f1865e6945a9319686566a45e7785f996a14a99a12a7ca9e79d617f14f85326e9617b6629c061559b8d85dcc5610e617302382e92bcc0220099e590e7cb5a06683990e2c38a2bc839d85bd2ce26b93f985acaee2e661676768e166736163025a15f05981b1856c16e06c61570268a35854c09a0288a29839e0e64224af73de90463dd8b8207288363bf8af62585fe37f88f71853de12786809e0b6614b023809628a44fb4078e9d077cc3e13e41db07681de0136147024a0e1850ca662a188ad84fd08e74b41e321281e225e613b2fd8dc971ec72e71e61372dc9e2d84cca962d38f727598f5a32e90860e38a162388b993bbca962d589ae0648b9a41f908a2c0902a32e88f63bb8a19835c18a835612f32b810284acf0a42c5f3f17c8c2e7cf8fc9849c96e279612305b807e06c611f3b09421843cb62843611b2728bb121ace1621a61172b389da2ed61130d89ef1843c9d62ec610b2fd8d497d7cb521fa9f5d841c8367f4610366d853e70760f783da1068409c0a15a9985841c52a1558552663610314e853e66960f783d9baa65985466e260f783d99621579b9183fc52a156855270d60fb14e854271860f714c852e65b60f314a855666760ef0268aab3179d8d225caaa225510f20d910d7f4c0ee7f448972a78aba501487f225887e2a360eb3208c7e2a3572f2d18a19503d40e2ab972d839d02a23d60cb836963d55fcc42832474f109957e1d360e33159d8d836d6363b09641831c7ea28550e34388fc5643d90e620821e67c4d6b56f8d6a4ea60bf3d6839535ad59e35a94462a882be0f583e62d592fe53183620be98fa3668b6678b959a7cb8f723dd8f5a78d838e0cc819203b95aa73d95a135acd6a4ea60bb0e48f663fa42ef3dba0a90b8c2ee00782e135ae0c65118d6a56795c682ea0de564876e571a0de56482be2d594c683682fa37b8e362b695a21d6959a7cb8f723dd9d6682f60df1a39589831d44635a959e5738772564a0c61aa95c9831c77e83194c6836cd9a0d882be2d58a1a4139d3f7599ef163ec2fa0d88aa20af8b5663e8a1a413905e7598f6a74f83a53bbcd9a3bb60a32d9a0a1638c3aa6388a19828cad282860d70648186834c7fe004d01200460cf02481ad832cc3e3a560c71f18e323a58c3e3a58e523798e9a3af8b727f960c32c58ba5642cfe278d8332642863a1b760bf32e9e364218332285885e82a60bb3b095c982dc7e22d060b341c801182bc0f208e60ab2d18b99829cd9a78b60a33948de63af87c67ad8e3e3a78dba36b8c7a824609f0249d8d826c45e13d4ccf3318cce30360977599f2d824cd02303608f4449f2d7fbc1ca7fb8965822ccd238f55bb2c088f54e9c1ca08c53a307283a535acd6a4e88aae56e4d6b2a88a964e94d5f35a8d5e30360877869e123a482d6820cc52209607f1fa82c6420607b0b19efd81bcebe353a06e25a60770d883a97d7ca127d788f981ccb527459f5e))) (q (q (ReplayFast.packedGroup 6 0x22f9ffb0729ff9203c80e24c647f394a3cd91eca720c59e51211c8462a364771d1839d444d1120e964732db9e1a3a682b61c789f5801ca62801646f1cd959d91ac2be2866467060838990ec18290e64630af95fd7edc02201182d97e8dcca06f4cc71cd9fb522acb722748132785880a36d88aa3319fa2333645f7868a362b09dad916c99a5ad64571509b01914c05e30b842d913c09a0ba644b6258cd67388e918b7c09e8b7644715c9b2d910cc6220a4faf3fd8fad7d5ca2a7d59e194f5c09a10d4ea37378ea14f4d3d64f4643f0c283b1029cade0b580a590ec2820a481c6262896190dc48e897643375999057d1c1327d1642f3da839d90ac836263886d909cc523139e11908c08e0b7504b4128f820e950f726f90f573acd0e73a641f764893d7c5df161b8641b02e804d905c1921fa908180be02e24d64132bb839580fc91680f5fb72d6819a0e5481b2068a35174c5d27ed92f1903c37280c640b0638395205e14a06c40a720590d2852a1520295d4b2639d497efc8be7ef88ed901ca6a2d06403206a32d8ffc2b6635606b07288be81a83958fec2c61cf98d54ebc69e1ad86c64eb56871fa96858fdc9c25aa5f2b3809f2937dcb8a20e8a0237d8a8d284d0d20d4486b2ac8b521fa886a28463f32b3a3c58fbc99674563eb72288ea6725fc31f99fc18f9c99625863e329b8ebd77bcabe77b63df2b3883a27088a5210c7de21050373cd90358f6cf2608e5dd326a9dd18f5cabe852a39d8f4c9c25ad63cb2e0a3c98f3cdfe3af63cb22f81ca2659cb60e98a423ce8f718f1c9c22e963c304c8cd730f8cd5326c40202b8c998efc9c6740497325c8471336cbde2fb8cd98eecbde2fb8cd58ede0ea335600b028a0094f5c7ea4f5506b3bf9069207dc1620763b3625a1a18ebc09a10f63ab2268ce18e9c09a83863a30aa86292ffcbe22ff8d498e7cabe77b9f568b8639b22290d2209610b2f6a10923ecd0e14948f323c8aee23e5f272219f258e5cc62241639307289618aecc5e8ae638f68f832e62e5db3316809676c638b0be93a18e1c6366a363832968b418dfcc4e3148a358decc5e10f63773948e9d8dcd23248e804d7fac8ae7fa88a98dbc0c2050636b25f898620e89ed8d9c0ee21d613b2f5a139204cac220463638d886aa1af95e18d8d3be1a493c57edc5d2176951d72dc8be07283a67ed896171cdbb68109c1971bc5262f59d8d710c7de27f8a8d6f8dbe2710855a14a9c45710dc761509c1d70fdc7272d853671059b766d8a0e6485c0f703856614c9c3d703dc6e1539c0d8d7ca5629c834d80eca6280e635b10684121a0633329b8a0218a86818a6c31a8cc83557e1dc5671688de71851ab02e807e05051a727c8b523ce518b46991aa013410f4629186013410b04280020434bab2719f85299c9ca2ea8a5e299897a2ce83bd831cb528314a272d68a25640ca9a6405eff2a69efd432cc3e432622709ea2997ffcb467ff60fb197a225810c52a83e540f225940d049cac204949f72d3a0410a7c9f60a74efb27d8ef98cfcb8e8cf62df316a2dd8d5cc7a19061ab2d8a1a9877c16e877618b021a18910acad27ad43ff0ff8429800ca962d1a0018b8cabe8b861a72b5a1a58d4cb667da5e8b2b09e89828e0a2637495f2668836257634f0df8b923978b722d0634b0df83bd8d1c3c20c483560759e658d0c8be4a3633f27f87de2b88de62a3633b26189dd8cdcec24b0633329886817bec7da1f89ef98cbcabe2d79e118cac7e21f789ca07b89798c9cde688a43370cd8a8d8c8da9218d9a5d8c7c4e210f61432cf8e9d665e14274d597365c9995825e096413631b107a19e15ba1c58c5c70e2d063133da83998bfca9a42858e32d598e1839cdfe8bf4b4b2d2899222fa0e682a630f1f687de8c2c12e2b788a5865cb46865a0a98c1c4e68af63032b889fe1f78dee8bfc31a2a362fb0c49dc18bdc7320db8391746dd2e7469e7d0bbc2ee0ea58e30b1836263862eb1cfa2e98bcc7da87b62ef2b6a0890c8c3222a362eb0b18b563fb62e72b89eb58b8cb5e28a62df2888829803ccc280350932a890918b2cc7a3448c0d427cad64275803600a2ca60385525f262cb14ba2c9600d8365f4853a60062db1d79d9d8b5c016617c02a06d583b617a2d6154856e60e62d75f485625fa4f430258c523d062d31178681224c89224d620f16f8501185c0b2883440310086158b3c0c204e62cb14a97e18b1c02206f585f617983615697e18b0c09286e57b35e997b214a97ad8afcc4a8aec09210f628b2e18a7e2e48a5a8a2834d5f0d7a65f0855a5ec57738ae97725de85525d962bb8ae97d215797e18aec55615a98358adc12a0fc62b331284ea8abc08610f627f137a27d8aacf963c280f98a9cf0a3e562a3337a29f2f98d49884c532884629b13b86058a5c94e4d2629332484718a3c89a050628b0fd825a0d4628732184718a0c0c202e85c95e0c1ca5e0627f32180c211c627b52f94b63b094b989dccee34c5ce72539ce55fed7e2) (ReplayFast.packedGroup 6 0x8e48cfa2bf8aee1b886de782851a0a68fba3ef8ee23fd80e20c19df202d486b564a61659485da080946e1e496461ca94de358966e2b58b8e48c923a3948b6621a9666758a0861d58e9e669859a1658ebe6448a8279681ca3428986598486b394946e1ca83622d583968638f563d781ca7598ffa4159662641a1aa35d89c2292965e806965a21a9675863d46e564a496063a18d81ac362064899681a661f8178f55986dcf6597509f0f7909d985cd62984e1a659b4d631de8d61982ca964284d63982965248c923a3b396762b88d61983c56663c660b37996763b3877a59466076379675980ceca59e65ff3b1967577ac33228680ee3669dea59665fb2b68cdd97de04e1719d0597ccada38f65ef3b09679979c72a8d663fb2d387b68d65e23366a3f92cecece59d484351b8b4e0df96460de83762ce8b320d78b1e2e4923278896629798b9a2628992597a5ea3d790561dd96523b38eca59d967a2b6a4ca37996662a38a1621087e606a893597ae5de0e465e70df964651b908a3d69e0a1dd9651978cf5a27da5df1cd9591976cada22c63af317a3ad935cc1e935400f31d8cfe00365d7114a23232a65d32da880a24c65cf269a0a956ec19256e907d972dd82343866214965c72799e1627a65c318d9c8596fca0218a6273030a27196ecdd60c28ab2072837296dcaf60e945d3174959e55385d64ca65b3652820662965af4048f0e03f60e72e3a0e5031c31603165a79699ab596ac54e6e265a76be853e652647b0c3a479968cb662e960432d99e6d20acc7e83a887a20a8ac63385b936e4a0fe8109c096e4dbaa6f585366e4659f2a882fa93c8652638659b2b18b6e9585caf3889cad965c4ae1259b818ecce528ec5bbf18f865a6ef65931399d1172bce1a72b64330aa9cbe1d68629414c9aa1fa90517acca3e90c8f552c6cb567ac40cf2b88de60c48b920f29e6e2c48b1a2c78a8e80680ce0ef658f7888b2a7c7658b0f28bb5961cae282265831cf8fef2d38fed95fc05a3068862283880295ee48a32c65771bd862995cc3d6637656f0ba835195acad27c24d637738d627ad65673798d6277365633a68e3238d8c7e407411b0c5811a74d655f3508e9d956d0d27d5639f2d790d28e7655730f8e31954c5e63f28ee6892654f1d7852591bc72a91b637f8df8a36786892a2b09fd5952cc4620a625b33ca259769c8de21787fd2edcad62ed4dab7698da9951c94e94f654309b81b994fd6b65c68eca5c9651f946a51d034c0d611c80d22a36267899842d94ec02a006814194ddb1e11e9ae5871c02a0068139867e19e8718576152996194ccd82102466b30d866a01c842d8a9c0628a9810194bcc2210b652b19ca509949c47e10b400f114800e1466163858a15e2295f370f4a115276c9da7cd65230f79e6d920c3e279b605f40e9d660d8a4817efcb5a77ba32e0ad87e67ef8389299c9ca299434f0d3a05e0d25feb9489fea27b483f20f88ad948cada2b489ed234c8d2261651f5b497423b2974d946e51a5b58ec25b2651b3b18ece5d163138c4905d945c2a60e06513103841213c62a78a983fd943d57655b8ec255e650b7668ea68958bc610265073078862042a2021ff6503312843d93fca0627e82e97d8ce8e7d84d8b362862193ec3720c283a5879cc1631b886632b60973078402720c7fe4008fa165bde9e0b1905e3da838921ce1e665b432b2ad8a4a0ca887171ecaa22d58e1a825a469346cd1a1495bc771e9bc61929c8171ec63218d9bdd5eec60e71e57b75ed97ba2d061e793ea1e6154855667461e793e99b215aa1e593ec56e15c855a669596f93e996e6598576879596f158996d93edbb665e855e6f564f76b59a1e2839ac14ebc7ae4eb93c993cc2ba05364ef40e9d667fe64eb2db8e523a464e70a982d9921c9b292164e329089523ce4a6707a8a660f48b162c7897a2a183bd937c01e00686f61498bf618a64db0158c1623aa4d721887fd934c2c61d19929933cb6e36f9e2d86cc36e86c635b0af814d860c3720eb616b0c68dee8d65fef40e9d667fb60af177a0ad433cdc22b190cd299c3d229950cb2b690c95cbca965cb60c72a6a0c546ac24246a5f8f2db9f8d7dccb567dc608727ea18181fcb6e8214af72678af581eca9a81e50532a6905180cca9a81f4a3b0dc81ca268a03228ea169932cdbe78564c72b18dbe79350ff29790fd930d32a88ececa4d64ea335c8d6661f8ea1412c9a2930a239259c1ca4128965930c9a292a64bf0b09ffd7ddc00a2129f7565bc56665b64bb37a8e3d92de00e14164b3312890539cc466140481b2aa881a7634e6f39b8e7280388b637a8e394bdd2f603b955592bca062808625916e45a5aa5e1f2b19e1d92ad03a75981ca7d2c3b20eb8a4a7d260b727fa0b5929c5da08d64a30c6a2d1927c1ee26fa49b231897d901c8c69018985925c5da56464932689661923c0da0d4648b40090a97fbc1ca7fb8a4a25a604f23189b6813648703b823985acf7a7599046421a16a2586483)) (q (ReplayFast.packedGroup 6 0x51b82be2d586c2071931248d922e06196467828f5e3d886c678d90563cc96760cc8a168d482f60bf8c3259b89b283587be08b41871eb80e651b80b64f1818a59982be1b09312061966e0fe89ae924965e07c81f6231a34e281978e5d480828dc4187262a35277a40e751b80b64f1818a59982be1b081c64c480e659b81868639652578873e51b9592925818e08e9eae0e24187039966e4c480b64f180ee5968ace7bd931236680b64f180ea54d80ee59686c64409675039c0b64f1818a5998aa251b82be1b081c64c4923648ba0aa800909630c8f3628c818608c907e03980ee03783660daa0d128cd46e02d93c64c4818a599a0aa4228f5a0af8377064838a1c78eed062c6c2071837607e81890cac9b226ba0c1062c0b64f1966e2ab8d9a51b931248d922e598a4929719d2e421908e425903a3fe9e363cd8a320ad8a865979e162da965a03b928e20d9ec692182320cc832a230896a12f8c1a31a8caa06282f60bfa0b12a1c0b64f1946e74b90963cd908a40a908640e819222f8a868f9a34208c87e620c965a0368ac22294a3302d93c651ba49274b908e78d8ffa422902a421903a5988aae3669dd25978a868d087e65968ac228c5dd336680b64f19e162da9e1e596967603b83290ddcabe0dd9dd27bdc8765944377366a32e77b82b61f986c251b93120dd838a39b81fa59848770f59e551b0cd9a4c488761b09ef659d80b64f19fbe59187621b196517efe32e77b809e2d78abe51ba346594872a3b1967a93a8ba6244a082262965e27081927ef96618d1c3d67d65ef74c4878e591a32e77b809e1f98b5e2af9ef639b966286a8ba67c98e317bdd46e0dba32e77b82b62d7923248e9e7a597a35290089123a4901e37a9ef5774e34651b4f8f02d93c620c883a5968ab67744e6f3d890323d78ffa02d93c651b8a865979e165968ab603b899e3e34a872d681928fb46c321d8b6621d9666863965236693122a196762b480b64f18aa251b82be2e4923248e8ba626286c238d8e3254d8a6e3788ca23348cca803965a03b990259789ba23296627b1901a3d69eee591837e39b8b418d1c73e5784a872a19665863c3d62d99d4677ad6762a1cd9e57848774c4966e21d9666863931259b837a2a1964651b80b64f182be2d38aae2e6908e78d908a32e96520fea34a0bc8a8a1b186c259d9dea54d618f0de96662a18d617e3ce1a59d4a8751b80b64f182be2ab836e061907d21dd66e4c4837a51b80b64f18b4e2ab8b9a4239e363fe8d9a2a1965286396462db8cfa5979e1659680ee0ca9f8e59d432b21d82b60cc8e1e0ca4cfb51b80b64f18b4e2ab8b9a4228f5a0db9e7a0ad877e4018cf9863ca861d89651830d65e7859659811cb6e2d05ed759e8ec293396752a1d66e4c4837a51b80b64f18b4e2ab8b9a4238ffa4228f5a2a19d0f59187969804a87366946e02d93c60db872a7828a260ad965e7859e1e2da965a8d9967502dc1da02d967a2a18eca3b1a60659b4a8707680b659e9d0e0f28a85743c1da51b9d0e4c495e21cf87ae02d967a48c923a53783f60d88ad62d98ec62e996762629e8a5998b560b18b1a3d58f5e759a4aa41583aa5988a3e86a89c2285965e1fa96597a2cad62d98ba636fa1ee40182d67b08e3237a9f2631189128115d0f07680b659e9d0e7708a8577cdd6681d5dc30f798dd743c1da02da5fe59e4bb72dca4052a1ceca59b437b0de89b2596486b0f78bb5076d652984811b076965202d967a0468f5a2a1886a1d7964521ad46e2d39d0e56487360e482b640196660b195e1175c5d67b543774c4946e061c18e564411b51b8b4e3dc908a04694de0dd931241e965a0de81862e6437b26ba492741965d0ddc0b659e946e2d3908a3b096762b8811a5378f720f681862e6898a21a9e6a0d5965a04a89a6266965e59888c625f897a2a08c8e88a8e3636e8cdd061d46e28fa075046d08a02d967a48c923a0c483c60ef83760de811a4c48a862b8a345046d46e2d3923248e907a061965a59d8ade770835604680820135d0f51b83620db94de358c76259141db51b965207693120718b4e02d967a48c923a35896460db87765378ec259d83ae2b88f727598f5a421907a5969d0e599a0aa26ba49297d965d743de8a36f8f9e743a471427c0860d24d631d7965133eca8659e4aa70ad9e79076c0b659e81da2a1cec259d41db07681c62a181e65374a870f6946e2d38a862e6a0aa2a996665968dbe7a49e692a1d46e0d8908675983ad076c98a076965a26681ee598486b51b82f27a48d9a36f95e26389665076c3da48c923a2b7812e79a834a2a1830e229809e076418797b80b71e98d6259b80b6427931102dcd6259b8ad602d898a96840b751ba6165948792591872a5378d6259b8ad60d880b643a965e2d681920e5a06a3d596627598d760eb81c6830897d02dd46e98596521e496461ca94de358966e0d88eaa48d922e21a818a0638192061965e27389ba596966220d81ca92aa1823d58f723de8fe2411896a) (ReplayFast.packedGroup 6 0x2923248ea0c6217965e74b8b7226f88c642281e224d8f5a06081aa069838e88f804e0db94de281a34e591418b2e2946e2d380b64f18aae28587e6002923248e82fa53781ea062965a831965e2dc89be231897e25e81e224d89323238a6a06a81a6351901e7918b41062c00a02d93c60be94de07a82f22ab89c674088420ef83ce5948eca59e8eba9638ada2ce415f02d93c6062965205782fa0a7c776537415f057965a415972e51b8b4e02d93c62ab8a161f98d9a0cc80da7e380b64f190ee54d86ba578418b980815e59690565cb8d9a386818a59d415f51b8b4e02d93c6415972e366a0c6266965e74b8b724228f5a0578b020e495921d087365949e2e591415f02d93c651b899a74b908a3d6908640e88362d38aae4158a161fb972e30c89f22dd895e4a382fe057880a0d982f60a783923cf8efe36086da3ac8cf63838c723938ddd057c1520578185202c9f251b8b4e2dd800a08080b64f1923648b8ee23c7880a2a18bce35f88492a1cb4e2dd8cf6212cf3e0d881cd202caae2dd8c7207382fa3bf42ff02a82fe0cc437b413903a75241270f99d45002d312049898a0029eba59b837a26c89ae924965a59788c620e880a2b08b6a2298936434a055002c1264c49666212966e26b965e92488c651b80b64f1800a63e94de0af8a86591a34e0b887620fe978d2a1c0b64f18aa2002946e2d582be286905e3da8a330dba5e9212c0b64f18aa2002946e2d582be286905e3da931263e94de049898a8d4884a59d96523b19eee59e879659148d72d5a469212cb66049898a28c412702d93c6049832b59486b257841270ca946e02d93c64c48126591836e2128b622358a865989cf628c965a03b8aa60f58ba253782fa4e88af67f38dce3288e1238f96752a9d46e0db800a02d93c67d6966697790912a1cb6226e8a33002931202d93c651b9eba2ec96660f598fa537484b51b8126591836e0ca800a02d93c64c4965e07d96662128f56759a3467bc94dd212d46e2d680b64f1836b79f95e107dc2be2a89f71049c1260ca946e02d93c61d894de0be88d621281f63dd9e360da484b4c480b64f180ee21248d702d93c62ad884b73d965907dc32a51b931202d93c600298fa5998b5e2af83620be93a20e9966207189ba7419f76750412751b931202d93c61d894de0d882fa59781265968ab603b81f63d4423b0648b5e2af8a263d79e360cc82b68e7a3d661d41271d894de4c4965e51b80b64f1800a63e96660ca8b5e2af812608ea3c6598423b064a05e3c993a5049c762537884a07d80b64f1931203a9536036965e51b800a63e96660ca823a064836279e8f56817966227088d68f7883a04981b22889931212d31251b965e06480b64f183620be81c60e98f723de8f5a3cc9e7a0cb82310cad46e02d93c659b8b4e0ca884a5789d1a358484b59486c357880b61ac93c50cac32a59780b64f1946e59b9d2e4239e364219d662ab931253782fa0d893a20e996620719d0659680ee0dac0e60cc432b02d93c651b966e74b908a3d69312064832a039a23d0cac00a02d93c651b966e2d38aae74b908a32ea46a5998f5a4c494de0ca96460db8cfa289872a594432b02d93c651b966e2d38aae74b908a4c4819240a8f5a07d95ba0e28d261c79fda51b80b64f1966e74b908a2ab8b4e0028cba91a8b6e59941f702d93c651b80e70ae95e1002d46e02d93c64c48d9a03994de0be836207d800a03b965a0ca966e2d39d2e421908a7598f5a0e98206061838e59982b62b08b6e786432b4c480b64f1800a03b965a03681f603994de366a61a51b836202d93c6064823a59982be2a8908206187e63d5a3de817966108ed46e0648b5a0d880b64f182fa8cb9dee1f982b67ea9e7a3dc8f6239b83a640c966207188ee22e9cfd002c1f651b80e6537836202d93c60be8d9a4c4823a599800a5978b5a064832a8cb9dee1f982b67ea9e7a3dc901a3d38f6239b83a60cc903259881c62ad88ee3e3965a22e9cf90cad46e07d80e6537836202d93c659b9d2e74f9085002d31203994de07d823a59980b64f182fa366946e785965a2ad800a0cc82b677b9dd259b8ffa84f400b4c480e653781f608e96663669e1651b836202d93c60be8f4a78d9d6642393a20e99d2e59881c659b9d4226e9dee2129f96002423b51b836202d93c60be8b560af8aa20cc8f4a3d39e367598f5a32e908e4e8818679e8a1674b9662060965e1f9966e23181fb2d889ba24d41f751b80e6537836202d93c60be8d9a4c481f607e96660af8aa20cc8f4a3d39d663d683a6083818507ed312366898a0ca9eba59b41f751b836202d93c60be80ee088821659683a63dc8f5a06196660ca9e1659b965e2a99ded061cb560af838d039d31202d93c6039818603680ee03a9536596898a07d9f3a59b41f7596898a924883a07c96763b38ec2594877e59e41f3334a5d9061c0e626286c24c4818659481f259b8b660f58bb107cc1fa924418b2b69eb5061c0e626280b64f1818a5998aa2)))) (q (q (q (ReplayFast.packedGroup 6 0x19793b5206c2ca6ac8d26212884202484360b29ab2349884a21080922aa9b163098eba628847620689063128c626c39b06218880240390b23878cb5200c06221888029358a0a23682ea00e882d206c2ca6ac8d2621288420248eba6289a263be9b0676ba44224988193bec05a11d82ca6ac8d2621288420248f364048f0e0cb8efa2189b0e3d3cc4a8274f3701682ca6ac8d2621288420248aaa6c58c26775886276f9b0d3aec2ca6ac8d26021a2b26c38c163ae884a2108aaa6c58f3611d84ce6b68c6e3878caa4299d9a89199ee3d2c2428154f3702184353aec2ca8629ab13acc13e00a81ad393c25e383c07e94e81ad358c8da1ff4a1f39e8e8a73281ad0b2cd2630b85421569afa15c994628798a238382ca097807e5eb8eb237781ba06b8d622499cca3979e01358c54215c99461569afa28798a209781ba01f81ae2338d261bfcb7224c42cb3938072097807e5eb8eb2377841e3cd8eba06e81ae2368916246803a7328d622838f120b286fe6bf4f37097807e5eb8eb237781ba06b891a39e9cc9383c55a1509afa15c994628798a2097807e5eb8d263ac8dde06e81ae00e82ea0b68b6a2b29cca383891639e9e11383c54215c994628798a201f855a6be825e34981ae06e8b6a81599ee2338c2e24ca5d2288a53a3ae847613b84d63839ada3cace1e39bcc6e369c0b29754a1f1508572651855a6be8c2e349841e036805e3698d6212b8e6e689808e3cd9b0a769885e4038f2a3e581ba06b842e00e88ce19682ea24c8a1e6c54f37023826e06e81ae236891a00e82ea0b68a0a2b288060d59e12403831a3e5a1fa10b86366bf4f2b080824a09b99ee6c280aa8819da5369cd2612b8f2a369832e3934da7349854215c994612b8f2a025805e0368c2e3d3842e3e18f924398da63d29b15369cea60c982e20b68a0a0a582aa6bf8d82369a5313cac54215c9946025805e036855a6be8c2e3498e6e6898f363d3842e3e58f0a3ca80f93d3cf4a1968eb93d2c096288a2de0ba82e20c39d353cdc20202581ba815891667b82166c24f2b02a99ee110c1661104efb041810a02a820281599ed39bc32e19582b6036834a4ef4d6339b9ac12a9cfa683b8c5e2aaa09e11d805202880863be884a358a5921328f2a6c49a3e6d98aa66dca38e6bc840605587d631b80ae0418f027668ed2895829a19b85126cf4f2b1539a266c19b0e6b68862936832e02b8f1f4048f0e0414efb11d9916210995a654986e96484ca30a9956650886231b80ae0cb81063c3907232b4a932a4994e651854a6564eef6ac9ace1529abd3aedb161509b793acd7aa15097bd39bdb661509b05393e1926894e131669dcd383db0e1509b71377cdde15ba455377db1214e9b5135fcc6e9754d6362e854e6284cfb021a31d33dc7c21814ca74d0819a4b84c7331c9ab215a9b0131cc54614f9abd2f3ccb284a810528ce0ee2418c123158a312f2e23232c4a3396480560268a3210d84761328ba21539b726d98aa66bc8c6e02b8cb242a90b24008f0a1ff81960404ba36c49b0e6c19ada936886231ba57925ac96a06381965284aa76dc88626d94a3328c8aa52cedb0e1519b4d2a9c9063128c562a94a331539b162418c4a28c4aa76de8e1e6dc4a932a49b121519b512a4c5761539b012a1ce1a3889b7528cce1e6c3496b4d1819a4b9495f257994614a993d257c55614c9ab10dac1ba24d9afa65285466c78e8e652853e6ad85466c78e86315890668aa0e26cc836a0289b22283934e0638196526493721281ba21046ff1bf8d9218a484b21285661539af9212db1214c9b2d210d94a6568536651480b04a9ced176c1ca0d8818e17682363c98f2a93b8f5a90447ef40f8f727d246db2b69fad1b0cada37ba0890dec37a831436b028a1550d9cb56979432b20d88be90e9d150bfc60204a82810bdc30a376a5b50a7c8362678969062c7d630c87fe3ff900a4398da22f28d823be8ed1057c2be28540e72db89fa4018dbe87b8e92027861a82040b702d93c651b80e6002946e057966e2d986c259483e604989da7959f5a2eca10e59d965a2a4966626289ca5978b56598a0c61fa88be20d904e4169efe40e8ce640c8ca6258a42a745953607180da06086020a0415f062965205796663b2967a3b39676078cdbe2b19eb5062c15e59980b64f181e23d59d6606296467cb829d078d46e2d380b64f182f60579666062c7667b5415f02d93c62ab946e2d3815e3d39e363d68cba423972e2859d2e366818a537a23e8fe88e2594a5e2597a136591418b0578f4e3d681e25948d6251b8b4e0578f4e3d68a31057c0b64f1946e2d3815e3d7818a0be94de07896521d882f70da9645078d46e2d39e0a743418b02d93c60578aae0cc80da06294de1dd8329062c0b64f1946e4239d2e2628f5e3dd800a0d8a23e0e9a3fa06081c659485fe0a1415f02d93c62ab946e2d3800a415972e28587e60579662062833203681e2596883a27188a62b69f8d078d46e2d380b64f18aae28587e6) (ReplayFast.packedGroup 6 0x32ba23275a407702581ba1d581ae2498e5e732401303280da01d8a92200854e14d82ca0da9ab664f9aca0049a1e0d2832e03f9aae136858e67981626b1826e33d416302a806230a885e769821696b40ff687832e153993e14d9ab60188c2a1f987d602b849603f9ac62178f1e76940ff687832e5e997a209b80fe6ae81626b5a4f61fe865e4ee416306e89022468e7a2878b4200786fa15e40ff125829a18e840602b86721128fa24268eda1438611004c2ca0da8802153993e14d9ab60328a92023844267980aa00497a60188c2a1f9867a0c982ea2828aca05890123c38b6e7848e7a821820209b80fe2179ac5058c06230a9da63588805004c06230a87d6101803a0a581ae092826e6799ac605880aa0049da519ec08e01887d610182e278982da28288da00e829620181ae404824a6798162816436b032806201d8a9230a880215385360da9b2a65580922aa9b7619e89062f68fd211d84ca6bb86fe6ce863e19c8aa60b89e260b68a0a2368296201a50a3ff4aa76bb9b3a19c9b7618f80da1f999968a695d22179b6e09b81ba06b891a00e881a0ba46ff1b9a3a119ec0922aa9b7603687e668e834a0cb865e2838a8619e436b200854e3498f4e9648841032c076200854e14d80ca0da98a661ba30662d436b8aca18a6ca40cb0b2989a0b280766b2880214d9ab6153993e032889a01f825e1f98d2606e81ae05c86fd032c4ee39340772a487e6200854e14d82ca01d8856218885a0da8aa65e897a66ad993e6269ac6032808e06e81ae246802a00e813e0d08a1e85f4aa7026a0ee2a9994a6299b2609881ba06b891a00a803a04f82ea0d09e112a9e0ee026a18a61b98b2032893706e81ae246803a0ba82da206caca784436b01d886220085360b2836a687988e8629a290dac2ca200854e0da993e01d8862626807e21685366ad80ca5e997a22a487e62879ab664f80ca3289ad693d88190dac076216886230a87e6200854e14d8d262a9836a2838ba265298a66c98262387865e24d88da36a8f112e8c36a328a18a61b80ca206ce1e19787fa38c962d1feca362da81b919ed3c276893b90dadb3286298bd032c25e09b98b101dc80215385360b280760329ab63f49949032c0760328fd220080760328c2a1538d262a98436862995e026986e6458c623ff9d9a100858a65040cb0b280ca1629aad032c2ca032989a1278ba1032c2ca200854e64f825e153993e01f8c6e1268f5275aa056679407730a880215382ca11d80ca014806201d836a4028c6e19e993e6269a1e09781ba06ba056236803a6799d6a3e890021fe8a0a0ba467b0da900a31b847630a854e14d84e22aa8eba62f9d6a3878bc90dac47630a854e14d9ab66298aaa1338efa6cc9ade3878c6e2f29d69032c80215385360b2836a2f18c6e0329ab66529ade02484ce2aa98a66cc881a197863e8279a2a6c68bda0aa9cbe19e82ea0b68aca0d540cb0da8c6e2f1880215382ca3e3900a03284ca65080922aa9af6206865e18fa09e6889ae22f682aa72f82ea0b68aca81440cb0b2880214d854e0da80ca31b900a02a816211d8c2a101993e30987fe7698d63236a5426b14c271f58ffe4048ed23c3829604183260cb9dde68740cb31b80ca40a8c6e132994230999e9032cc6e2f19ab665299f23be9ade103809205980ca3ae8aaa6cc881a197863e8279a2a6c68bde0aa804d0dac47630a880215385360b2836a3589ab66528efa0248eba2aa9b32387a57e32c8f3668a4d630da8f4a11d8c2a200854e41f84ca403994267a8cb2024816609290aa06d9002358507f0b2836a3d2902b679858e6ab436b11d8f5230a880215382ca75a902a42a90b24008f0a1ff88da0da900a02a8102080907e13281ba64f507f06e99410dac47620085360b29ab66b7836a133820289b98a540ac47630a8cad403c4ca6508e1e0248aaa6bd500b3e3989e13298993e3c4d61389aad3d4cc2a88d4f4b11d8ba2200854e14d82ca3ae8efa138993e679807e097a0553bedab665299f20218f493aed89a629986e6208c2702484412a4c80214d854a0b28d263bb9b1e2a4847613884e613298aa6d39ae62e8cc6e2188c2a88d84012a4cd260b28a923bb481b3878c2a1318da24378cb5200cc2620682ca6ac8d262008aa66c5843610e809a0218c4a68998a26659b0e19784c60cb93952a4cfd22a4480311d8c266c18c2a20688560b29ab234988022a9a59286284ca6c59b0e6289ada3878c6e2e88cb295f994642a9a260248ef9200c2ca6ac8c266c18c2a206885611d8d2621288420248aaa6c5a09e3129b0e3878cb642a90023189a2620098a204c813624d9e160b84c6301d9dd5309c2ca7909ab128cc29a94a481b0b29ab22069e426c1481b34982ca6ac8eba2068c6211d84e66c38c161329ada31b98a221887e62a99b163098e1e0268a3232c99463cdd0aa3bed0022004c6320682ca6ac8c629649b0d318c2ca6ac93d63ae98a20b29ab27649b062188fa66c58c2768998a20d2832e)) (q (ReplayFast.packedGroup 6 0x318800a511829656f9f5a3ff8eaf24280090cacc6257381da3b1959e35a83261bf88362158e0a0028b663c4898a5118eae4bf8b5a0f99f5a7ba95be7bfa0c60a59eca413905a036860240e90320ca4f8f2d9a52135acf8e4ea46ff076800a1f98d6a7d68b5e7aea2e226282b6402900e3b1959e0f9a48224290124d786fe4b250130028d6a7d681da4038ec6567890a0f987e68b882b67ae898a2aca1061af92f9403cc62573500b00287e635aa2e20ad9eba7d68c6257381da0028ec656783d63e3898a20d81da2ac93aa3ab9fd25314d6b3e38d6a5114f8f00281da3828c623e383e23ffdece5674f8f810800935ad3aa56f87ea3e380ee4028d6a3ab8ffd402c1da3828c627b34f8f0768e0a3188f8e2628ffe7b38d693ffdf4e0024f8f37381d93abc00a56a89d64bf4dcf0af8b562ac8dce3889ec5373d01a32e9ea90a5cb562ad9f4205741db076829657246f336fa1ee38c888644242971bc959e0029ea64ea879a0a546f395c8009076d5ca07694c5184c1ca0bd41db07686f21848b7e0028ad24ea95aa0be8b6273da1aa2e995a256c898a2758ab620d92fe2bec0ee0729fce4108ca238f8dce290caf63bf8afa4e846f3184800a2b486f2869959e47f92024bf95aa5119e8a73da1aa0d895be56895b22a681ca0bd959237b8e3678895891bcddc200241db23686f2076800a1eb92fe2d99dc227694464ea867a7b49d1e56f46f31bc8326080800a637859240249672d683622df88be2659cb64e889662908f723ab8f391bcc00a3e38ffe26289c21bc81d91bfc3629879e791bcc20223695b292a81ca3c994461bc86fd402c3ea1eb8d693e3cf8e5684fff8d480093e3d44606493aa47f92020d8800a7a295be80c9589076c1da5674f7f2ad9e493d4cb629204f4b2728869393ce225724c633938c613cde1522aa4f130029eba35a8bb13becab603b9fcd3a8c00a568a3f256c47bb37587ba90f4e4f3aa8612572879e1a780b5294cb56748496327c8a51232cb5a064836282f9cd11eec30a2bd46f31ee9e9919ec7b61f54613002861219e842a45f917a959467b5138613076959e0028ad22e186f2184920a48195ae2d89cf6569867a38c8e3e3668dbe36e8dae29b8dea570958e303901e2a682c61cf88ca7c498d519ec61200286f256b8ad22d88ba62759302076959e7b4898a86a95b673d95a6481920a3288cca330901e19e8e363a48de2737467b20d8d9a36f95c25638b562a682c61cf8a1a635904e416905e2c0903a3398f6a2589ec60818389184c00a076959e1e786121a186791bcc1da0028ad28d49ed226295ce10aa01e7c28dbe36e8dae3288cd256f958a47f9202568a07a357883656c42cb0d89091076c00a1eb98de869859235a400b3be800a1bc8e4e3a89ec237a8dee7a48e325118ae25718eca56783da3099e6a56281da3378c4655fa1ee1d495be2879599002d58a57194461bc8e4e3a89ec237b8b4e0b28efa3b2959e56f800a933900656682b63b6c7320dba0ba7b842cb0b295ce28295c651186f23938ea27b08de237a8dee3b2959e0028a1e56687521d88eda3a54ea30b295ce3c486f236b8dbe36694465718eca56792fe47f920256f958a2a582c686c9ffe56689a226b89b2397875256c95aa5688b723a8a04d3c7c36227d8fb20ea4f135718efa3b2959e3c4875257186f236f8d9a51195be562959a2a5a1b13c4ce4e5718eca56783da3c3c5fe1f44efb0b295cd3b6c11a51195be47f920253192fe737830a0d895aa26b82ed3b4c89a27b4e432a29cd604d8e4274e4ebb0be89f63ed8331393d5c6393959e0b29ea1164cb6e27ea1ee36f900638c8f9e1f68c460279fb629e8dea378a4e6303901e1644e4f369a0de4ea4dab3959dba84246f30b286f1369c76a02d42cb31895c647f8ece5728de6480a5661e79ec20b24d6376283fd33dc0629354c631de959d309c3da8054bcb0b68a292e8e5966324aa73df9ff12a4c042012838282d4a1f7b8836e1cc8fea3d98b1924dcb52414492785d8fa63a5490b0f594c5200c3e684647fb0729fee8f647d72d5a3591bfd4464bf95aa56c86fb2d6a0691bcd5ca5718ec257346ef2649d2d184d1f247b8612563467b47e959647d86131e4a5661d59e05164dd963a44407266a0a90b2d3aa0a5c69a56440ff02a8862040a12a32d40cb1bb86f224b40772459f25004c2ca20080fe14d9ab63498eee1f082ca200854e03f993e0049ac214d9ab63498eee02597a65e8844201d8756679825e09b8e5e6269ac61bb82968768c4603242970258909032daca30588660329aae3a29ad610190a641b9ce60a5450f3119fd5101ce1e21984c632d436b31b849a36942971649ad103fc012200854e14d9e426c8995203f9b5e0248aaa6da826e0a59a36197a3066d88e1e86298ae0d2832e38c93c10a5c0922aa893503fc54e6548fd2153995214d9b228c19b6211d84e213298ae6ba80fe879424b0cb805a041416309b891606e40ff4299d9a10040cb31b849e) (ReplayFast.packedGroup 6 0x82998f90bdd29a44891722a882be84186ed037d1264ae91222b48b8604680de4a6923e4648362869915a406924a2a88b560af8b660498a922e9912e391898a0bda1064919cf649051274ae91222e191268c087ae046836645ca35244a89d646d92224a48b5a967512b0fa98dd449c026012804200d91268dc43af0d883ad449d2ba46d87da87b92a68ba9221446c00a403c742176411b04680de44680de4958b66403512304692b1446c78e49451172d883d2751510b037879249551030ada48d046c11a426c0de495411b1e4875e4b08eca4a040df037811a4ae50530f99f59373c3e6843411b04690523734cdb2d39d21228cade1f687de22888a604d8cd91dfcb8e1df50533b0877a4b04dcf04680de4a692b2869917246d87da009804a4068b660b792a671e91da0f58bb27f2898a8ee92860af9a3668e8862373502b06580093ffdc2e70485526e54f830f0831279a4bcb1f680260128b6e2f2411b04680de2ded2824ae8ece4ac411b03792822de86d64ae811a1b191712dec0de4a089634ae89533b192c1242e2e283ba32d046cb8e2d98e527a98a91037c0de44092c1043cffe18f9a91037c10e4a0811a03791da0c7c79a02d411b046868e48840df04680de4a6876a02d831e40a8dda0be83723928b7a41489f22a89f2e3dc8f763e08f3a3bf91162548eb50c7cdda0be837239280de4a68b7a2ab9ef23dc8f8240a91163ada4e22588365046d1720c7811a0f1890a8be4eef87b82e9046d1da04680de3bb830a4ac909a0d951031de831d43bc00a437e31a86750d329e8e35425dbc61949bbd0c7c10e4a0411b4258ae2037810e4a6804200d811a44d92268c0831e47181fe0fd9781046c0de4ac810e1da811942fe02a81d50974258365426d0be0bb5097282810e4a083da009804a42582ea0d25097043928228290962fb8bde04a9e39425c3da009804a88a82ea80e502b40a91ae2d5905140acb4e2d190293bbc3720db91752e7cb3e3a440df04392828698ad204380de4a0901a2e788764734b9f4a680de04392823bb909622f88da009901a01282de2e186d62de804227c8b5263783d60f9917606c91260db82be265819279e99323d58b9e3cf8e462a450972b488764534eef037810e4a08eee2d89d460f591d93bbcad221d91c91c8c3d263740df043929a03792826378b661f6a1ee0dc83a22e186d60f98a9239187223bb902a4d38b5a0bd4eef22f83722de91a63dc9f2d1c8c8be0dc8b7a459911a4698f7290342f70bea3c9037c10e1f6a1ee637a35203782f6275911a4d391222d5a59e44a42f749983e644e40df8d4898a2d987da87b83720e88b8638286d64a68b7a009804a01080360bd915e4a282fa27c8aa24e88a924678f723dd8e462d598fa0af8f5a32e9e3679f8f3a057a1060cc88c201880dd0bdc37245c82fa4e88f7678d86ee0d98f7e0af91b5043c7da043909a476837242582f6434915687b8eee45982f245499061c88f723d68b1a45250d30bd90962e1a30202d42f74a6810e42691da42591722e183721b590de2d98a9239490d207292920d992c21bb8a9a0bd50df46d8366770872a2d5a06a451509742592b1426d096043917242692b1434d14678f9291202c3c2202509b0f298dd425d096476909a0dc8eca42f83660bb82f28cf92c142fd29a262899a26892868c39145426c10e45c50973b287a64b044070c4a33d043c10e1aca2f248543671f6a1ee4a9410f4a68366425908e19b831e2b6810e7bb8f5a42292b21019285043d1ae3b2810e46e50972b4831e423c69a02d46ef73d92850d9c6ee1f6a1ee4a9836646d46ef4a6908e1f691de394a1ee2e391ce1b591762a49eee2d98b723d691d2472908a1bb508f4768326423901a46d867a4a9508f3b291ae19e905141fc7da87b92a9414c7da87b929d40ac7da009804a010803687b9189043c026012804200d87a2043501b1f6802601282da8b84eef37b8eed403ce5e403501303b9879403cb920dfa0b5402c75239787da0098c020128bde3a682da8b88dc91dfc77e3948a913ffda9218ea3213bbcb862b49c41242e2f20098909377cdde3bb431f37b8b920c79c413edc3622d387d21c7a0be7bc4f134d6951a07297253bec7369024eaf2c7a1413a8c2fa3be4e4f09a81b9062c22617c40df03781892cecb3a6554d6b082986d318c36e2ad87ea06482be420490b01282e921bd8c21239b81202c31220246ff4119d490efde363df4297394a449079d02623d41db0c481e60ef400b0028b660a581da4038ec6567a1a63a895a24ea9cf67f289da56a92fe5118eae0be89650a5c1da3828c627b3800a2d98d6a0c986fe5678f120f9890a0a595b235a82fa00289ba56a94464bf958a0d882ba79e8fb63df46ff00286fe2d9800a79b93a91bfc00a2d9800a2ec81da262800a7d68296382944656f95b20af89ca26e92fe56a80ee39399010cac0ee2ac82fa3889fcd0a5c8360768ab21bf8d6a0ca899e03b886e4059d6640e90be0768e0a))) (q (ReplayFast.packedGroup 6 0x27e8109108c86247b4073517806b0af9629014c07260280525ff8552128806a3e28fc6108442728089fe30fa091108d7fe75f980901ac0525ff84a201c980a154844a108842601a8c2e607406b27e807a01a98123d0976915acb2e2c48e9d014c052113c58a5fd410b2158862219981280f9815022c0aa0848101020c862555407311280525fd89fa29b8a560209792022975601c97aa11397fe128810a606856a6098e3a387962e0af946115ad7aa11397fe3a1981e1568009042c9fa13795220af942d01cc08a5d580825e4807211280525fd8a0227e810a8d7844e5ff84a215a84de87aa27e548981219b8c3a283842e6098f923108fda2f18dc915ac082042a35e11397fe128979201c844a606a52e3e48fda5ff981a38887be1b4444f022975601497f609c87ce11344d76068a6e295982638e8e1e54b444f1358605042c44a4ef408b020979211280525fd89fa29c8a5603684ae0cb83524e593ba022982619a8a0e3e598123c2844e13697fe042976a155939d042c9fa025a54a01d8856605822a042444f6098a6e295981a38e8e1e4f0408b1128a560208a7203683525e4832e12b939601c80525fd841e3a1981e9148f963c2808a5da844e5e180aa04180fa085821260597fe13681626068862604444f03684122cb8b2a1708d221638a0227f89fa141a4b6485408327e8a0610282ea027844e3a18082609444f604844a5da8b2a2c4981e24f8572560408311289fa0b8832628182ea020975612b809e6048c3a102976a01a842e3e48fda4398e1a1b3864619b92f9112c64a195865a6029792609840a0229769102c08e93f408b3a1800a15c981d014c446014864a18d92fe45e980a1b99805014c47e27e80523e58f0a0228c3a30b8c36308981260798266068f4287a976a5d5806a02b91d204080fa215832e8b79791022c08a165847e102976a1128672601841a02292ca280866e281862e1b9980a111841e5ff84f2154951d022c05211286726018a0219b8a0618b86e660286d63e48ff202297fe1ec85521d2408b11f8052022981201e9786899859a608444b0148f86766847e113844a31d80b260885c65e1440b11f80523e19d9a3a98822102856a4a697920e187b61d3529b020a4fd4a2c386514440b602840a5ea4bc738286cd102c9225e4920260186720a6840a2f1844d480ca0228186e618a492327e8a06020929d208c052022981201e8f963c2847e27e975602b91d24a280fa5e483260b8408b3e58f0a4a6976a0228f9a41c847e27e8822480975687a888a606a03631b8922609520301a847e27e8a0602b91d24a280fa5e483260b751d30819201022c47e022809e5d5979202b832e4a291d2480c21e5e185965ff48234a6976a01a847e6058822022809e5d5979202b82224a24823605976a3e690723e58f0a2ca89fa2c492026068c6e32b885680b8821480c9fa87aa54a5d5885602b92014a6cf9a41c8f963c2847e27e80964aa981a87aa54a5d5885601780ae041913a0c9929a5e452ab27e809631b8cae32a8856387a0366094053014847e27e8c3a30b8c36604981e6098f425daa22e15a8e866024053949805201780725d597924aa97a94bfc6364bee4ae60152cb01f89fe281816690652ab27e8a064a7c33e0b7529b27e8a06908528f295a3814a2c48201786560cba2aa949525731da24a494cfae356524b14b99d1491c536241991d15dd24615d998615299a515dc5761539c09491d9b270685467185243490855615985326e7524348f997a14a999948fc536156996148ec55615997e548dc65a970523348286e6043522f2a69e61482d20a83e9a561969aa5489c2f60fd52173108dc9482e0fa1928652697520733fa25e75485191c4c7128c55203088810147fd9b666a495f257a5a547ecd5e80751f70cf985e7e551f32d5a59d47bc06282551df018a505474c05689a477f1d9877d0bfc3da0bf415f2a8815d473cc2a7694647191a26145eca0645e51cb14da259235caa223551a78ca80dd433cb6a43351937be80dd462caca81f517f2e2a40545eca728cc51773ec8a25459c2b63c7515f37a8c8688a50bf2d390bd456c7429025157366a3fd454c07e815514f21c8009452c07e05b826206b513b0cb810544bcc2e72e512b156856664f5127449847e122849a6ec512744984a212c9bed449db7e12f9b85448da4e6469a5a1598009442c9924d2509b85b9411409c43a10d8bd60068525406d93a18f9925402cc2e887495317998fe11346ef68a9e0e6c6431704a9df9013c2ea013831642d42f72d98bb29688ad60fa40df42680de1bb89521d982f64ac49531bb80de8cd92b11bbd09a037910a1bb8b66382928286990091bbc95203742f73b3928108dcdd60c09061046e1a640640df04691da4488b6603741270f9a115037c0de4499281037d122920901a4a991b644892ba04991462d591224aea4822b48ba626280de4a681ca0bd86ee22fa05e064a06a3c9902608d88f615880091bbd15e) (ReplayFast.packedGroup 5 0x16cb2e8f8405301497c6016a2b201497c628089fa29b8a5604198263178e3e3724107041981201697aa24897922838d9a60689fa29b8a5638e865e387962d042c8ea47740839228cad016d75601497c629c8a5611297920d4832e0b9981a016976a02484ca0428aaa4ed865e609405b0b9975601497c611297920cb8a5629c835201697fe27e8a6a08780828029daa22c89d24b3408301697fe5d5821e0b9981a01497c6020844a5e4832e2958a720d484ba29a981222b91de21888ea4ed981e1978e8660942e75d580525f1844a5e482e65da8386134805274497c50e1d7f602b805601697fe08784ba020832e03e8f02480980618e8a310b9c0523d397c5020c0525f189fa281a44e6028a062808b2e2cc80821c6862619b875a19d97f60b9976a01697fe1ec9792193838651642e701697fe1ec848a01497c6851981e15882e68ac981a31b89510b9c0525f1809201697fe1ec89fa281975611382e65e4832e19393b1113c9fa2818a72295a56d020ca02281862a11384565da980660280525f18a6e29c86321a080825d580861338435115d80660280525f18a6e29c8092115868218c84d6134a501113c44e5da80525f1a14615a44d75d580525f1981a042960e132c9fa29a8a5622b88b2245a009115c05a5ff980a01497c6851981e15880928ac981a18c87b212f845613397f631b8672254445701697fe60684be01497c68de84d5113ca02281862a601980a01497c61139756021843613397f619c8632602929a4a29791113ca02281862a601980a18c8083036980a01497c629c8a5611297920d48081112c9fa281a44d020c3860cb9361016c0525f180823e9844a5d580525f1808283b9792016847613284e65fd981a02b8c6e0419812218913a3c09d9a115866e19c851260141070149e425f1408311280525f18a6e2959826113808211d84ca13997f66068e3a3068e1e8e5981a31b975602b8a6a295981222b80622188cb242990b27668f0a11581061a39611020c0525f1809a609975629a8a6e2959d9210f9812312981a38e88ae38784c6020444f11297565e4805a01497c627e8a72295832e0d4844e11d84ca13997f660680ae31b8c1a387a57e6049daa2158bcd113c44a5d5832e01497c627e9d926048a0e502444b01497c613893d65e480525f184e227e8a6e2958cfa8ac9d92317981a604982638e8a0e3879566126844d109cc7a109410b))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,44),(3,5378642594998538279),(4,22859012653),(19,917636171643910927750276),(20,55399466),(22,66968787),(26,14575516004885),(28,28467802645),(29,16039741299332),(32,11442150190387240),(34,4758337853920645636),(41,15146926027397),(45,93238),(49,4439367835569164935),(50,4277237836005340813),(51,8989156283858585),(52,2273100658525699920039),(53,26757124263),(55,105667),(57,8813234024190106),(63,1108698586738673324548),(66,1007241494334344796681),(67,16791486146613),(69,3500750622851404937),(70,30254925505),(72,2254760378779105778212),(73,30251778705),(82,13766483845257),(83,3241089569141268),(87,11969020128410137),(88,28103238285),(97,9998206727893516),(98,5479231485656453133),(104,14315832778760),(110,53551245),(112,17211738929340),(117,11016496292491),(118,11016497345169),(119,4277481785309874312),(120,66974421),(121,7425738431041672204),(124,8775229331034760),(125,2092666194026312209),(126,7930736219359372),(141,3811435706829984263705),(142,37453789381784207342406519430032400904),(146,9293627407995398),(165,17556813756616),(167,11759150042456590),(178,4087236379032089),(179,5478632319866641933),(184,55652501),(187,3418735993697302),(189,15489849965712),(191,6802217978109068),(197,8772542816397457),(199,81462),(200,595841864647957296680346758),(202,2182562408059122193),(205,2272956331817456446089),(210,21515020424),(211,1995857161652729356420),(214,11056284545346077),(217,65373780),(218,8260456304143),(221,5119507912283400209),(222,3876132708717076),(226,19524392069132),(231,5118802502559740948),(233,19657937923086),(234,38394410006),(235,38394411534),(236,38394407950),(239,14817640532420625),(255,20075359784997),(256,39487557129),(257,17556937981593),(258,55388813),(264,7225763712521),(265,16455825729186),(266,34290919649),(267,10280715587439108),(268,10281334063778325),(269,44124804),(270,59855013),(271,30645766788),(272,23794096772),(276,20217226874374),(278,31455794829),(284,15829951401606),(318,4259506151437727906),(323,16039071025805),(324,32931145381),(325,20149464254508),(326,20492642702858),(327,32140284620),(329,31455794826),(349,4258024827672092717),(350,32932193938),(356,65383064),(372,25813917745),(373,4902736166918562316),(374,739295191544033458705),(376,923491852253352173572),(388,1172956300338697876497),(389,1839195711235432463),(390,4511953607518947994),(391,25012299410),(392,32529542323),(393,32528492178),(394,32529540754),(395,16655125669522),(400,17074301029544),(408,4511425704497862283),(414,5849887816217),(432,33472999081),(438,17142341011592),(443,3357093794599690260),(444,8776055578269865),(446,2784864855931409),(447,29220562311753),(452,7826077127374507),(456,33479278225),(479,34283292353),(494,1117616068117569217038),(501,5849216727577),(507,28598060465678),(510,1984404021099373064),(511,11406618723912196),(512,15491464528529),(513,11406619798702596),(514,17133874262673),(515,4259470415702103241),(516,8601304770390729),(517,3970782161124006538),(518,16797136160921),(519,14595962014396),(521,15695473642116),(522,1102446104557389128739972),(523,27419548298),(527,8178677567555720),(528,4257602201547987468),(529,4439684908055109270),(530,8315629299849741),(532,15833181032070),(538,30253593233),(539,1736990112672209195556),(540,8316454739974189),(541,30255710879),(542,4439755275991616150),(543,4439755275993715350),(547,22989052548),(548,2153016184723300751497),(549,15421656855129),(552,17070400308889),(554,3844293517495321745),(557,8847113526539938),(562,2713327209560593),(564,16386830994574),(565,23380213643801),(572,11688643994617868),(574,31858448010),(577,59853461),(578,30254925989),(585,49369253),(587,4511953607518925965),(589,2093335253306581512),(592,16245767637132),(599,6204153852401709),(600,34156414529),(601,2290613471667301393),(602,8739762410117645),(604,2051487103507484191878),(605,16383207118022),(606,14321487285390),(607,16383207117966),(608,16383207115918),(609,16383071587470),(630,30256763537),(637,9999035523676692),(644,3970782154280478853),(645,11969020535539732),(646,11970670340647444),(647,4474264344095261),(649,9997661133616145),(650,15147331848340),(651,32805040788),(653,16797136160916),(654,1750639675584560657),(656,1018473647945519507741355025),(660,9998210889430041),(665,30253334161),(673,32810025081),(676,8811378325157022),(679,4263158245243418),(681,57594899999),(682,64309892),(700,8989020464435365),(701,2649236575264828042257),(702,158090122471261836142235707780113),(706,7786519121491432474),(710,9998210895723034),(718,4185966819975155757),(722,3806589404092940),(734,33344816832),(742,24202299093072),(743,32811104411),(744,3392558813812904486),(745,30256771280),(746,14252096430734),(747,30256771232),(748,30256767136),(749,4511988791488361614),(750,3842183266588712),(752,4185544539333010061),(754,29046965912),(767,62232739),(777,7613109953178769),(792,1533938094405071377),(796,6626366317419021),(806,1894047872303763972),(809,14038112411661),(813,24755145314344),(814,213845),(817,9997661003594266),(819,4367733621030212258),(821,17074301029576),(822,5119507910001701913),(824,33347178664),(825,217929),(829,22279223282185),(830,30648126089),(838,33737496202),(846,203589),(855,4602202692574348450),(856,25091881586725),(858,2887238926039522824),(863,4229353627995654),(866,32932195507),(869,17212950832818),(873,98870),(874,32812948156),(883,30252827281),(887,8316453934678061),(893,8564673660415638),(899,13766481746569),(900,66972849),(908,65399016),(912,4458192573355610777),(915,28105065101),(923,4229353627995663),(924,15973969121928),(933,64084156),(936,1876317633397928465),(939,61962395),(940,7047339142615684),(941,26267917806702),(942,896254467840275654664),(943,34291182830),(948,8213379964543113),(949,20555726346280),(950,2291069634781395476),(951,27021411928140),(952,7154040715702963204),(953,203559),(954,187185),(955,17137495516292),(956,7586527292834713607),(957,208749),(958,5119330199421596689),(959,7588219999861902358),(961,203529),(962,207625),(963,25953386641),(964,8951007966985231),(966,199439),(967,3417011429583892),(968,207631),(970,4123800511729167),(972,217873),(973,16865856432805),(974,7516303143849202714),(975,7444245549811274778),(976,31865277069),(977,20218434833926),(978,30253331089),(979,61164173),(980,30252827289),(982,213789),(985,219933),(986,221981),(987,17144229513944),(991,9856644067895313),(992,27019522705),(994,201509),(995,59060881),(999,33484826837),(1001,64311461),(1003,188199),(1004,147229),(1005,1783286973420132381196),(1011,20280848437264),(1012,44124813),(1013,203577),(1015,211771),(1016,213819),(1019,3417014651337236),(1021,208751),(1022,215881),(1023,1921854294739407362602),(1024,201541),(1025,65383060),(1026,10281332988987913),(1027,1443935918967503377),(1028,1810307725115122786828),(1030,4401786243832358924),(1031,17279518606498),(1032,4475677003494018184),(1033,25009410213),(1034,20193805),(1036,217933),(1037,170769),(1038,211791),(1040,7568867561991580686),(1041,217935),(1042,6677218475537),(1044,30254924433),(1045,215893),(1048,7444104811786046486),(1049,7732475925962986522),(1050,295536007888346133676176406),(1051,199535),(1052,208745),(1053,201581),(1054,24202299085329),(1055,17488218487892),(1056,1588262417285523468),(1059,47743513),(1060,4087236378506265),(1061,16792832002101),(1062,7895338560037400),(1063,11360228681861),(1064,2092772301066222106),(1067,203625),(1069,1968078748044876128906),(1071,3418942152129046),(1073,32932193941),(1074,17143019446473),(1075,33480354509),(1076,33484291800),(1077,8775229330510472),(1079,8316453934667821),(1080,156459),(1082,30255718605),(1083,16243074091148),(1084,65392853),(1085,14252498297486),(1086,15695473642133),(1087,65392839),(1088,14863981619721),(1089,211839),(1090,7257889295342096),(1091,307644377235823481314906646),(1092,26323727166478),(1093,17141402517137),(1094,2820187338062353),(1096,4257601787620509716),(1097,15966584522793),(1098,5781250957926957),(1099,10281332988987908),(1106,28096404105),(1107,16243075664012),(1108,19364911753),(1109,4418776165002525210),(1110,5119330611738457105),(1111,33480855193),(1113,5249145291684374),(1117,10103214249882641),(1118,28368793254),(1119,4511988654049408142),(1122,8812889216487577),(1124,31734471363),(1129,59082385),(1130,13766481484425),(1138,20493046666767),(1139,11407237869474308),(1148,5848277203481),(1149,1885176450162743382660),(1150,4602449189337400482),(1151,2254039801739206746124),(1153,2001149307240846345),(1154,16792828323893),(1161,14319463251088),(1163,11970670339856969),(1164,16792694106165),(1165,8601228505279013),(1166,8318033647131149),(1167,3068227619003849228),(1168,8315216172442157),(1169,1078270508649607589013516),(1170,2180107440857894114828),(1172,20287171644494),(1173,3912760045882895),(1187,17209454072986),(1213,2291005065728112996873),(1256,10068163423644689),(1259,33333784641),(1266,17068247822456),(1268,1959036363857531794456),(1269,44124821),(1283,8741145934869076),(1296,8952246238990364),(1366,1059769127892795383638568),(1367,7259538562764817),(1375,61196988),(1397,31869474987),(1441,7049667669166650),(1463,14183645102673),(1483,23380216818196),(1494,199467),(1500,7859057902819373),(1516,7858232463802413),(1517,4511354510035203152),(1518,1921854358909299223085),(1520,8318859921670189),(1534,4023837646518253609),(1536,7859057904404525),(1550,8318861535430701),(1567,8777776389260450),(1570,17135753573012),(1573,34291176167),(1585,14311925762056),(1587,12004201134830612),(1589,2092772301059929108),(1591,65389216),(1592,2092772300120930838),(1598,4087232486191633),(1601,38401752598),(1602,1019885893777609495855508488),(1603,3176173414194881038),(1627,4263158245243404),(1628,3753621256284446765),(1629,4185967232828887085),(1643,4185967233640484909),(1763,4257672983957496877),(1764,4258024827678390317),(1766,2253679091003568709677),(1784,4403828865614538797),(1795,4258306302629927437),(1797,60132028),(1807,2254762349932603035693),(1819,12804817228932),(1820,2180108711771348426797),(1824,10386271933336068),(1835,16798740181564),(1839,32528492181),(1840,151333),(1841,61688469),(1842,8811378329066123),(1843,5984198490590290444),(1844,38400704026),(1846,38400704029),(1847,8530935485400226),(1848,17075374771400),(1850,31859234459),(1851,17132664728712),(1852,16799285475515),(1853,59087561),(1856,16383207117454),(1857,27836912270),(1858,30253355662),(1860,61165733),(1861,5984022775561750540),(1865,174877),(1866,12004196973291532),(1868,181077),(1872,15489719176334),(1875,14183645126737),(1877,17075369240229),(1878,8739901734449167),(1879,5174290599591316502),(1880,33614573781),(1881,211743),(1882,10351220562611727),(1883,25012299429),(1884,25414952613),(1885,20280848439336),(1886,32932193957),(1888,53310635),(1889,203557),(1891,59853444),(1892,51728549),(1893,8354875116201114),(1894,199463),(1895,31858448013),(1898,28506688165),(1899,27432946341),(1900,16864779537037),(1901,5066204208534424598),(1904,33479275153),(1905,185137),(1906,32935062162),(1907,66972910),(1910,8988677133927586),(1912,24064895629),(1913,33484812393),(1915,32808217236),(1916,55440062998),(1917,16455825723560),(1918,17131724417160),(1919,33618510524),(1920,49640625),(1921,34289599164),(1922,9998692604721684),(1923,25012299413),(1924,16797136956100),(1925,32805067465),(1929,27420338829),(1930,8989294401258658),(1931,32806896315),(1932,8777913827689634),(1933,215833),(1935,30252806801),(1936,101029),(1939,33484288183),(1940,605513308098220364005706884),(1941,59093152),(1942,8989020060222626),(1943,30256742041),(1945,3500503712831706249),(1946,13834129845393),(1947,30256742553),(1948,14661852410516),(1949,3212766672973224491),(1950,9997656972077073),(1952,33616403132),(1953,2180108357854895044646),(1954,8776399171699865),(1955,33618516173),(1956,65398935),(1957,11548799724179985),(1958,4902701257823887886),(1959,23380884744733),(1961,59063961),(1964,38275413535),(1965,34290919640),(1966,59091664),(1967,4494256488447059094),(1968,33484826777),(1969,5912387943879447048),(1974,1894291770786889143430),(1975,17212676079802),(1976,11056628142729757),(1977,33481125529),(1984,14868009003144),(1985,16042560671909),(1987,2273154701721233337481),(1989,10106306634208282),(1990,2143214869714853450252),(1991,8670227180917398),(1992,5921439235773062),(1993,16039743163012),(1994,4169151857939541654),(1995,38401752601),(1996,32529540747),(1997,30251761297),(1999,1006502200585045155844),(2001,7332184734114446),(2003,59089056),(2004,16383207119558),(2005,3970782161138690180),(2006,59091616),(2007,2093475991198667276),(2008,8353980147661466),(2009,19657938711054),(2010,33479309520),(2011,27417975428),(2014,14595962014345),(2015,11757088458445326),(2016,4403621339513583778),(2017,2180469704667532916784),(2018,5911824443227778568),(2020,20440225412),(2022,187241),(2023,1025761566907089049640),(2024,4511425704498371204),(2025,20036262538),(2028,1088251226483723187340442),(2029,42807445),(2030,1206513730503195102030862),(2032,8177644727994889),(2033,8389854532038313),(2034,30256763552),(2037,15695473642125),(2038,31733151931),(2039,33479301792),(2040,10104240880494604),(2041,32140282060),(2042,2300806873320189403272),(2044,38401764895),(2045,11759152459979334),(2046,3085761198471752987665),(2047,7984500744212),(2048,6677218756628),(2049,33193800328),(2050,28507736741),(2051,4494115958587740834),(2052,26749511816),(2054,34291184366),(2055,66974446),(2056,11635106588817),(2057,8989226084438184),(2059,2032968233056112547972),(2060,1533938093599765516),(2061,16864778488452),(2065,8811377389573274),(2066,2254870369535062803618),(2067,31998188233),(2068,14868010840712),(2069,19364911748),(2071,7442766773364734481),(2072,8318657663932555),(2073,16864779538629),(2075,1206513730503194565161998),(2076,1071499419523797518348),(2080,16313948932740),(2083,51420872217),(2086,15967526671012),(2087,59853453),(2088,8989156282303138),(2090,47270111824),(2091,4902736169602916878),(2097,23376050819604),(2098,34156429364),(2099,22183746186),(2102,34150085172),(2104,62212740),(2105,8986886527348377),(2106,8213862748890262),(2107,64309909),(2108,4401504215877573157),(2109,6626779440683053),(2111,8316453904472613),(2112,2253679302109797833253),(2114,63822540),(2115,30252810385),(2116,38394411545),(2117,30251761809),(2119,17475179954712),(2120,14041762306697),(2121,8424486197076111),(2122,185097),(2123,496791068624948602080260),(2124,5173551107811849236),(2126,33350342356),(2129,62212749),(2130,15147331820165),(2131,8600134121500818),(2134,14041762306692),(2135,27417975433),(2136,1996002546301737705101),(2137,4403688948722071564),(2138,33468270233),(2140,28493292685),(2141,62214309),(2142,1644936749329871821354),(2144,38401752590),(2145,28493289092),(2149,1750392832666121228),(2150,4511425704483954829),(2152,17073763350696),(2153,59081369),(2154,30255718093),(2155,4902736442195976712),(2156,4087445900257821),(2157,25028547105356),(2158,31853726340),(2159,31864463501),(2160,3392910653373043239),(2161,11565311006345),(2162,27431101069),(2163,33614568124),(2164,42803341),(2165,58017421),(2166,30659676804),(2167,27425327757),(2168,31863166629),(2170,31328406153),(2171,65383108),(2172,8315765919869461),(2173,6274934885343253),(2175,34291142295),(2176,166665),(2178,25028546304044),(2179,16455139676808),(2180,3908838338076685),(2181,14389802781321),(2182,10316525698324524),(2184,8775843361131652),(2185,16039740007049),(2186,33484820633),(2190,17474099905040),(2192,32140284639),(2194,20218434833935),(2195,12674015933009960),(2196,20493313791498),(2199,20218434833929),(2201,1025597568283200200196),(2204,7048441743351945),(2205,12814753958238252),(2206,34156429340),(2207,31320526473),(2208,16378902418055),(2209,16036109831814),(2210,15350253299853),(2211,4204719950711295108),(2212,16448426692230),(2213,7257891174359055),(2215,31870273740),(2216,8354738478354600),(2217,665327331016819347974),(2219,30645766793),(2220,61164169),(2221,4041992300807135881),(2222,32927468173),(2223,31316855437),(2224,31853726349),(2225,27423218314),(2226,4530145099213014178),(2227,5922471102452356),(2228,16929599869590),(2229,27418237575),(2230,31860283021),(2232,30254925972),(2233,34290919577),(2234,2995145789423133),(2235,33484804777),(2236,65383107),(2237,9998691797842452),(2239,2092665923316234778),(2240,17140997254809),(2242,7332188635869841),(2244,6146150981033273356),(2249,34290913433),(2251,32808217284),(2254,2199205137617264938126),(2260,65389264),(2261,17074570515112),(2264,47788153),(2266,4295322396969738382),(2267,7048441742037636),(2269,34287499452),(2270,32927468164),(2271,8601302889474189),(2273,4257671051461544468),(2274,10068163423646225),(2275,8314526829172761),(2278,2106899606564699736713),(2280,32529540757),(2281,62212757),(2282,17073757835401),(2283,32927468181),(2284,17556813740200),(2285,2291601657314299973782),(2287,16383071298190),(2288,4475925569089118857),(2291,34291178679),(2292,7930873118760000),(2298,1921998830070982023740),(2300,30256766665),(2301,7930873924063296),(2307,19664389029393),(2309,813190677333598021649),(2311,4259152724746128012),(2313,16317309628629),(2315,7802947880472556564),(2316,32531375765),(2317,20218437193225),(2321,4257601499295926797),(2324,10281334062729737),(2326,7261750340919872),(2327,8600133716494996),(2328,3825812288484684309),(2329,19535271836180),(2331,25785824797),(2333,5118802021523403796),(2334,1182643179314186465122948),(2335,66968759),(2342,16383207119502),(2343,31998188177),(2344,16929599869593),(2345,4902735617156455436),(2346,28391902035473),(2348,61164181),(2350,33481150168),(2351,4088064381053465),(2352,17480554693136),(2353,65383095),(2354,33476156105),(2355,33476149947),(2356,1736665005568474495500),(2359,25414162053),(2364,3241092522457625),(2365,4402420664750877220),(2366,19661703626254),(2367,55388804),(2371,17488091893800),(2372,23666706056),(2373,12803069782666),(2374,34150121593),(2375,34156429504),(2376,30256738961),(2377,10280715587176964),(2381,3392910798193971749),(2383,17484865962062),(2384,28105073293),(2385,4583552702767473167),(2386,16040144767620),(2387,31457629834),(2388,2001853407536631311),(2389,33484298981),(2390,3970782161138690185),(2391,17211468126908),(2392,2301023187597315897506),(2393,17556951106722),(2394,34290913505),(2397,16655527532178),(2400,1749687426298427924),(2401,17144220045977),(2402,30253596313),(2404,61170341),(2405,6626091413295625),(2406,4494185912330713250),(2408,59093200),(2410,1626381703966952278029),(2412,3176173276195987983),(2414,2182526809497419281),(2415,28368791186),(2418,4511953608862430379),(2419,24202297252425),(2420,8318177032639689),(2428,33484820681),(2430,8776951218156200),(2434,2093088960415021594),(2435,2180107296821870860808)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28986,get4 s28986 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28986 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ffc9fa8529fa1381cffe381853a5784e075799bcd361cd86381412304897521569235048c63618f81214c4d91a4c49a4d5d4d96a6e985666f052174859b8d5b6c3da808567b79da17959ddbe218f9b8d485c63a48556673a9863618f9485598e0e22aa8e95597c01600a81bd596c0ae31ba12d3cac25a1f44c1b3068f291c6ce5e1c640ff01880fd594ce5618b564777185ed58bd8d270e961390d9be557ad876675a43666055e73ff852e6eb55e370b852a71655db57495da14e85526be55db6ad852e6ac55d36af9b0214a9b1d573c7de1f8897603755cb09a87d1571c00a152db92571854a14b85626e7454b6ed854a6e255c76e4a0fe15b9c7115dc57600255c305b9d9e3468e9d568c16e56855bb78c8e3d56dc43e006a54d56cc06a00255af1d49fd94f4c16e953522f2d4922d4f3d3d24f355ab2db8e5636d8e99569c03e8b1524b492980e157976d492c53214b977915dc57656995aa14c924956ad5a670d855e66655a7158856614d998d566c03a00781bd485d1ee48594635189a4d564ce8656554df1979ad5526c9fa811515700880460ba43430b19e9e749a47501ad45e01a834286993bd0d0c7765178342526836e1c796364c294d22d3818e0e58d833d59d667fc8da50d0d49a517806a53787761f193be869834217f8f723d68fe20db8e4a1c796365348b4e27d83961b882b6060850a8088d8225743431c787c65268776537945e01a93be869836e58d94d27fc8ec202d83aa58f8a3e37ba4c66229ec245596290cdc34293f8335537c77a59050db565816e44a50930b18b568c49e9d368caca5594d8310d93d6438453f78c8e3501ac7c201a850a5648e0a0c9949a0db87761f187521c7959a0b8853e2d582be424839268a8f5e415815e30c95a668794de4099a2e11d8d825628da216885b262390da6889a42766a25d569c55615699167679a3d566dd8227e8b6e87b9006790888a94588fa3468fb75f08b4114fd4ce1de963239292ca1da95d901ac7c65648fb614f895e2109e428e9a1ee01a9a2668a8532645453f3ed87c656498de0c9949a0db87761c785920b8959a0af90926899916366853e38ca592687559b53396260be80723c74fb71f18012564832616482e23ed806a68f4fb70c9959216482e206087c663787763a1a1463d087c23ed82be93d9a2a14a9a253edd4ce3ed9625565c01256695966cb55a301f81bd566c0126c4559714a9acd564c776534877a1f1871e59087d658f8ec2490d6367d6962944ad24244a9ace1559959490dab691199493e5d2423e5558f57795ea3b095e5562c0868ac95832aa8e31559cb6e3cdde423cd4a372db8a35555c53269e863e6a155371599c0554bd52e69d863a709552f197863e69a55236998566647551f707999e1599c452f6cbda14c854e6a04bdb648853664d49072418bda8e854df4c0a4de7634f373cd9e11531cb4e93c549b1d495f13e5cf96526857296a549b65985426614d2b3e68ef634a548765f85326e8546f0f6934d518d1ee14d9a5950bd39e043540f503942e5d9544f156a1f28e15447156863666f542f50b855a18d984550bc63660a540f50397ea15997d1503c63615c98454f1ce567cc8d194f0d69e3b096a14eece868df53b72b88d9a79353ab4ea865618d9a794eae1f669353a700e801e06b539f006a1854e5c16e20b535f18f97d5485c50a14a92154c4c53269253032f58bda4bfdf3214952fb1a393754b2c3727c59ff14aacc5e827529f1349d114a6c7ea269a0014a2c6221878bf600e85252c3cb0e2c98e91485c65669992031509a8147bda72699855a69251df1af9375474cae245dde4e02d513b6918e8668f5127063996d444cde697c50bf0be8aae42f50fb43e9abe1959a3143ec64a1939a1d439dac618d9b35438c3da04783493fdd1767364ff32daa0613f6c97625e8d4e07191123ad4d8f1888d8a3639ec1175c18e175411704583490ddc9ae82a82c64228f5a0dd4fbf2b4a1a93e5d2426ed9c1a14f99b13e4c5de4d5484b0d88a9d210c84a2104f03732882d351cd4624f4ea73a99c5218d9bb93a9c65a18f9ba538ee00e38c4e1f8cb90fa77b4dc31cf8d970b18b1a32bdd268314c9b14f85465f74c472f4a29d30dd6ea1fa97292f3c8e25b64bc736b8d9524ecb7224e4b330158c992cac0126569b1214f9acd2bdcada2294aa73a78b7206c4a6b14d821247290e217a489750388962a58aa25054a33482a3a24254a071a380b5254cf5628f9df1248caf64e8458f16398c922cc2c60ae93e1222c01a7e4482314f959d1eccac61ec8dc238b47b70b094851eccc463109e11191c6460d6474f2d390791d2c206632458f1639bf91b3c9da0fa467783d8009077cc56077466b6e48009191caa63fa45c3636849e717458f12d9b8115aca0696f44d704a85fa14144cb2b89e4d10ccc2e88684310eec3ba09583f5115c88a7de444f02d93e6112c6aa5b443875f784aa61542e713d9126547410733fa25231a8fbe3fd8d55) (ReplayFast.packedGroup 6 0x2d589f240e8ad28d4831e7a99dc23c48b7e1b380b60c684ca7b98d9a1e086fe370873e25494e24ed836e392a1b23d58a9a3cf94fa27389c253f88be5414dc3328898a53495f21ca92960ad8352036889a5838a9a24d961626e962292a90167b146cf53686862d594d20ded15a002431f6378b662b487ae529831e0fa86ce43a956a02d95861cf87820de836245d93ee37093f90ded4e253e837a53f55874ef867a534556b55aa2ea1a6938d0c7c31e1a686864ef4f1354696420d8873e8ba8b1a02d8f561329d6636690a228f8a9a0e996f62708f1155ac69a4ef54a70b182be4ef503b03394a655a95863b2951258d873e40e55875d1951a5908a960d8873e8ba8b9a428556b55a8eca58d86860c7556b52997465908a961e396a286c8d9a13295271a180b5529d4a650886b259054a73b294121ac96354edcb5653894d20b19e0945dcb56053508f366917540ee2ea2e689513e4c9ba7d44b9b4ed80b5292d8ce831483b3768b7e736830a75740cf1e794a655a80ce423883a7a9951520ec0ce1e99586529873e54982c620e8e521eb95165a78f924a58d9a542483b54980ce1e994a61cf95860b18a96394908e2d587ae545969e8ba89f686c80b63d58f5e3d68f1e366a3ce40e90564228a4a5428d4e2858b9a5c29ff61f9898a26997225bc883a8c2558752980ce1e987ae54596c655ae2ea02d55270339741542cb727b754a7033963d456c3627368fb245652a32a6a4153e4d3565a7970a0db872a26b81928654d2f41d8d2d3e0cf9255d4f4b68c9b462839b59079c9960794ebf1ef9b1d0dec36e37040cf4238f820de80ce0d88de63948ebe1e4879e35d80b68ba95f2588872a1be938a5859cf658340cf03391da47584290dec0ce3798e523af8d4e0de80b61328d9a77086ff4bb930a1cf89510ded4da78f83de3d2a1160de9cda8ba8f7a58596221bf960d0ded4d253f950653e82c60de49530d88b1a25490a12c4cd760379dd9033cae23798b8e0c480ce9629e5e2c48a8e21f90fd3e0cf824a887a6807879e35d80b653694a68ba904a58854db4bba2ea4c254cf78aa0191a5c6961a195253e0d08e4a88f821e7a01e1e48b5602d8d7616685c65338362736830a8ba8f720bb95f25888f5a262899a203960e060812e0a154cf02d94a71a194d14a8c7a654496368ba91613e0ce528b98dba2028ae23798e3e3e0a0254a5c3622d583927ac98d5423c7a642352431fa99c543dcada38b41eb07a90f5423c79e490908e4e3524319e80b68ba93bd43ac9d643a51631e780b5423c79e4234df75cd86aa5af8df63b1973937dd6be1e788c702d868658a480f0db872a0e547a3231a04e3598d7237d8c0e737880d1b3c6ce7f246ab52c875e1dd86aa5c096961da976e3dc8f5a1e895bd079c1922d688be81781e508ccf7a3cc82313f6c7460024ea31a3878602d4cc78da89e52bec73293c47a30db8cc51aac8da1e886aa3d497291aad40a4a586aa7f788da1e897361af92411aac6aa4a59cf65b946ab2be86aa0f5950d1aacafa1aa88da1e887625424afb2be88c61aa92962d883e686a934e2979d42071940a0be8e5e4a3835e0e98f7678d8f7e5e394b12bed2960f5950e4a58b6255a9f6a2628ad20f9934e5028afa5c446ab4a59cf65b992960f58ea226e88c63efa1aa297877a502950e0be86aa45896960dc8e4a3f6516337497351aad73e1aa876a59a4ea34a583d62dc88da1e8956a7da898a3a892a2533868e1da94d93a8c3e64d38ea25028ad22ad80ee0be8afa529968e5c583623929f2e3dc8f76642961d2bec2fa2ad8b8220d8af93a8c0de0f9934e8288ea2458556b5cd92960f9934e0f5940a5c4832a543538b0728836267a06d4a5c8da1e897293a8c0de3798ad238f8ca23a8929682852a350183d64e247a352c875b1e8875a1e996311d6d7021d687a258c8b7256186d62e38e522a487563a692a295947a31e8875a1de956a1dd950d55ac76a58a87322d380b60c29ff21918f1e3dc8e4a0ad8f5a55a934e3be800955ad6da55a576f02d9ff25434efb0db8ef91e8d7865da940a58c87a25db96291d6d4b21d69695561d7825af475b1d695855e0cece5cd55871e496311d0c7421cf958558cd7825ce50fb26180dd1d6d70258c875a43e97921d997395e4cec25cd556b1a2956951bc18e00250fb1d88b4e2dc8e5e1d49e2e56b80b654392a24a9a1ce0028dae3509cde58a830a0d89cda1d19e323dc8f1e88a8f5a0ad8cc2744839643e818e51b563358c96955b1c78a94756335e1940a5da878a5e096c61ac96315e3c2ba58a57871da9769069c1a67b657833b296bd5dec18e0e2576f5af950e52c873e531576b50280b61a396295d9c18e1d183950cac99e0ca442b9598429438c2d643857572b6813d580c08686e55e751693b257e960257d95fe0af929922ce4624ec47b722c87b64da55e361f8e95483c6ae1a5920d157d59a85c455315795e2154855667655e36e69c69157dbde6ee855e65f52370d8a031)) (q (ReplayFast.packedGroup 6 0x76831e03340e703987ae076a51d08bc18e08b472b33f80ae1a7cc761148fae355467b2f4816683384f10d9c18e32b431f1ad869e57741db07680e61cf8b660c7a5220d9431f0338ec60c7437b2d58b5a5c0431f1ca837a1e7831d0dec0b60de873e3e09cda3dc8f5a19e8b5a064880e57c467b1cf80ce0de83623e081da0398df657c961619e9cf64ef8ad638b437b0de872b3e093090dec37a1e2831d0dec73e07680e637d80b62d583790d9cdf63e0867a4ef431f3e096410a8c8ce80b41db0338ec60d98b5e1cfa5223e082a2076a3f273d95f24c296160c79621076cb5e0d98f82948930a2af8b5e0d98f822e980ce1eb873e94883620a895f238b872a488921e59081da278472b0338abe3e0873e0d882a257c8e2e1ca961623280b538be1aa58396425888e5296e938a37f80b51cfcf820d99ea653442a30338ec60a880b61e286b659042a30338ec62d78366948907e38b80ce3b182a21e496425c3873e23242a30338ec60a88f8d38bcabe0a88b5e033900e02d878a38b8ec62e9a1aa546898a446972538bc36678f8e2d403cabe0d99e3e0a88b5e0338ec62e9a1aa262800a3e3900e41fc7924d6500f40386865884f8f1e495190a8c2a20d94f831ad80cd0d9c3661b180cd0d9d3be0d980ce50886924584e2f0d99359370c07e47d418b159818936dcc763564dab1c593c5351cb723514d6b159923d357c9968174bc73788bc52f4c242454415f2d5815d2edc062473407702580752cfcece03340e738280e508ec8da08e482b2f488292aecdbe96646f32db86f1291ca7e91e42372ae8235273cdaa3a549532e28bb5242cc6a7e7487b643a5b20848d69205dcca20547b325392550d9cec6033414f7908909033c0ce0398df60d99eba2629f5a2af89521ec83ca05380e602d9516273970a21e88c9273c366039a1aa291495303983667d687b20f79355053c0ce0398df60d98b5e254814e0d98b5e2af80e61eb8ba67d690ea86a898a54583ea2738a474469721053c3660538b5e254de5e1ecc0e650786b258f414f1e0887a1e780e60d9814e1eb9f5a0fa8b5e5d380e60d989ce54583622e0970a5a78b5a1be8a2639297223d58f628fc9d663f791063cc96f286099061b781c62918a4e1828f3e3ad88ba35389862a0a4a23e0895255d414f0d98b5e94880e61ec80e65c295165078b5a053941e0ae963d273cf8e4d548472e28e02211422f08b91020e2436703987ae0d9a51d21ec0e61ecc73e58f45db1f787e243e4367039963e1e79525076ce528f38dfe0c68aca75889fa7c78d5e36d87b1039c0e607685da21e8365209ddee8cb809e2b48825231cdbe132487b36f84ca36f8dee2b487ae77ba32e02788277d69eba38b83ea2759f251d0c45e13f436707685da033874202d83667a28686487474316485d91abc13243545db0768ad203980ce8d4898a1768dee2099dc24d3950e0d8962a1cf879e5ce87825a58e4a21e971286a97022898f561ab8fde1d0487b5ce969639281ca1fb8fe21ab87431b783c255845db07680e6033887a770934e54380b61d0a3522628ad2232970286a971217695bd21ec0ce209d40a1ac9629076c0ce076a4c61eb972a1e79631076c0ce03988c640182b607881da3b280b6546a58259041db07680b51d6c6e6783469738d8e3237a8cdd0f0c60a92840e703380e60f09ea616443c37a9879a5da42a30f29f59039c0ce0398eca07682a25ca8dbe47442a316496261ac9405076c68658d40e703980ce1e381da36f81e216482a24748b4e40182b688e96a27828f563d88f5a3f79032422907a87b87e659096f60d6a4ca2bf89ce5c342a307681e25d141db1eb87a658c9731039c72203941d70f49f59039c0e603381da0a88eca1a5a1ee1f68b92504831220283c2075907e1d646973b2859220286951ecd50a462475b42d920e47842a303380e6076832616441db3b29729039c7221d680ce1eb87a60a887b22db8dbe03985920f081da2cf9edd1ecc7ae58c42a32e4973236f82a220284ca37042a3401a1ee0278dbe2db8ac627e941a58ea14e1a382a259c8dee38b87b221e8825039cdbe2db89fa2e4837e39780e63a49d96204507f85aa30242d497b25e80dd1d6c0ce44588da2e487ae1e9875a4338b6a36fa4ca41f80e65428b3e45683c2076515b396900636f8ac627ea14e7ed82a24079e3283a8e2d039cb920df8e5e0394a4b7858cdd1d6c75a5cc4a3f2d58a490eac19280c431f1ca86f9033c3aa033831e2d5915a4a58ad67a9a5a240e898a5a795164d5872a58f82c62c68f563d79d6692a905628f9905456c0ce2d9a5224a543ab033831e2d58b6645d82c61cf92962b5878e948a5a2545935626283622c68f563d79d6692a90560ea8a3f5c88a3e86a89c2285915a5c2529745d831e1ac941d45dc31e58f40cf033831e3c4515b1fa96f140ec3620db94e53c4c7ae9474dc31a595321ab95dd32bc19a4cf49cf0649ccd254c9aa03ca1ad1bfccae0e246cf2dca0490c7c0ce) (ReplayFast.packedGroup 6 0x23a98e5068d87608981a1177c0de13e421308498760829885145e60e61d4213084821e64441d308798f5050c51607481421458002024a15a06ca15e4b8802a17284ce50ea1c6177948a1da80b611c8c9688a86a652e480761f9e3238f8a5e3274143145a2b200040c7050814a2b880c5145c1ba14588060ff9439201c7be522850201e83da4dd845e17ac0b61a3945d169cece3b194b647394bd145c1ba000a1de000a2be134807a09185c9130c4c21239bf9143d3524d58ec24d6400f63498f663285e63f28fc23b9975a00344af75da435129c21262a43ff12f84ba63b408b70c98ee7298a6a68440030ff8002022800645343ff12980030229baa00084ae636408b000914e002808a169929611e83fe129d14e01f888e19a43ff0969abd06ac1aa63084c26f441ab12a84a663b408b000808a12e98c1022c4a2000406321b84a611e98c9000c0620009c66636808a1439c5a0ff81a9143d14e4528669022d14e01f866a85680070969b1d000c0620228002001800a3c1850e6f383fe92691ee67e450f0028f06018808a00080061569c9e0ffa49a47b93210ffcbd245340071458009000c06219a914e0008806145825a6af855a6d44003018914e19a800263081d28484003000914e00181d3096807b1f48ebe5224007453807e48f4003022806263a98f263d807a621821a25385ea3f28fc27618f1a44b800200181d101ec06263c98f601e9222632407b30b8cee01e912e0008d2e3d1408b453899a23689160229cb26f68f067258c2e0ff8f9a3bd90728828d2a72a8e2232a408b453806219a808a143914a630450f453866a156914a63c408b453899a24588da19a808a6f59bca33b8c2a34c90ba76685ae67ea24a1689b81022c99a4538916236806219a8d5a16b850e3589a160229bfd143d21e1439ca630880a9143cc2e14390c276183fe02a9c8d358c50e42e90c27669d860ff912e6fc80023d14d5b63c98e6358850d34ac07672583fe3e28fc61ef85e5266c062453899a09a826262a499b018866a4538807002a15a01f8517630855a63c40ab31a8e221ef8caa77185e5022dc928929cc20ff407b33b8515018d14e01880aa01e9c5a719808a6c7824606ada0692691ed022c8da6ea9c627198cee2018e4e7199c5a681821634a407b01e8f06002407b02a866a01e9bd66f38cee1689b821ec85ae67e407b19a914e01880aa002808a236805e1569c9e08a8d5a06a85a66ff80ae90d807a3ea9c923c2a49e04094aa215899a9529eba52d4d5b02a800a1569c9e08a92e134ad322926a29502ac0aa453933e19a914e01880aa2369baa7189c6633b8c2e05b9fa669f8d2a195a451201cc2e886900902ac0624538916236800a3c18e4e02a9bd66f28cee30a85a66e0a4363b78fa102ac00a4538916236805e156932272480aa0848c3a1699bfe90da2663e88faa4008f0a20180fa28283260b082e26a745a71688669143cc2e89d408b3c1808a6f59bd26f38cee3058c6a219a24e4299d9a41ba4364a585a667e894e356408b017855a7279ca608a8866308a24e59690b24a58f0a02285a64c8442f2189201018c062036850650e406319a914e05b842e4f1914e10b806200280ae3c1a4363ea8f0a143855a33b9bce1ec8e4e67e450f7279bd608a805e0408856217850e7244063453842e19a816e01893c77169c6206f949e02588de7154063453866a05b800a4a585a606f809601853b708a8212683530f0919ae5494c2461f44f0772c855a6f64c7731d92528974e4f16b866934bcd2e3e8442f01d930e393806319a816e10b9bca67e80623c1442f002842e4c852974a59b812a9d01e2a94f0702a82121ef85ee3f28f0603e832e20b9a554cfc26a6c74e4f3939b1d10bc05e00282121569c921ef8c3a17b8fca761842e195882e6a75323681855a685530f09381b94a5dbea1569bfd48fe15a19a52231698669020c08233d407b30e807a12080ae2179c823d14617086861617a8eea882521f03084de442520f2219dad480c062307808a84aa24d442c07e098a28d3ebd10a4d04db790d8fae36d4cfb3158cf947dcc7a13a9f0509ec27a27b4c533149fd547bc94e52a51e3065949d474d2e252480ee4dd51cf2d9a37545dd2da072948140fc8be40f51633058d7d456d9166548a0e657515368a9a1e1569a3d446c0ce5b4511751891ee14a92013fec01268f48cf03b8ab63fe9e36233503f2e08f3a3dc903e7fe51030049b5143eda9e440855a15985362dc9a5643ea4d1440da9e156856614d9a569349a6e02492aa05b9cf271b4eb301f8eb1053c14e2af8b5e7ae9f5a43a826a09f8f8143ee1de69b50b718d99a141fcd9a132930d0aac2aa85c500f5aa87ea5ac4f8f033818e06693213e0c87283da4265754e2f4338ab9387c7c66374d5723a9c8d205c9fa2054caf8bc9e89209cdee36f88252cfcdbe0b848cf7e28f7d203cbe2387473f12a9abd0c7c3fa6b941db6369c5a2179c55039d8da0819a05033cb3e039879e))) (q (q (ReplayFast.packedGroup 6 0x506d9821259875358cd62504c57e43b540b16394075c297063b0970d4f2dabe11f9ae54f1c7b64ec53b703393754cfd70e5ac8eca5c14483163933d09fc27e120533f527932303396b1094c2522e852af2cd8939358d2ae17f8d624ab81ba4afcb7256b95c14abc606099825e48091fa1204d6755380ce50e4d633588d6548fd6ca03394b5488d52a50e956e0b18b562a5838a7498a19480d12e483900b4809009483c59a807512f44b9203033954d359d1fa0028d6618151fb8ae8e952f4dbf61269c99020c1ba2368bd28158486429809602051ef4578e3e2b68149150da6e69585426a7519346498e9120dae662a84826af51d34ab927a3b292bd2e8cba2965847e630519f7009bda12098f5359c7ca37741f343f81f1237dcae4f240831278d661fe8c2231b886202044b312c88de11f9bd1464dbce1209bf5430d8ea61d820e621436b38883691fec7fa72450bb7299c3215399cd216c85a21798ed308cc163089bd5127c49e7294d630998d61429d8c263c85426344c6718d86566a248df12684b1028c0a2727458f2379c9e31999d1121c4861634d6701e9bfd127dbd21509c31121cd66121849e630506f6858dc367e85426804d676f498ee1209bf9348dc8e639849e6fc44b36fe84b26e04c672389c912b3d98215c9b81237e3ea23988de67147fb6f2854270a40a370b85426f3407b6e085426f940033488ace0008dce43a8ad2169400301e9c6200090723488b663a78ace464906e7178eae60c98362cd8e9647b8c5e7ec8d7252a8c926fa8c6673d94923978d4e4b8899e359893e028a03636f9f5a1fe85a5359cc1623695c27028cf286d90c242b8e221268ca92b3c00201e8d222d98e9e3958e96718907247b8c5e3599c5e5278ace276949276b9c56237886223a9c5a63682626694acf01e80023488b663a78e9647b8c5e41c9c623958d66717949e4b88dc22b3a5a206e99a615d88ea16d9c56681a21642e4dc3527949276b9c561fa886223a94b263699a67d68abe370a559359e2ca010919e3598c4a669506f395957e8b24d6700991a606c47fb4b89cf63d483d647487fa50a4d2347e8e0a01e9c620008d227178c1648385be4804d2347e8002348906e3e64d230008c7a47e807a71890723348cca3a58dbe36b906e429866a3a79daa2dc9c563488d6646d8c0d487dc5e483c49a16f9be9480c5c639bda0639b9be947ee27a1698e9647b807a8dd87722db9d5671280b647e9c5e38894b947ee3b213486726fa51ef00085b219a51bb12098d9039c0e666950bb08198d9344c4ce88345df0859a0501ed0720008e96177807a2d98e9e34490ba36e8ad246d95b942ec07a2d98e9e3948e5e3918002353947a52f85a652e8dd286993761dd942a8238eb501ec5de3a5800246d90ba01e943a3e68f92324847a8de80860ff407b1778e9642e8dbe52c945e36b8dba52d91b6366907201ea37647e8b7252a949e264a32692f937501ec5de3a590ba36f94b252d800252f8eca522807a16c85761daa20e1d7877602d825a51e942a0fb830a4b8837204d91970bb89b2524512f51094310d1d1ba3b29195022ce22022433b0d1833a2a345df0008e96177906e19a92aa15d45df55f800231e8e9641c9ce242e8b668fc85dd42ee27a1de85a5429d1b64075073103841619a506f31e91b63e4500b50f94323b394353f0db526d188de6d24f9b24986693e4c41634595e1051c02a006814536ccdb23e74f8b1db9ee60fb41a335681a111ecf8a11e84926f44f8b6e084aa6fe4f4731e8c8a38f4e4f6fd88de6fc4d634408009356c22a08799c91c5d3b663a821a62144a712999f51b2db8267e9bd23069bdd050c7165944003000840e1b281422d8919235894aa3a58e9e3178e5a4078d5a2b49e323278cc238f4d5b73d949216994ba3d48dce1dd8e4e4dd41431b288da0509c627198cee000840e3568e0a46d8b723a58dba36b8e9e3278e5a40784768038c667178c1632a9f9a86d4d5b1b294ba35694b51b2c142718949e1b280023a58dbe8029c5623a92aa6694f1b4a092c23b292b13c1c0868b34d232779c5a5b788de5c146cb050800216994ba34894b62d9a1a63a793763958e5a3c186ca50e4f0746d840e1f48e220f99c5e33384ea47498d9348c14271894ba46d949e000840e3b094be3948e96773a3763179e5a2c58b6e348a00a8779c5623a99a53b7c8627154c4b23a88e6715920e716414300081423128c9f2dc8e963278e9d312c0020508ede46d840e3128e323178b723a78e5a40784662014c4b46d840e3128cc23bdcb7213e4edf05085a652e8d5a52d9cf63d494924dd8d6252a807a0f983d6393d2e20ca9429358cf92297a1a9356cec252f8d2f2dca37534ac092028893d327cb368aea41d050c14215d850a1ef948a1da877a1dd875e02d94be50a947a39292c904ec05604040bf02f813a0ce87d130bd6b25af96aa4a696c9266da9e64a88ea6a545a752285a652e4917773a51d21be3b294746a761d98f2) (ReplayFast.packedGroup 6 0x185914e13a8e3231787d245187f217887760fba22a37a8ef51fcc4a2017845218587d204d874f1dd83ed185c05e128821602085761408cc23328cd216b914e41c80e64518ef6178c9ee4d09dae1634217017808215d85ae178805e020845200084a211d861623686a609e8216099427b11d8279185c002185874e099820a0649a1238897091d3dc5e6698e220649709085c20a0639a126858c6e3888c1608545e30178082453857611484a213a85e21a9821316b80e708480e51a9cd2e14345e315d914e18585ae08485e1185c77a14345e371898da6699a0631282064d0408302085e2042807e59845e30208452177c05e12884ea19a816e01f87d209681ad020c05e12885023d38081170c16e83345431798eea34c44530178002128845245384fe150923e1458e9648f80ce5ac8dbe5afa00a58182c60dd899a38a812a0b8454311484fe017800241c84a21508502169c0ce4a08cc23328ef5145c5163a5454311484fe01784a2140800203396b2453857641c8cc23349dae16386a6277894600080ce4a08e9636f8f9257896be33a900e7158db672544ff017914e000a51e3948e9e2dc8b6e80280ce5ac858e262923e37d8e963669ffe033a51e3948e9e2db8df60b19605114c4fe114805e00080ce12884764a0923e1508132090826209680065aa85c267d9b4a91689a65ac8616927910235c8f91150c05e000845248f8e9606e851736680ce36f8b723a796be5818e5e2a5a1b259f44ff114805e12884f214084e3332a09d120d23e2d380ce4a08cc23328cd25aa874e4228f5a0e5836e59f88b67a044530178002033a51e3948e963a78b722db9db21148482098825a3f096b1120c05e1288502114805e9478e523a78b6e37d8b723a59db22c584a211d98967388482129ceae3948e9e2dca1de2db8e96755871a0008df606080ce028849f59f836e4249605120cd9a000820206080ce48f96b22a58482262826a27196b681c87f21fd9b526af9b1e15685e1120c1827e184820918fc1120ca9621582022ea96b62648b4a81c98ea6f380ae156a2a5114e51e3948e9e2dc805e0008b6e37d8443033923e5ac8e2a0dd960510ccfce10c436b3f38369092c24a72c44330da8516159a43672c436b61da436675426767399d2099991109edc627178266681426f3889ca635599cd092cbba11441630178502128410b01784f612840971779c59020c4a201784f101ec4a66c7405f12885f601780826fe9bfe128847601e998202582020028ace13898ca3a5a0ee698832e0429e426fc409701e805e0209bfa1288e966b98e220fe80a288a8de637a8f1a4748dba36f901e3a78b72390a06627b848101ec082025805e020923e6ff84a238a9ae60fe8e964aa9b8213f807e04d833e2239a6201e9be61958cf210c88da26b827a6fd408312885fa02040a344685a5020c57e16584a217d84a202090ee1388e2a02899d2685820663c40a3128808243b84e2017847602880ae00290ba3889161020c16201781668338081085ccaa42a907634f40830208009058c05e128824a68585f611d9c367298c6e75a8fa2400826e13898f206e88da33d9c920589c9e0858e2909bdca602c8c2209b424b12885f601784a209284e202880ae0da84e202881ba02481ae05a81724e99a12616985638a82166d39c9a0fd891a1e3879a2d080b619c965271f424b017824a128436b305826f11d8d7e06e8d2e946424b09b8c1611d800a0928dc109bc49e0024267305824b02c9461028d8ee0da9885025c2666b9405f128805e15f84e66ff807a002405f128826e00284a213b80a263c84e66f5805e11d824a11080960239c926a78c3a195a5263e19d9a167a25e72c424b028824a0999b51092c4a217d80a212884ee63c859a15f81ba87484a2139906e377891a09240a3028800913ec4fa672820668344fb088821664440a312880a209bc4e650440a3165859a028826e06e891a874857e12884e637787ca092c5da0fd87a69478cc233284f9028c4a213b84e611d8d6202b90a61108096023858202887fa150885e2eda20209250a7128847613984ee358857e41bc0a241b821617d85fa38ad2e20339329358d8ea429858663d8cee1ec858262144a335884a238a9441539cdea88a54db021a3790dacc160da433b60d98320ce54633888d7d510c4a23588002033943f55394371dea50d389dbea6ff92963899b8138ac002033954e55b8e9636f8d9a54a95621f482c62a58e2a0f398d60d894c138ac0023a5952a3668dbe55b8b4e38a81825568c9e4534e2b3a58dbe36692225584e270179f3d12fc4be6fe45c30969b51031ce2638a80c5124c47e6ea40c77c380c5123c5c2124848e63b54330969ae512edbea12e98c9128c4a250c94366328d626fa84be8ac9bf950dcd6250c84ba6fa54331288d6250c84950cec33a6c74497122849663644a335894366fa84a26e05437358847e1229ba946ec06246e9ba904ec0ae04e5433021a37a3a54d632498d61)) (q (ReplayFast.packedGroup 6 0x9c805e00287ca09b4273000827209ec91e950427301781521f29ae66c09b4a6d5859608accfe1ec99f5054c22a19d8062085805e08a867601880aa8a0910a054426f31c994d097c2724f242538ea8891092e11e507422b08a805d091d87e958422b1f293c9085c25a07fe5366af415317287768a0816646a81fe2278882813a161017c05e44ba01e402405f0178676172806209085d21249be902ac47a6faa1c2717406346e80626fa405f480805e0948605022d87e7e0405f480805e67f847e67e405f12c805e48f80ce3b280a252f405f01784b101ec74a660405f181805e4679bda70e825e20899d5017c002181807a002805e022a22609f40a3483a3b1022d192097997101ecc3e927a3be8a8405f25396b5000c216022822a028807a08080aa000805e15d827a11d84d21338e321f483da091826a07c8dbe1aa82e276a94a60739a6e6a7989229a99e1022c05e168822a3a580aa15da2ba028807a02a805e08a87d20f383da15d824613384d211d80923a58c5e3668202000841211985be1d785da4078e9e0548b6e07386aa225808a529903a63541eb2f087d1028c07a02a8002033805e5b2831208a80a2379824a13491123a590fe88a8e3e36693e62b196be0af82ca7ff8c2e53c81ea916424b0c480a237980aa017824a15d85aa77340a308a831202a8002033805e0288e963ab8e523a78b722dba00a5ac8df675582ce134826e0338182877871a12742cf08a8e9601780aa8ae82cd0c4c0aa00080ce5b2807a017a51e3a58dbe36696be58182c65cb905e3da89f653c8312919857616a831e11d84d2133880a4f982e292f9a7e6a79aa2624992a6a690fa2398866242431f02a800203396ca9478e9636f96be58182c6366972e4178f6a0c4a466327a3ae764899a4cf4313919914d01ec0aa017807a0b3c5a215d407b017807a09280aa16a866a1348d1101ec07a1de807a017824a11980aa10485a219a809213484ce1f4877616e83ee17682ce38ca22a2b88c5e2a2835236f939e2a942cf176824a01784ce02480aa104850e3a58c5e2a98ef640781725018cc605487167e1407b017824a11980aa00080ce10492824ca85a216e866a02484ce01e8e960fe83f631783121e9a51e36f8aa64e79df909ec0aa3e642670ff9c5e13198d9092d1fa08ac0aa19a8217168805d06ac1aa6ea98da12d9c5d073d8da6819c5671780ff38880fd06cde3288a40971c58096636418b13e90c1058cc86868410b021966102cdee6457847102ac58a01740830978605017c4a211d805e00080ce0209bfe6fa80b238281620429bfa13d80aa15d998216b856667f81ce0b340ab6fe8c1613d85021f49bea11d80a9042c05e02c84a2020810a13884a20178082058810a02c87d23829bea00080ce11d9b8213c9296096877617983ee3f283260cf8fd61b48656698416302c8e0a0209bfe0179bea00080ce1288476058914e660856606c9bfa073818a0b39bf667f83ba6b941cf305822906cc0820589982017914e02c9bfe00080ce41c84a233485a607396b1058c0b20209bfe017800203384a211d81b2058923e13d824a0858516857424b50c85c1058c16206cc08201784a206c84ea4a5800906cc082128805e00080b241c84f2024824a059930e0608e2a12081b1092c4a2017800202c80826ff84f203392823328cc241c84760858ef687740b30209bfe0179bea00080ce128847602c85764539982159810a6fe8c1616b8e2267f82ce08acfca3f190ae41d8cb632a8856073a209042dbfe6fa9982159914e00080ce11d84ea632821e17c8fc641d824a7a188ea0739bf62219bf102cc0b20209bfe0179bea00080ce128847608a82666fe8c1604287d202ac25a1709be6085853617180aa700410b042826708a85de02c422b01784a2140808263280b26ff805e00080ce128847613c87d208a824608592be877422b0249bfe6fa85c26f9821614d8cf205981b223686a608a9bf601d9bf230a8541085dbea6f9853667f8ed647240b313f80b20209bfe017800203384a29478e523a58e9e2dc8b6e5ac8df676c9bf2393900e09881360c740b302c84fd073c8da23a9dae6fc40b302098ca017800203384a211da51e3948e9e2db84a62dc8df63898202110408301780824538452128826602c84ea38c8c5e08587d209d813202183ce0f680020739dae16393fa5c194fe5319615099c2160178082453845212880b202181321f482763a58c5e073877a09941cf0738941099ddae50240b3017808215d85ae02c424b34d8bbe34f41cf4ab81538768e9d02cc4a2017808215d8216114828616c898a08080020338476054843217b8fca3b9826602ca5520924153000982e71898da6699a06719815201580ae11da24a33b8faa495869e3c28f22256813a03e81ce2ad90be20e876a59b426762184ae6864217114805e12882161f48082453857611d861613a85ae3e28e3209e826602d85e20828672682870a36245e3128805e41c84520208216) (ReplayFast.packedGroup 6 0x34384160028d4a03e8b722fb8cc232f8dea320912e06297fa052821607481462b8a0ea0479e920c388fe39d8662799414b174833a052418b94780020038c3e03e8cc244b80920978605059d862614a5465e2411f2b8811e3208dea32f8bee2dc833683a90060c382a2799414707f83f2051878e23e409302b84f202440a355b952a92f9399024c00e02880ae0188166000a2da024818a30f8d0e0028d4a5dc8b7224488fe87b81d234387d20f6a54e006803a05e82de2d08e764829529074d7de60c85565dd418b000a2da08492f1024d56e02492f20a482860f683ce071939a50e94c20d89f663dc8f5a27d8cda0ad9006558416702b806213c912d040c7b657940fb343841635283ba3c69cdd02bc57e00340a3028806213ca50d028e51e17d8ba2943409302480a27168d5a63a40a3088822663640936698d5a61d405f88aa2ee04f400f01780020038057021a0e1003c10210c800e17d8501003c00e080843201784e604084761eb800200280921259bea71998da669805689780ae3ea8f0a03e832e8e99a7d024c10201784e60c4400f10c800e3308cd201784e604084761eb8002315800a0ee809202889ee27a8d4225183fa1da847a11c40a3315840e57381a22ae9cde4cd849680281d9024c09202885da05441073d2934d040c00e01781060408086560410300381068078102055850244b415712382566fa410704085ca003a01e000805e315840e002a2b20ee810611d8cd23308156080816607b80de2ae9cde80289de4cf818a07487be12541d371588e2716418b27799c667296de30d4167103809209395ce7379f6d055c156103827a3c681a273789ed055c0920284107040800e807848a44b4103003a01e04085fa10c4103003805e10c84e643f8e32000800a33e8c56103841e851966279080261b688063508d0a27b897675398c66729c9a6fd9c8a108819609e40a3103816606d891e5739cdd003c05e04280a2017800200381023aa8156095810608081d21eb821e1258189087c5028b041d300380a20408eaa05582561409009041c1021de800e02881023aa8156095805e17284ae0c78442074821e634810663b41576fa9c0a71998da1238729040c00e02881560958101062c2561008189095c48e12741576fa848e040c502943400f040877a01780a20038102122815608085ca4028e5262590220ff824e0958ebe09c4157040800e08080a20009bea71998da05599a68ec84768978faa3c2813a2158cd631f9dcd055c1023aa80a201780028b084760da41030038202028a51e1729252040815694787ae09cc49600241570288489040c05e028a51e00385ca49482026fa9c6663699a602b8056122a25e3ea8f0a1f481020958491003c00e1de8155003c2720558eaa1298476028836a0c7844208798d214c87be00343ff7738a822989e422294273055805e00081ba09c891e5734273315840e77383fe06e4157947876a05541d307499d5055c15601780a214384a617284ae06884760008272350800a11ec47e02d840e660847a19c894666e80de27a85122738ccd09ce51e1eb850e279894611e821e09c800d055c05e02884a617284ae11d9bea7029c6663699a60559206143818e89e44af024a055129c0a28eca51e1eb848a50f44a309d87d1127c4c263241070558532041440317c800e3f28ee61279c021009ca9127e212584449717b8fca3b995ea14c962d124de42076448b12584b9120c48a12f447f14c821e634447b6759982663987633f8db511cdbea7029c666368cfe31d41a306898da669822271644436759982663872a61d436b1109be9062d9a60da9981028c596017818a17f800233ea51e77385fa2988a822bca2c276492020288d4223488ae34889de5068bd22168bcd062c05e11c843217d81890ffcd42796418b0008cfa315840e9479dce1658df237e85da73783fe062831d11cc002851805d10cc05e090e176000422b2b08ffd017c43208a867601785ca09084f1114d5d200244437029c661ca98d910cc22a01785ca19e867508ac05e17e82290fed1464508e3a803880509cc50e065940509bc3ba054422b1658272483805e002822a110827217d800209b83fa07088fe10c83f62dc8b920ed8b4239d8e31110c052326977510ccb7223f8cd227a89862978a8238d8e7645f83b60fd43fb01785f6002822a09c85da0009972474827a06284ee09f90fe38c8982201a53e35089964cf427b930935109bc00a08a826d070ccc60ff8b16070422b000827a08a41c32cd81c108ac22a017827217d83ba176800210c83fa539815110cc5da330815108ac05e11d9b566b99b0208a9b490eecdae2734273017800a17da51e1e982720ee43ff3528d0a33143bb0fd826d0c7d32a4d58ece4d4427317da51e17680027738df237e81538749cde06e405f054827219d805e0c4d252172415309c81524bc8676000800a06e86762478e0655b89b2557a04e55442cf5f7983214a805109fcc4e9554273)))) (q (q (q (ReplayFast.packedGroup 6 0x800e01e80a2022814a4838062042a2c21e98d6648981fd018c062028808a000814a8b0807a48380aa359406301e920e00385c600380020228c7a30f814a8b080a2340807605083ba3038416479817e018407777da2c20608d26247826201d89c6018a1ee50e80ce54f954a5508b4a551414b003859a022800e249820504ccdf2054410b2478131040d6d203394b902ecae60c8408b052808a000a14613d810a2dc808a01e8b8e3948002002800e85185b20b39cca24b87921e980ba040417f0968451042c002022a14613d800e147800102ec00e000808a851810a02e41575b48692581410b022800e01e8d7604280a233484f20968ebe6d2a45a5b2410b000808a247807a003810a04ccd76279410b000808a851826213c41075b796ea5c1898e5c6408b028800e000808a041831e17185b2039805619d4107003807a02881061e985c60a2a2b60a141070038206022800e01e80023159fe62dc89d259882960218501022c00e01e8d760378d6e39480a22e3800234087a6379879217185b21e786761038c562c4808a61f8a0256a8bc62dca00a783861e0ab810a02b8132489810504cc3160fc8289042c9de21f8155040d3a60e040bb13d84f231ea3c1028c77a01ec14a028807a02e820e14040bb02e814a01e800204087d2042825a04c410b02e814a01e800200385b23408c7a35e81ee30f867613a828626f9fe5040c17e000800e31e807a0288c3e052810213a81dd040c17e000800e02e8d0231e8d7a07b807a0288cd2052828694489be1bc810a3788dae7b0923e04080ce06c41030408c2d06cceca52f417f000800e02e8d0231e814a028807a05f825a13a800230f800a03e95d105fe5120ee810902ec14a028807a00380ba1f485c61dd85b205f867606c850216c958a19d41b3103800209f8d0231e84ea0399146068cc0e78c8dae7b083ed05fc00201e814a06c800201e814a04c817e2478ed105fc00200380a2171814231e826d04ce14613c40bb05280a201e80020038d0209e820a16d817e19d840e31581a202e808613a8e323a081323228e3e88a9755068cd02068896e8498d7a27a891231e8ada20f420b052827a05f80e6028807a000800e09f820a083d58a13d420b31e8cd247d81df03e8675074d87e14f417f003800201e80a205281b234083ba0428c0a05f41b385184f505fc0a20ee800201e800e34091d280341333c68089042cf1a80340a3028817e0428131051e146000413304c814613d807904cc17e051a51e01e80020038c7a33587d204d81321d3417f051807a003800214081de3408c7a35e8cd67419fe5051e51e17d807b01e80a3171800d01ec00285d81b244b8146052807a03680a2128828a55b952a0f683ce4e6943a5308aae0ae8eb9028c1b244b81460528f2901ec07a000827e028411f36f8f41028c1b244b807a0748146080814a00380020029fe6236820a262891e244828265da1ee0f686aa047817e1559b8267e8c1a028417f05f8ede636420b44b80020a1892a87b86aa0608e32366922106cc1d205281b2000415703789de78c90f5051c14a00081468b081564bc96020394157000814631581d20528155051c1d2052800200380aa051a1be081c5b219d414705280024bc80ae003807a07481da3408e0e4328145076c00203980962479fea43c8f41074c0020038d0231e8d7a77d9d0614741b302a8c56055414b166800d047d982673987610899c501ec002003a35694381b294785fe943a356143859e04784b233e9f1a052849a01e99fd052d8ee0819a11047e2c212c40af02b814a047415702aa2ae05541b3120921d051c07e874814606b418b70c8532673417f0559bea6699c5e2cc98d9050c7de1f8897902bc1d2644409309695d1003c0921de80920168b8e003800202ba1e22dc8e521e4a5c902bc00e16b809202b8002003817e11d85da34384167738df237e9e5a0029cde077957e31395a2050997505fc0ae024a01e21b80aa402414305f8e16154411f681820e7164093000800e0478c5606c81da0508092062411f06c809213d809206c80aa024a50e000800e1058d0e47a811d076c092000800e34384169478f1a047417f65d8c12313855205f8e6e15586c9074d9a608699c906cc1d206c85f609041d306c85f606c800e00085821768092343841604787ae12c943d06cc00e000858217680923438416947811f09f811d062cc561408086763417f6608c1a644414701081b2871411f2018e31024c00e00080920478d0e953801a598414334395b5047cc3e94780fa330a175024c002003811e02ba2da30f8d0e14284160028d4a5dc81d22dc809216b85da953876a00e817e05e87122d09fb23918e760508cc21dd9096836958e57c92ca53540930008c3e0038d0e3528b7202b8092047a2da00281d25dc8416062814600a801a05f817a2d09fb239d81da8888cbe1a541db0948ce1062cbee037a04e337414b089820a6834147343a54d047e51e024800230f800e) (ReplayFast.packedGroup 6 0x28bb27d6806a0b882ba4d5818e645891e3ac8ffa62385c200192f617d9151031c0b200280c31af806902fd37652e86be51740b302c80bb033808102cd48a4dd86c604040af39286e102acaa20af8331028d2620339199025d4ee0339425024d2ea03392d5022d31e03392dd020d3e601fd6d201dc6be58140630dc8611017c0ce003cec652f400700180ea03c93f1001d33a03d92d1000c00e16e800e16280620008082001a2c20178076402807e06a4007001805e01d831e039808201fc002947960202440771eb80820178062001800e000877a50f850e02280c2025a2c201f9f2201da36e02f8ade028876a25c40a30e19831025c00e000806202087ae017877a50f8006143808a03e96020004083003808213384660178006000809694785a219d85be176813277340970038082133845e01780621de85a21d7877602d800a66b8e225d395165a78e4a0dc9ff23dc8fe21b7860e58f408301780060008082947831e02580e624789e635d81c1020c05e0188006000877a1438096039891e88381c101dd85a60d84aa5f8405f0038006018805e02080c201d80b27c84077000800e0018062017808258080a21768676343841209f807678c91ed028c0c216aa2927b99f223c18675022c0e68b081a9020c05e018800202280e68b081aa020408b018805e00182664bc4083017806200181da4bc405f018800e02080021338466118800616f85a2176867601f805e3788151020c08a0018002020a01e02b8279022c00e119845e018a20e1d7877602d85da1f490fe38c800209f8006003841206881da4c28d8a35088d24d49316070800a3eb97b9018c0aa018407b3eb9351018c00201e800e321864230f8cde001841202285be17694ce09e8062028809674080c201fa27e7c8816619f84ca03185d260c408b000807a0038c861908c3e33784121da80d68a1a27e005803602e8af6876901e022811e3a640bb003800201e80061daa286022891e8b5408b0228c8602e8641022e28600d8c861908c3e3378ada1048d02109a24278c80d101ec07a00384de13680060008082022831e02bc0ae039408b176800e13784da0008c3e32180061048cd2533827a02280e501ec00e16f85a21de877600384da13486761f484de000800601e850e02bc096028c91e070408b025891e27b407b176800e0008c3e321800610481a235081b9001c0aa000807a022a2c200180932e3800e1de8e5287f8082016a47e8079dce402886e29881aa0308971001c00e01e808a00280a2000a2c2001808a000a2da003807a022800a028876a02d8776000a2c21d780ae02481a902bd57a54e94c254a8e4a1919439028c0028b084123218c3e33781622b683ba02885da3039cde34382ce600810a0418dee19f879a2a38aba02b855e220a011042c76a041d65e8a140a330f8c8634080a235e400744b81aa001825a1cf9b4d028cc92104a3560289df503fd6d603394bd022c08a02ac58a003408b000800e02080aa1688676315a47e01e820202240ab02a807a44ba51e020800e00080ba38c826653680fb168867502ec27e17684123218cde2b681d2343929e19d40ab020807a080800e00085a21da8676315808b19d800a10f9d9200580868a1826602240a32718baa2b681422c5824501ec5fa01e408b073818a0228e221ef96463078cb632a886231a98f5022d9c6725a21270a407b0288002003807a0209dce32584121768df2737800a2a08a62394a1fe8f3a01e0168b8e08085a21e9808a35288d202a867602b812a2a08a621418cd6801835209a808e3c0a1da22940af0fc95d102ac47600384d21339e4222b81ce04189de63a9c8a6839c9a10b9ca1022cc5602240a31de8079022cc4e55f84d6237407b000808a3428d0e2f5800e028a51e119808202aa14610485da0ee9cde0028aba3d0807a25f8e061ab810501ec0a2022800e020800a000846602aa1463438079022c00e1198082028a51e0ee85da104808902ae51e02a867609f80f902ac41217683ba7378c5613484ce30382863429e4202b40a302a8082002800e119845e00080a202e8d0e3508d0a341875e05198025728e0625f81067d183da03f8b6e08a40ff2fd959a18ba13a8d8909658f40bb003846602080aa02885da0028002168a14660082ce000800e104a1461f481ea0f6a27a30f8cd63038d4a22a89ce2439fb21aa8896366835e52998d5028c5da002800e10480020ee80a209f87d27378d0e3428aba09a825a3d0897e43581068518e0502ac0820028476080800e00080aa3438d42342a0f679084d21338286073818a02b940689e819a644987603f99c502bc6da43fa33902ac00e168800e104846602085da02882fe002845e1188476080800283d877631584d21338c0e352828628095aa273a49e27489120738aaa3618852492801e02e40a30ee808b61f8e39020c5be003407b09a95d101dd87e38c406302b889a039400f02280a2000814a8b0800e21b900a02a8082121400f)) (q (ReplayFast.packedGroup 6 0x33871e5678f8e5af80ce03086fe5aa40c7017800e7a980c6035c0ce5818a064f940c71b080ce58193e61ae954d02cc0064c8405f522800e0179dc202c406701993621a1936502cc0b24dd405f52f805e52240bf0ad90061ed405f38a800e8d4898a0178ad202f937646c9ea632b942a52c89f22d4945e041947a39283721a180b67b984ca37b831a3288d9a40f94aa270949224d80da03c835250e90c68b440bf003875663783261e383e902ec1ca92a8f26065a4a502bd03623c40671a686b2514405f001949d003c0061c7800e02f80ba01781260f990521aa837a27c80662d987527d38802002898a01a819a0b180c61faa0c6416905e40c8f6a74580ae91d40c75be96e25a28b7e22f836e392a42e2c240af0db903a2999691019c00600380ba01790520de80be1c7a1a61dd8065017c0ba01780ae035934d02bc00602f805e4d180ba003871e2d9875286987c67f2931a00292d202b933902fc00e0018b6602e875286987c67d3800a7d69fca262806a1aa837a7a7905a40c80be06683422c0836e5a188ed02fc6be4fe40bb2d9800e02fa52202e407701d93e5030ca0a03382be4f140bf0178e2902bc36e1fa82be0578063749839d003d4ba003a1a6477945d003c00e522405f01780d601840674ff950293c9619018c05e869805e01880661aa800608082e21f181ba002806a25a82c66454067869800652882022d987c67d3945e06e944a1aa937a0b89fca25a82c252580ee1fa986a115992d018c05e869805e001871e01887522d987c67d3800a1aa9fca262806a0658b5203093767a790924168b020db90324f388ed018c05e001871e5c080c6001945e1af936d017c10201780622b5871e7a9a5a202b948a019807e53c83622898ff63d88f321d580062b58b6679580be27ea5a22628b863979d6256795665aa80b6175831a553a3b61d040bf0cfa559019c05e01940af0189ea601780061c7948a02b819202f83622898f5e41596067a78df502fd4ca65b809502bd70257e884a53a407f27094f21be96b5019c0065ac406301893e601f80630178101001cb62001a5223d48ad686a80de02f8062033806602b913210a932d02bc06601880ce02f80062b5a1aa0378f5202b96ba49a842902bc06601880ae37980e20d8813201980ae0018ad601880ce86a80de3d49cf64968429038c0ae019806203380062b5a1aa0378b627978f52470842902bc0ae019806203380be2d880062b58ba62629e5e3d49cf65a096ae53d81ca1e796567fc8f723de8fe24119f7e2bf835a58240af1e480670018b623d4a52238a871e73d80063d48b627978ad686a8ba626280be01880fa03396d25b594f249d927e5aa96b659f836220d81ca392a40e92a87ee3dd8f7a3d58fe241180ae1b7829e7df860a3548aee2308efa0e4839614680660a68fba3b880e20c18ef211187aa37b831a1a040fb01880ce02f8b620018ad686a8f529489cf61c780fa0d8810a02293264cc91324cb883632b93064d389f22a6a2fe20e907d042c06203380062b5a1aa3d496b603e80620d880ce02f80063d49cf65b496d649e96aa1e080b61848a9a32b96bd03ec0620338b620019e5e3d494f1018c0be0018ad686a8b622e9898a3d4a52273d80fa018811e52392da51f948245d8de604294760dc81333949389042c78a39a810a519411f01880be0018ad686a80de2d8a522047911e10a92e5047c06202f80062b5a1aa037811e52b91a210a411f03e81ca047806202f80062b5a1aa0378b622e9898a3d49cf604091b2524947a379837292a938a3c98e62399a0ae95aa00e50e411f1e48061042c30a4e28b027ee40630018f5252280062d88f529488e2a2d880063d49e5e2b5a1aa02f80fa0418ba62629cf61c794be04091b252494aa51e8cae072a4aa0dc8e4a52c87ee3c98a9a3f8a0ae01886de50e8dee0f0410751786861e080b503ec0062d89e5e50a40bf02f80063d480f71e4875502fc0be73d8b62001a5223d49e5e2b5a1aa03d83620338e0a2e9898a2e1871e38a96d65aa96b63748ab2072892218482f202d960692a8a9e4058f263d58df67a5954e1d589fa0338e5e5679566758822e8ed85ce82640bf0018f5202f9489039c8362ac8b820c28dd6290904102fcb620018ad686a9e5e3d4a52273d800e3948e2a50a949252a80be02d8dfe1e2938a0dc947902fcab207287b9001c00684390ea0f98ad202f80e64de80ce4fa40e702f800643a8ad284383d20f989d67ae871e03980ce37d938621293b1039d37602fc00602f90ea2b4a10e0f9810102fc00643a8ad22759eba0398df684383d20f9871e02f80f703394f1039c00684383e61b186be51640bf38682c9001cb620018ad22eb87c602f406352a94be50a947a01880b502fc0be034d3b64f940bf2d880062b48bae0fa80be03396063a8875502fd48a02cc6b25174007001941e00192ce02c80d602f80d202c40d71f19f59034c6aa1c780c7002912601a400702f80b22d89cf603187c6) (ReplayFast.packedGroup 6 0x85404b08a802601081ae002804e1f68bfa0128bde352a1ee07e8b721aa82de0fb822e17d843e1d780de2e287da1f889fe01280420e08a927d88e7631c915908bc00a0098bde763895d08ac0422fea54d085c43e08581eb1f38b29051c00a0098bde7638f95013c04e6378226025c7da87b81ea46d404f01384060f283c602581a20d1404f08b83e2002822a0378b8a8c087da0098c020128bde87b87c61aa8626763804e08e800e4608146000423b44f91ae486818e934422f08b83f5085c00a43b821621c422f08a81fa037a35227087da87b91b6033822e0d891c508bc0ce44d9212499926e0ea925d07ec0de1f687e207e422b009804206b422746d80ce4a0421b1f69c162ae421349e820f03391b1048c76a27e8aca0c681227ca8b8e2e188c6947412308382260868606048420f089821a0488e022fa820e0c68aca1f2822a81482120d3422b1f2a4320d342270488e022fa831a11a868208987ca90c9e71089ce020c6846a1a0821a0488bea0838aca2db89fa368878215f859a8e8862a28b8a2a7c09f560ac84ee7f18a76089800600293a64378e7618642272fa8e020c6846a1a087828e890061e7a51d086c12217f8b6e2b289fa231a5229478e028398c8e773412f1d1872e1ce9475048c46e04880062b2831a3808bea08386821b9a3a228b835279c8e861f182262e48b228a283f62b28b6e04b827608642270488e020c68bea1a086e68e89e721f18aca401800627e8a8e3238915048ce022fa8be6083831a2b289fa368846e1a082267caa0ea2a382e621381221c292fd048cbf22fb8aca2db89fa83d854a048881a28a8e760b49e51089ce020c6846e1a0800a5dc983a600870a767420f0c68b6e083422327783de278421f51e872e517421b24e9f55083caca08342171618582176421389c8681083c2d6284420b4338a49081c6ba55c41ff2da881907cc3627f8a11107bccc239c4147051864e18c9a5107ac00e4ac41df3928645070cb2e2c9a0ea40741b32d59e9e0b19d2906ad0967839209067ccc292e418300187d105fc11e54441634f0969903ecec21a4964100bc63a6ae400f055800e1aa81a22e5877a05f811e0d881aa00b8a9e4ad974e2e5817e0dd94060b181a20478a962d3802e4f089f61f58eda28e8f5a09280b65c8908a03e907a5bc40fb26d88a20c68ade03e411f0479519055c75e00386aa07081560d88162060800a0738f567599cda02d41831aa8a961328d9a3f690a1058c1561aa81c20038a961da816236698fa86c93d9058cb96068800e08086aa0b182e20fb9a46196863e6879d6e68b41571de86aa07081a20588d9a06084ca546815653841831aa81c21de81a21da8a064e49382287937d058ca96068a1b2538415b2439f61047cec2545400f1d7800d02ce5ce74c922d003c77a1aa81a200395f20b194e21da80b6002830a1d18f1d01bc65a687400f1aa8b4e02c800e59082c6360a2f5003c0b20db89f22d38b763928ec201b963e00b82c68bd800e3c78f563d681c629391063cf908a3ad88ba82a8d4e252898a25f972101bca9601b815a86c8a1e2e6406f02c8b4e01b8afa1da816101bcb96030806e4ef40b30db8a9627c81a22d38b7653491d6476951a0b187323928ec2545800a067876a36380b60479ee23f98fea4158f664198a165cb839a91d88ba1f98d9a06094fe7b08d4602c419f068938e061c68e369415b2e581b101bce4a0db8a9627c8b4e2dd82be7cb82fa42f8f723dda1323d68cba3ce9e36061815e056833201b885e0678f1634e88d630c87fd03ecb7203e41db2e5a51d068c78e0688776033967d073c2c605941a32e587761b5875691b8001013c04a1f68eed00bc1a205f4017005802e01341c32e595f206cc0c200241ab1d48189068c7324f0418b3f68001030c06a030417f2e5a0c9059c7465de4163508815728780b5054c74600040e315980e1053e39a11540670338065052d3ae11341471928c65050c00605341333788db1048c92a314411f3958bc5042c0067814107001823903ec9b61e8404f01382d903cc5ce04840e34918d69036cdea7af40d783c9485031ccd207c40c31cd800102ccdea1b340a311280b5022ca9a022409746b80ce49c408b0c28dda27c8b7e022910d024c95e23e9129022c30a27c83722a688363bf906a3dd895693e407f1f187c2565405f05580b5003c3622c68fb20eb4007001877a03d80070018e1e00340070038b66017800602c807e022a5224c8809220980d5024cb5a033871e02493e2025a4f257f40932d680ce03094f20d88a3e4f7a4f257d408b01f80b200398de00183ea0228cae36f880d022c00e01780b201f80a2033871e03180924c1934e022836236540c7003805e02c807e02880ce064960653c96aa48d96bd028d8de0fa80ce001871e02894ea5a98cae0d8970257e8b1a8bf8f563669d661329cda592407f02c805e0038b662768e2a1c780068d480ce01f932102cc00e0179ea6031859202c9ea61c88006))) (q (q (ReplayFast.packedGroup 6 0x6195b1041c75200987c602b810683b8aaa0068fa600f801e04580864aa95b20169d7a17da38e002811a16b887a0a092cd041c75204995b202b805a041876a75b41271d4805a02b95b2026814606f8906731800a049a54e04f41474e78da2222412702b85f64f5411b049863a0464107041865e18e9c8504fc12618f9c766778532711412771399be14c9c21046cbda69c41076aa863e6a340f35d49c4e15599bd02bd5b2029c75202b80a601e805a06e959a18a857a3648e922db855e17f800a445865e6f840af029807a1168bf6566a575029c07a029876a4a240a701680ae002407b016800a01e80a602bc1ea3e540a701e805a002a1ca6e3863618f863a6f89116157882e05a817239e949a5f297ea14d97d101ec07a760805a00287c21f18e8a39e80ae02980f2566816e1dd83825e88fb503cc00a037d75218e9121029c00a1f080ae760939650380a62d0817a1dda51502bc0ae4e580de03c857242d40f318d9c4d037c55651140af51393a9029d7ce48e976101edd8201680061f180ae2db8e923468176029858601e40af0439396016800a02b80d703c8ea502bc10e4e7852634587c67608006160807b17fa36a331807a43940a74368009016c00a1d48e7e3a38e8601a805a343a1e273a9d8223e8d4a4a39302758942d016c76a1d4a10a188805a1f18e863a38e7e02b87c2002806a04387c604480a606e855e29f9e6a46240af8e9909e83840a7002810e044840a3c0405b02980ae01687c6002806a3a18c4600180d61908a860819415035ce3209fa5fa79340a702ba176002806a3a1875284286221f080a502bc75284280ae1da862102bc76a01680ae002806a3a18e8e041819a03580dd041c0064dc868e51a40d7851a3a603586aa0b19019037c5f6029c00a0439e26044405b1d480de0298c568388d4a7f9801a00787763428e863a38e7e00183824a3811a7658a6e0168105046cb8e29e810738da279029c0a61d4a10a1da8622002806a3a1810650b88f9041c1061d4a10a1da8622002806a3a187c204441070298752842876a188800a01a8e86157810d029c0261f18e863a38e7e00f810646280a604681ba2919e69046ce8e3a18e7e0028106462881234380d60378752842876a188806a51e80b618387c259e41135999679041c0de002806a1da92fa02d40df1da80b63a38e8600380d602b8752842876a18881a2002806a1c7810e0ad80de3fb94e1037c1a2002836e91d8f567598fde7fc9ee21de9519035e3a691740af369949e002806a3a180061c7970600381a21a394fe4fe830a4598a2d01fc07e329409317d902501fc18e478407b01f807a26589a25c1407f5c68fae26b96fd01cc00677f404f7039991011c0d68409bb900fc20e49e802301380221f187520028006011803e10487c201f922a1db917a0e0807101fc022002806a001875249387c2105840e106860e59e9b8e87595a63a1868e24a810e45a881a455404f00887c61d4800a011803e1da804e46181a2003838227e87c201cc416103803e02497b2565815a569404f008800a01a8416103841a1f0804e183967a6e3a1d65698e8624a810e455881a7ed404f1f187521c7800a105840e00f918e068800e46f8b6e0c28f1e01f80920ad93b9008c032103841a00887ca425804e3018be26379f5a37240230028416103a0f61528bfe008804f06291b1008c02200f804d00cc0de02b93be00c94d20309636001800a0f59f5a1d895f251782e201c873668c40af00c94d20309ea658d4033037803259080c258d945e0d881124ef82fa046930a0498b5e02b960e8fc9cf6588896658540af04980c258d813e0ad9dee8b88c5a1f9945e7ae898a2af8b5e3cd800a0d881124ef811a4c2818e0be80062158ab603b8146588a1aa58581ba05381063e09872173856e02b823d051c1ca08ca38904fc0c258d81262af945e002836204493be046930a063813e79e838a585873673da1aa57ca4ce58396220ca963d04fc2fa03096363d58f5e7599e360e993a23df81c65889d0a5834127517800a0d881124ef811a4c2818e58a80722d581f1046d45e00280c258d90520f9812658a8072843960e2a896161fa819a4204113030a1a658d403300c877a58140c3037811257c800a2e580c2517411300c96061d996423b0963e933815651740df5818033033945d005c03204480160d2402b0f6800a01a8f0d005c02600a8015025c50292c84f1012c0263a5827e2d98ad295840371da85e9009c04a4ae809604680262af8b5e0378b8a2f29e5e00d8e521e48a9100dc0364a0411b0468025025c0260128b7a4ac8ec22db877e4b0404f37381ad010cb668fc40370128961009c0364a4802601091b6033928200392b246981ae07e4037236804e03787da009804200d92b24a98b668fc92861fa91b60339282002880286981b6066914604f901245c404f0128b962de800e46d404b089809601280de272a351012c2261dd802601081ae0028bde08a804a05185f6) (ReplayFast.packedGroup 6 0x109ea64f940432b4948a0208b5627c80fe2df8aa20af80a65aa9cf65ac80425ad899622f80ea33486c202d8dda0c080ee78d90563bf80aa7f0815d03bc1920018f5e40b9e7a23d836e349967e2d99fd903ac99652282be2d5820235980ea03b8f2e174a1ad03bcaa241586a24238a19029c2be2b48b5621580a65ada1aa5ac900e06492a226a88ce2c0902e23b40a703b82be2a889f2267883602980b637b8e3636688d64168ce67799ec5029cb7e376830276d8f7d020c062020809f7ae8b5e001900636fa1ee01c8e960278e5a244881282040832d79e5e020407f0019c16371a32d01dc02201a807638a80fe01f80a653c81d601840a727c8b7e01f948a53c83d22999f3684396b65aa900e20d87220409ea6034815e1e6904e08d80b501fc0ce3b1942a1c8810101dc0fe38a807601f806277080d200c91f21ac948901dc1022d98ec6948807501fc142002406352c80ce5af40377a99429008c06a008800a0018036045807e06ea1a605380a665383d601880320ae992a0b89eba1ae94c21bc8171018c0a600d8022045a1a6053806206e8006002807e65383d686980320ae86be059992a3d582e27599f6616481760109d59029c03605a8009018c022002816a4d091420018b660188c4605e8abe029a4260228e9905ec00a01f800606ea1a61aa82be0b89929018cb6600280063a595ae36693160db80a61aa82be01888d5029cdbe029414f008811606e800a01f803600192ce4fe817a1aa8b66053938e0f587627f293da4fb881e1cd9241053d3fa0028362053940201093ee52992a105ed3fa4b39f5a0f5938e05e9d667368da505ec3622d6800a3d5976600c414f35781e61be81ca3c985627a6411700d80223d49cf6045814e50892ce4fb941e2ac817a2afa1aa21d94024e383621848da505ec0363d4814e0458df6507802205e87764e3417b4b3800a063836206c803105ac74600c414f0459cf600d800a053816a00c81770be82ba05986be3d783be5bc416b002803605381163d480320ae81663d7905605a8abe21d81731af951505ac00a00c87460018df60b89e9e68c83d6545414f0458022029c0a64d5411700d8022053935a7f783d64bb836273d93363ef934a20d8f524b38ab6045800a00c874605a8a520e486aa2baa4c620e80b505ad2ce3d59d66844414f2d89f6a2629fde0f58fbe3d48036002800605a916e4e3940292a80323d581ce05386a905ac18600c41170ae803100de1a600d9375029c6be00c406b002803252d8746000923e01a877a5d1406b48f87525a694b600c80a602d81de01a40a71da923d01ac7765444053014806a14b852a5f7406b60c853a5f3402f1d487c61f0816a1da87c6002875201a800605c8016045817e00b82e20299435045c00a045806905cc76a1f0800a01a87521f1817e05c817605e417f1d68d8a01b417b1f197a25e9800a01a802e6ae863e6b58e8639e8e8a866912905dc55a195865a18d913a7839b3e3a19b4105cdab619586361bb416b002a1763f4902621040a7002806a0298591056c93e004402700981c1055c026074414f0098e2d04fc0261b3412b009a00d049c0267ec4097009a565022c026407405b009987d013c026796402b0099cdd008c5fe0f98181005c02a00886020f687d21da80225b6801218080162b2939e2b78a5a0f687522dc800a016a1a604a809604fa00616f875a773a49e1dd85a216ea5160bf828e240891e2d08e4639e804e4a79675013c6aa002804e1aaa27a05f816202d800e2d5974a5bb808a5c7401700980220f6801604a86025b680969448c260c385ba06982fd016c02204a86025b680960f6a0062b89cee38f9ec20c3929e36fa1721688059008c126869956e008800e0534023869812600a8022053877a36890e205540a73688dbe9338f9e06a8e320298dea0824157009800a1d189fa00080a69438dbe04c90ce87b80927a48e3220a86cd053c12650e41471ba86e6485413f2958a720d5412717f83da1f4800a01a876a045c68a02d406f01b8656537402f045865600b411768b8636687406f01b9a45041c1064d797ed041c636196984902bd52e197809b5559019024ca5a434405b002a0f61f1895d011cf963a18046196865e4c4404f3678e2270f4013041800a1f180ae0138146026875271b8011013d5b20618da600281061f180ae013a1de004404f1d480ae19b9d6e04f86aa049811656c8006002804e00382c6406819a0d996da4fd404f02b800a0169e420418116024813e1aa804e1de85ae1f18006053958a89e414f21e82820d292c504fc11602b9e4228d404f04f951e0138a0e548413f14d854e47f41271f180ae10d801a10e8bd6041800a9538011024c0ae04f8752024411702b8fa617d80261f180ae83b8aaa0068fa600f801e045812639e8e8a1d480864aa800604f9d821498d161dd85ae0e08282331909a5ed413f1f1800a0048105038c13e053863a0389a65053d536662413f2f68536153863a6684127)) (q (ReplayFast.packedGroup 6 0x3c80fa00e80d615e8daa3a440d700c80d603880c503ec7520048b72760802e03c893e03b8032020876a1499e8e0128bd62fd8dca28880c503ccb7203b9d8205b845a0208bd62f98bf61689e8e13d84f2372914a9749ce103bdd827908d2a24f816e71b40eb00c810e01e80d500dc0ae0218035039c0662cf407301c9e01038c03a4e79dca3fc407f2c78b9d019c07e2b8806638d40df452893102ecc1e02e40970aa881a778409300c80063c480961e18091036c756001879294740d30fc9595017c05e00c405b016948e1a49465031d3aa037855a18d80f102ec86231b80ba32c404f313804e38440c32b8819d02fc0ce02f88b102ec86242a90b24008f0a33d819604e40af02a8e5200f8ad23798e3e3dba01a6258d0205540ab00191cd029c026000409f029809e5d7865e5df40a75e6865e619409f1599796197983d026c0ae54b809a027853218e9c51027c0ae406863a67040871de800d006c01a838405b1ad809d007c7ae016401700780a62aa80864aa8fa600ca0ee1038e8602e80aa0468d1e00540bb0308e8a39e8e8602992aa83b80aa00c811a02e87022d0984618e979d030ce8a3a180a679092aa00ca0ee75e87560469d8205640bb610863a5e6401f0298aaa00692aa00c80061c7a0ee3668e8602e811a03480c6030801e95340c3027814a5b3809652394f6368836298296c102ec00675e85121d496c5029c0ba0308aaa0218fa616880a614040c33498aaa00680c1034c6ea1da8755031c0321a480b61e7800d030c6ea007852502ecd264aa803283b8c5e03880ab1b99d79027c0ce1a19471025d48e06896cd007ce8a2aa801a020801e4aa8d1e84e8da2559928e1c0809e02540a73a28aaa3498fa61038dae04a8d1e34a80121488755028c792760409f1dd8381025c09600187560fc870221040970df8755009c12e00987361c99459024c6b61a4964e0689465022c6ea1d540831c18d1901fcde6003407b3a49e8e2db855d01dc076196863661340775fc863e5f640731e4800d019c03e025800d017c56a041405b01a8ece040404b1bd9289010c0967ad402751580ce57b4023019936a516868e519401707b8059003c0260088b961da80b600394be01086aa01280161dd92e250a830a89e904a52a805e000875200b947a01c8372465405f03080164b8877650a876a02d904a52a830a376800a0878e5e01780721a2943901cc136334a5860318e3226d8e41017d2e241294aa2d18a9627c8b962dd949241e89b242182ee7599106418835e2c183b23ad88320718d4e260895227b404b003945e009876a02d800e4be40430098022030876a00391b22e5a27a04c8ac6401a1ee933956672f821a0108079003c00a05a80260088b96000802600880c200f8012068800e1da80b62e58752010811e058864603e8e4a5d3404327e8dbe2b190ce0249e9204c80da04f402703f80265229606012967e39287320db80422e58b4e06894f21918afa94780b64f984ca2318d9a98296bd012c026581948a03f8e5e01780b601281a253c83620c29cd23b08f725b48f5a01c96be2a598e21948b1901ccb6e4018dbe0ad8e9a1c78fed017c02603f805e009960652280724f9804a06894f247c85925af407300996065228076366807236f96be01282c65cb81a241794f23da83623f68b1901dc04a13281d901ce51e00dcb9600d405f5b48ec2012402703f80263b28075009c0fe3b2802601a404b008804301a803701d802700d80fe009948a0e8820200182f626280425ac89ba5ada4aa3d5904e01280723a58e5e244967e002a32e3be8b56018404b08083a20bd89ba5ad81ca73d96aa2628b66084800601280627d68dbe56a807e0fa810201780e63a780b60488029012cd9a5228b562a68a1a0b18031010c20200d83a20bd898a2d980fe009948a0d880060648b5a0108d9a012806227c80823498e9e391903e5ad89c25aaa03200c4083064898a0799f5e8fd96b5012c3a25228362366804a08082f62d982120018dbe01f805e3a78d2602081e68f4405f022812201740830e8948a0d88d9a0128b662369e6e08082f60888dbe0408ad60018b8639d881600c8dbe27e8fda06488ca38880b6673831a2119ce1012c20203483ea07d8049010c2020e882f6522800601c8e963978d2659f81e65ad89c25aa804203483ea318804b7d68061010d48a06480420408072397967e0018e963958b2e2e18ad600c805e28c87320c6a146315a3b68594043084800601240270e8821208080ce3b18102637809e0fa8062010949e0098031010e3522628ad22d980ce0019cf626e949252a81ca92a8f2682b943a067804a0168e5a95740278d4898a2b48b66033800601094921fa868602d831a7b984ca3108d9a009922e3a7905a349903240a88f1010e35226280ce27094aa02e800900dc042033803603486b200c404352294f2020804251b948a7a980d202882be2d5838e0298f5d028c36e59f878602840a752281024159e9e00c4043) (ReplayFast.packedGroup 4 0x2e38e5219d892e1e580262478b720ed8bb2004401b483800a1e7801a00c80060548059006c03e02a810a350804d005c3f600195d9004c002001c00e01c800603d800a005801a00c877200b80128e99d720264013394807200180f600280167a3801100bce5201c800603d800a00580128519e8d001c00a001807200687561f1959200187561f1803201b80061d5804a0048b72023803a39f892a025802e0a9804500ec04a0018072006803201e803a59d404b01c80061d587c6006895d001c0061d48066036404701c801a00c80ea0448076041892d001c75201c801a0118006034804a0b887961648091012c072011814600c404701180323a1804a1029de27898076032404b3a1923200c4047006807200c875201182e21648782052403b395a3a100bc2da07f82e9006c00a1ba875600685f600b401b022803a39f8e8e3a19e2e012801a23e404b00e80323a38e8678b805e972876a012807500ec07e020803a1d4801600c80e6031876a362407f020803a019803e00c86ea760802e1648b0e01f8e320b880123328cc20278125020d3d22f5a09e1ba803a1da804a1689d8205b8082019802e164801203a8e8a13c84f687a80dd00ec75200b80122dc80ee))))) (q (q (ReplayFast.packedGroup 3 0x78801a00a80166258c9200987961e280021c380a24a38f45000c08638280028e99e4285d80564aa847603083f20018036151991602f8021007c00e011801e2b68041007c01e012404300f8041011c046012c0120128031011c00e004806a007808607880ce5278062524804600c404b0218fda522404702c86664a640376519b066b680ba62840070018b3900bc0060ee401b001a375005c0063a64003003877a001800a0068676571891e1e7801600b80060008792009402f00d886a0524017001802e00695c619d891e00282f6005403b00180a500bc006002801a01495c6) (ReplayFast.packedGroup 1 0xe1e7800200380ae00180b61a48031001c086040400302180029478792021803a002400300280860078b72004802e003803e394a01e)) (ReplayFast.packedGroup 0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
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
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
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
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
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
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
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
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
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
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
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
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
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
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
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
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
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
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1752:=zl 33 0 [32,35,37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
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
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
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
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  intro h16 h28 h56 h64 h78 h86 h87 h90 h92 h95 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u31 := (R u95 (m.sepC 30 (by decide)) 95)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28986 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 33 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1755,(zp false [20,23] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.1.1.2.2,(zp false [18,29,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z164,(m.conC 7 (by decide)),Z164,Z164⟩,⟨(R Z1040 u92 92),(zp true [14,37,59] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1973,(zp false [3,39,53] [] 0 0 (by decide)),Z1973,Z1973⟩,bk113.2.2.1.2.1⟩,⟨⟨Z353,(R (R (R (zp true [21,55] [32] 0 1 (by decide)) u56 56) u86 86) u120 120),Z353,Z353⟩,⟨Z1244,(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),Z1244,Z1244⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [6,20,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,21,62] [] 0 0 (by decide)) u86 86),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1500,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1500,Z1500⟩,⟨bk45.1.2.1.2.1,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 38 2 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R (R Z934 u86 86) u90 90),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨bk107.1.1.2.2.1.1,(zp false [24,53] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.1.2.1,(zp false [20,51,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z190,(R (R (zp true [7,55] [16] 1 0 (by decide)) u56 56) u120 120),Z190,Z190⟩,⟨Z1102,(zp true [19,31,38] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1995,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z1995,Z1995⟩,(R u126 (zu 53 1 [52,61,37] (by decide)) 126)⟩,⟨⟨Z380,(zp true [28,35] [32] 0 1 (by decide)),Z380,Z380⟩,⟨Z1312,(R (R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1312,Z1312⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z606,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z606,Z606⟩,⟨Z1533,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1533,Z1533⟩,⟨(R u109 Z2328 109),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z992,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨Z1873,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1873,Z1873⟩,⟨bk113.2.1.2.1.2.1,(zp false [24,29,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z247,(R (R (zp true [13,25] [32] 0 1 (by decide)) u78 78) u90 90),Z247,Z247⟩,⟨(R u87 Z1177 87),(R (R (zp true [21,25,37] [] 0 0 (by decide)) u86 86) u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2047,(zp false [5,18,29] [] 0 0 (by decide)),Z2047,Z2047⟩,bk49.2.2.2.1.1⟩,⟨⟨Z400,(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u120 120),Z400,Z400⟩,⟨(R Z1410 u92 92),(zp true [28,31,59] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.1.2.1.2.2.2,(zp false [9,23,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R u126 (zu 61 1 [57,53,45] (by decide)) 126)⟩,⟨⟨(R Z665 u78 78),(zp true [11,14,28] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u95 (R u87 Z1609 87) 95),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R u95 (R u87 Z1609 87) 95),(R u95 (R u87 Z1609 87) 95)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,18,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 53 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1008,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z1008,Z1008⟩,⟨bk45.1.2.1.1.1,(zp false [3,17,29] [] 0 0 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,(zu 51 1 [50,59,19] (by decide))⟩,⟨⟨(R (R Z299 u78 78) u86 86),(zp true [14,31] [16] 1 0 (by decide)),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u87 Z1193 87),(R (zp true [21,41,62] [] 0 0 (by decide)) u86 86),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2080,(zp false [5,24,57] [] 0 0 (by decide)),Z2080,Z2080⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨Z475,(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),Z475,Z475⟩,⟨(R u28 Z1430 28),(zp true [31,41,59] [] 0 0 (by decide)),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨Z808,(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),Z808,Z808⟩,⟨(R u95 Z1653 95),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,24,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 33 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1771,(zp false [20,33] [40] 1 0 (by decide)),Z1771,Z1771⟩,⟨Z2522,(zp false [20,23,39] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z172,(zb 62 4 (by decide)),Z172,Z172⟩,⟨(R Z1063 u23 23),(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1981,(zp false [5,6,29] [] 0 0 (by decide)),Z1981,Z1981⟩,bk113.2.2.2.1.1⟩,⟨⟨Z359,(R (zp true [25,31] [32] 0 1 (by decide)) u90 90),Z359,Z359⟩,⟨Z1275,(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),Z1275,Z1275⟩,⟨Z2176,(zp false [6,29,51] [] 0 0 (by decide)),Z2176,Z2176⟩,(R u28 (zu 59 0 [58,51,27] (by decide)) 28)⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u95 Z1507 95),(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 41 1 (by decide)),Z35,Z35⟩,⟨(R Z959 u23 23),(R (R (zp true [13,25,26] [] 0 0 (by decide)) u78 78) u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1833,(zp false [29,39] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨bk113.1.2.2.2.1,(zp false [23,24,57] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [11,25] [32] 0 1 (by decide)) u90 90),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1106,(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1106,Z1106⟩,⟨Z2008,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z2008,Z2008⟩,(zu 54 0 [52,62,38] (by decide))⟩,⟨⟨Z385,(zp true [28,47] [32] 0 1 (by decide)),Z385,Z385⟩,⟨(R u28 Z1320 28),(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨(R u43 Z2225 43),(zp false [9,17,24] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u126 bk109.2.2.2.1.2.2 126)⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u126 Z1549 126),(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨bk45.2.1.2.2.1,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(m.conC 10 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z996,(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z996,Z996⟩,⟨Z1879,(zp false [3,9,29] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.1.1.1.2.2,(zp false [29,33,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z262,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z262,Z262⟩,⟨(R u87 Z1181 87),(R (R (R (zp true [21,26,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2051,(zp false [5,20,33] [] 0 0 (by decide)),Z2051,Z2051⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z405,(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),Z405,Z405⟩,⟨(R u28 Z1417 28),(zp true [28,38,59] [] 0 0 (by decide)),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨Z2242,(zp false [9,24,57] [] 0 0 (by decide)),Z2242,Z2242⟩,(R (R u126 (zl 61 1 [60,63,57,53,45] (by decide)) 126) u128 128)⟩,⟨⟨(R Z694 u16 16),(zp true [11,14,62] [] 0 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u95 (R u87 Z1613 87) 95),(zp false [9,20] [40] 1 0 (by decide)),(R u95 (R u87 Z1613 87) 95),(R u95 (R u87 Z1613 87) 95)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,20,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 54 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1019,(R (R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1019,Z1019⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,20,29] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(zu 51 1 [59,35,19] (by decide))⟩,⟨⟨(R Z323 u23 23),(zp true [14,47] [32] 0 1 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1212,(R (zp true [25,26,35] [] 0 0 (by decide)) u90 90),Z1212,Z1212⟩,⟨Z2088,(zp false [5,29,53] [] 0 0 (by decide)),Z2088,Z2088⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z489,(zp true [7,11,59] [] 0 0 (by decide)),Z489,Z489⟩,⟨(R u28 Z1439 28),(R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1439 28),(R u28 Z1439 28)⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zb 0 0 (by decide))⟩,⟨⟨Z812,(zp true [11,28,37] [] 0 0 (by decide)),Z812,Z812⟩,⟨(R (R Z1677 u92 92) u128 128),(zp false [17,23] [46] 0 1 (by decide)),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨bk113.1.1.1.2.1,(zp false [17,29,51] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 24 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 35 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z904,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z904,Z904⟩,⟨Z1779,(zp false [20,54] [40] 1 0 (by decide)),Z1779,Z1779⟩,⟨bk49.1.2.1.2.1,(zp false [20,24,53] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z181,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z181,Z181⟩,⟨(R u87 Z1083 87),(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1986,(zp false [5,9,23] [] 0 0 (by decide)),Z1986,Z1986⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨Z366,(R (R (R (zp true [25,55] [32] 0 1 (by decide)) u56 56) u90 90) u120 120),Z366,Z366⟩,⟨(R Z1302 u90 90),(R (R (R (zp true [25,38,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2201,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),Z2201,Z2201⟩,(R u64 (R u28 (zu 59 0 [63,51,27] (by decide)) 28) 64)⟩,⟨⟨Z559,(zp true [7,31,37] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1520,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1520,Z1520⟩,⟨bk109.2.1.1.2.1,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 42 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u87 Z968 87),(R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u90 90),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1853,(zp false [29,54] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨bk113.1.2.1.2.1,(zp false [23,29,53] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [11,41] [16] 1 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1110,(R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1110,Z1110⟩,⟨Z2018,(zp false [5,17,20] [] 0 0 (by decide)),Z2018,Z2018⟩,(R u87 (zu 54 1 [52,62,22] (by decide)) 87)⟩,⟨⟨Z392,(zp true [31,37] [16] 1 0 (by decide)),Z392,Z392⟩,⟨Z1325,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1325,Z1325⟩,⟨bk107.2.1.1.1.1,(zp false [9,18,29] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [11,13,25] [] 0 0 (by decide)) u78 78) u90 90),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u95 Z1601 95),(zp false [5,17] [40] 1 0 (by decide)),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 13 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 48 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u28 Z1000 28),(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1884,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z1884,Z1884⟩,⟨Z2628,(zp false [29,39,54] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z272,(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),Z272,Z272⟩,⟨(R u95 (R u87 Z1185 87) 95),(R (R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u95 (R u87 Z1185 87) 95),(R u95 (R u87 Z1185 87) 95)⟩,⟨Z2058,(zp false [5,23,24] [] 0 0 (by decide)),Z2058,Z2058⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u62 62)⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [41,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u28 Z1421 28),(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨bk43.2.1.2.1.1,(zp false [9,29,54] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R u126 (zl 61 1 [60,57,53,45,29] (by decide)) 126)⟩,⟨⟨Z724,(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),Z724,Z724⟩,⟨(R u95 Z1617 95),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨Z2479,(zp false [17,20,57] [] 0 0 (by decide)),Z2479,Z2479⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨Z148,(zb 57 2 (by decide)),Z148,Z148⟩,⟨Z1027,(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1027,Z1027⟩,⟨Z1956,(zp false [3,24,39] [] 0 0 (by decide)),Z1956,Z1956⟩,(R (zl 51 1 [50,55,59,35,19] (by decide)) u120 120)⟩,⟨⟨Z333,(zp true [19,26] [16] 1 0 (by decide)),Z333,Z333⟩,⟨(R Z1222 u23 23),(R (R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R Z2098 u120 120),(zp false [6,9,29] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,bk107.2.2.2.2.1.1⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R Z1490 u31 31),(zp true [35,38,59] [] 0 0 (by decide)),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨bk107.2.2.1.1.1,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 0 2 (by decide))⟩,⟨⟨Z822,(zp true [11,31,41] [] 0 0 (by decide)),Z822,Z822⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [17,29] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,53,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 28 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 37 3 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z908,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z908,Z908⟩,⟨Z1784,(zp false [23,29] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨bk49.1.2.2.2.2.2,(zp false [20,29,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z186,(zp true [7,31] [16] 1 0 (by decide)),Z186,Z186⟩,⟨Z1098,(zp true [19,26,47] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1990,(zp false [5,9,39] [] 0 0 (by decide)),Z1990,Z1990⟩,(R (zl 53 0 [52,55,49,37,21] (by decide)) u56 56)⟩,⟨⟨(R Z375 u16 16),(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u28 Z1308 28),(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨Z2205,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z2205,Z2205⟩,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R Z587 u16 16),(zp true [7,31,62] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1525,(zp true [41,47,62] [] 0 0 (by decide)),Z1525,Z1525⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 44 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z986,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨Z1862,(zp false [3,5,17] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk49.2.1.1.2.1,(zp false [23,51,57] [] 0 0 (by decide)),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1114,(zp true [19,47,59] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z2041,(zp false [5,17,39] [] 0 0 (by decide)),Z2041,Z2041⟩,(R u87 (zu 54 1 [50,38,22] (by decide)) 87)⟩,⟨⟨Z396,(zp true [31,47] [32] 0 1 (by decide)),Z396,Z396⟩,⟨(R u28 Z1362 28),(zp true [26,47,62] [] 0 0 (by decide)),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨bk107.1.2.2.1.1,(zp false [9,20,53] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,bk109.2.2.1.2.1⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u95 Z1605 95),(zp false [5,23] [46] 0 1 (by decide)),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u126 bk109.2.1.2.1.2 126),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.1.2.1.2 126),(R u126 bk109.2.1.2.1.2 126)⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 51 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u28 Z1004 28),(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1888,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z1888,Z1888⟩,⟨Z2652,(zp false [29,53,54] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R (zp true [13,55] [16] 1 0 (by decide)) u56 56) u78 78) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u95 (R u87 Z1189 87) 95),(R (R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u95 (R u87 Z1189 87) 95),(R u95 (R u87 Z1189 87) 95)⟩,⟨Z2067,(zp false [5,23,53] [] 0 0 (by decide)),Z2067,Z2067⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u28 Z1425 28),(R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zu 62 0 [60,58,54] (by decide))⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u28 Z1636 28),(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R Z2485 u128 128),(zp false [17,23,51] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨Z160,(m.conC 8 (by decide)),Z160,Z160⟩,⟨(R Z1036 u92 92),(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1966,(zp false [3,29,53] [] 0 0 (by decide)),Z1966,Z1966⟩,bk49.2.1.2.2.2.2⟩,⟨⟨Z341,(R (R (zp true [21,25] [32] 0 1 (by decide)) u86 86) u90 90),Z341,Z341⟩,⟨(R Z1227 u56 56),(R (R (R (zp true [25,28,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,bk107.2.2.2.1.1⟩,⟨⟨Z512,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z512,Z512⟩,⟨(R u95 Z1496 95),(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 0 5 (by decide))⟩,⟨⟨(R Z826 u78 78),(zp true [11,35,59] [] 0 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1748,(zp false [17,57] [46] 0 1 (by decide)),Z1748,Z1748⟩,⟨bk113.1.1.2.1.1,(zp false [18,29,33] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 33 2 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,41,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1756,(zp false [20,24] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.1.1.2.1,(zp false [20,23,24] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z165,(zb 62 0 (by decide)),Z165,Z165⟩,⟨(R Z1041 u92 92),(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1975,(zp false [3,39,54] [] 0 0 (by decide)),Z1975,Z1975⟩,bk113.2.2.1.1.2.2⟩,⟨⟨Z354,(R (zp true [21,62] [16] 1 0 (by decide)) u86 86),Z354,Z354⟩,⟨(R (R Z1253 u86 86) u120 120),(R (R (R (zp true [25,31,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,23,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨bk43.1.1.1.2.1.2,(R (zp true [7,25,31] [] 0 0 (by decide)) u90 90),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1501,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1501,Z1501⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 38 3 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z936,(R (R (R (R (zp true [13,21,55] [] 0 0 (by decide)) u56 56) u78 78) u86 86) u120 120),Z936,Z936⟩,⟨bk107.1.1.2.2.2.2,(zp false [24,53] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.1.2.2.2,(zp false [20,53,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z191,(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),Z191,Z191⟩,⟨Z1103,(zp true [19,31,41] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1996,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z1996,Z1996⟩,(R u126 (zu 53 1 [49,61,37] (by decide)) 126)⟩,⟨⟨Z381,(zp true [28,37] [32] 0 1 (by decide)),Z381,Z381⟩,⟨Z1316,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1316,Z1316⟩,⟨bk43.1.2.2.1.1,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z609,(zp true [7,37,59] [] 0 0 (by decide)),Z609,Z609⟩,⟨Z1536,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1536,Z1536⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 47 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z993,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨Z1875,(zp false [3,6,29] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.1.2.1.1,(zp false [24,53,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z249,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z249,Z249⟩,⟨(R u87 Z1178 87),(R (R (zp true [21,25,41] [] 0 0 (by decide)) u86 86) u90 90),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2048,(zp false [5,20,23] [] 0 0 (by decide)),Z2048,Z2048⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z402,(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),Z402,Z402⟩,⟨(R u28 Z1414 28),(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨bk107.1.2.1.2.2.1,(zp false [9,23,57] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R u126 (zu 61 1 [57,53,29] (by decide)) 126)⟩,⟨⟨Z688,(zp true [11,14,31] [] 0 0 (by decide)),Z688,Z688⟩,⟨(R u95 Z1610 95),(zp false [6,20] [40] 1 0 (by decide)),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,18,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 53 5 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u28 Z1009 28),(R (R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨bk109.1.1.2.1.1,(zp false [3,17,39] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(zu 51 1 [50,35,19] (by decide))⟩,⟨⟨Z300,(zp true [14,31] [32] 0 1 (by decide)),Z300,Z300⟩,⟨(R u95 (R u87 Z1194 87) 95),(R (R (R (zp true [21,47,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u95 (R u87 Z1194 87) 95),(R u95 (R u87 Z1194 87) 95)⟩,⟨Z2082,(zp false [5,29,33] [] 0 0 (by decide)),Z2082,Z2082⟩,(R u126 (zu 57 1 [61,49,41] (by decide)) 126)⟩,⟨⟨Z478,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z478,Z478⟩,⟨(R u28 Z1432 28),(zp true [31,41,62] [] 0 0 (by decide)),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩,⟨⟨Z809,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z809,Z809⟩,⟨(R u95 Z1654 95),(zp false [17,20] [40] 1 0 (by decide)),(R u95 Z1654 95),(R u95 Z1654 95)⟩,⟨bk49.1.1.2.1.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 35 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,47,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1772,(zp false [20,39] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨bk49.1.2.1.2.2.2,(zp false [20,23,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z175,(zb 62 5 (by decide)),Z175,Z175⟩,⟨(R Z1064 u23 23),(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1982,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z1982,Z1982⟩,bk113.2.2.1.2.2.1⟩,⟨⟨Z360,(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),Z360,Z360⟩,⟨Z1278,(R (R (R (zp true [25,37,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1278,Z1278⟩,⟨Z2177,(zp false [6,29,53] [] 0 0 (by decide)),Z2177,Z2177⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1510,(zp true [38,41,62] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk109.1.2.2.2.1,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 41 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z960,(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u90 90),Z960,Z960⟩,⟨Z1837,(zp false [29,51] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨bk113.1.2.2.1.2.2,(zp false [23,29,33] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [11,26] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1107,(zp true [19,35,59] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z2012,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z2012,Z2012⟩,(R (R (zl 54 0 [55,52,50,62,22] (by decide)) u23 23) u56 56)⟩,⟨⟨Z388,(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),Z388,Z388⟩,⟨(R u28 Z1321 28),(zp true [26,31,59] [] 0 0 (by decide)),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨bk107.1.2.2.2.2.1,(zp false [9,17,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R u126 bk109.2.2.2.1.2.1 126)⟩,⟨⟨(R Z616 u92 92),(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),(zp false [3,20] [40] 1 0 (by decide)),(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 13 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 47 5 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u28 Z997 28),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1880,(zp false [3,9,39] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨bk113.2.1.1.2.2.2,(zp false [29,33,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z263,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z263,Z263⟩,⟨(R u95 (R u87 Z1182 87) 95),(R (zp true [21,26,62] [] 0 0 (by decide)) u86 86),(R u95 (R u87 Z1182 87) 95),(R u95 (R u87 Z1182 87) 95)⟩,⟨Z2053,(zp false [5,20,39] [] 0 0 (by decide)),Z2053,Z2053⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z406,(zp true [38,41] [16] 1 0 (by decide)),Z406,Z406⟩,⟨(R u28 Z1418 28),(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨bk43.2.1.2.1.2.2,(zp false [9,29,33] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R (R u126 (zl 61 1 [60,63,57,53,29] (by decide)) 126) u128 128)⟩,⟨⟨(R Z695 u16 16),(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u95 Z1614 95),(zp false [9,23] [40] 1 0 (by decide)),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨Z2435,(zp false [17,20,39] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 9 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1021,(R (zp true [14,25,59] [] 0 0 (by decide)) u90 90),Z1021,Z1021⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(R (zl 51 1 [50,49,55,59,35] (by decide)) u120 120)⟩,⟨⟨Z328,(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120),Z328,Z328⟩,⟨Z1213,(R (zp true [25,26,37] [] 0 0 (by decide)) u90 90),Z1213,Z1213⟩,⟨Z2090,(zp false [5,29,54] [] 0 0 (by decide)),Z2090,Z2090⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z500,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z500,Z500⟩,⟨Z1466,(R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1466,Z1466⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(m.conC 0 (by decide))⟩,⟨⟨Z813,(zp true [11,28,41] [] 0 0 (by decide)),Z813,Z813⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [17,24] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,29,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 27 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 37 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z905,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z905,Z905⟩,⟨Z1780,(zp false [20,57] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨bk49.1.2.2.2.1,(zp false [20,24,57] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z183,(zp true [7,14] [32] 0 1 (by decide)),Z183,Z183⟩,⟨(R Z1093 u86 86),(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1987,(zp false [5,9,24] [] 0 0 (by decide)),Z1987,Z1987⟩,(m.sepC 53 (by decide))⟩,⟨⟨Z369,(zp true [26,31] [32] 0 1 (by decide)),Z369,Z369⟩,⟨(R Z1304 u90 90),(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2202,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z2202,Z2202⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨Z565,(zp true [7,31,38] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1521,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1521,Z1521⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 7 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 42 2 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R u87 Z969 87),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1856,(zp false [53,57] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨Z2575,(zp false [23,29,54] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [11,41] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1111,(zp true [19,41,59] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z2020,(zp false [5,17,23] [] 0 0 (by decide)),Z2020,Z2020⟩,(R u87 (zu 54 1 [52,38,22] (by decide)) 87)⟩,⟨⟨Z393,(zp true [31,37] [32] 0 1 (by decide)),Z393,Z393⟩,⟨Z1326,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1326,Z1326⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,20,23] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨bk45.1.1.1.2.1,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R u95 Z1602 95),(zp false [5,17] [46] 0 1 (by decide)),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u126 bk109.2.2.1.1.2 126),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,(zb 13 4 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 51 0 (by decide)),Z87,Z87⟩,⟨Z1001,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨Z1885,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z1885,Z1885⟩,⟨Z2648,(zp false [29,51,53] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z277,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z277,Z277⟩,⟨(R u87 Z1186 87),(R (zp true [21,35,62] [] 0 0 (by decide)) u86 86),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2060,(zp false [5,23,29] [] 0 0 (by decide)),Z2060,Z2060⟩,(zl 57 0 [56,59,49,41,25] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u28 Z1422 28),(zp true [31,35,37] [] 0 0 (by decide)),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨bk43.2.1.2.2.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R (R u126 (zl 61 1 [63,57,53,45,29] (by decide)) 126) u128 128)⟩,⟨⟨(R Z746 u16 16),(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u95 (R u87 Z1618 87) 95),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u95 (R u87 Z1618 87) 95),(R u95 (R u87 Z1618 87) 95)⟩,⟨(R Z2482 u128 128),(zp false [17,23,24] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨Z152,(zb 57 3 (by decide)),Z152,Z152⟩,⟨Z1028,(zp true [14,28,59] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1959,(zp false [3,29,33] [] 0 0 (by decide)),Z1959,Z1959⟩,(R (zl 51 1 [49,55,59,35,19] (by decide)) u120 120)⟩,⟨⟨(R u87 Z334 87),(R (R (zp true [19,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1223 u23 23) u56 56),(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R Z2099 u120 120),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,bk107.2.2.2.2.1.2⟩,⟨⟨(R Z509 u90 90),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u95 Z1493 95),(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨Z2294,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z2294,Z2294⟩,(m.conC 2 (by decide))⟩,⟨⟨Z823,(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z823,Z823⟩,⟨Z1731,(zp false [17,53] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.2.1.2.2,(zp false [18,20,29] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 28 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 37 5 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R (R Z930 u86 86) u90 90),(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨bk43.1.1.2.1.2.2,(zp false [23,29] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.2.1,(zp false [20,29,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z187,(zp true [7,31] [32] 0 1 (by decide)),Z187,Z187⟩,⟨Z1099,(R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1099,Z1099⟩,⟨Z1991,(zp false [5,9,53] [] 0 0 (by decide)),Z1991,Z1991⟩,(R (R (zl 53 0 [52,55,61,37,21] (by decide)) u56 56) u62 62)⟩,⟨⟨(R Z377 u16 16),(R (R (zp true [26,55] [32] 0 0 (by decide)) u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u28 Z1309 28),(R (R (R (zp true [25,47,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2206,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z2206,Z2206⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z593,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z593,Z593⟩,⟨Z1527,(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1527,Z1527⟩,⟨bk109.1.2.1.2.1,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 7 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 44 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z989,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨Z1863,(zp false [3,5,29] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk49.2.1.1.1.2.1,(zp false [23,53,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1115,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1115,Z1115⟩,⟨Z2043,(zp false [5,17,51] [] 0 0 (by decide)),Z2043,Z2043⟩,(R u87 (zu 54 1 [62,38,22] (by decide)) 87)⟩,⟨⟨Z397,(R (R (zp true [31,55] [16] 0 0 (by decide)) u56 56) u120 120),Z397,Z397⟩,⟨(R u95 Z1397 95),(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨bk107.2.1.1.1.2.2,(zp false [9,20,57] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(R u126 (zu 61 1 [60,57,53] (by decide)) 126)⟩,⟨⟨bk109.1.1.1.2.1,(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u95 (R u87 Z1606 87) 95),(zp false [5,29] [40] 1 0 (by decide)),(R u95 (R u87 Z1606 87) 95),(R u95 (R u87 Z1606 87) 95)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨Z113,(zb 51 5 (by decide)),Z113,Z113⟩,⟨Z1005,(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1005,Z1005⟩,⟨Z1889,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z1889,Z1889⟩,⟨(R Z2653 u56 56),(zp false [51,53,57] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R Z296 u86 86),(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78) u120 120),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u87 Z1190 87),(R (zp true [21,38,62] [] 0 0 (by decide)) u86 86),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2076,(zp false [5,23,57] [] 0 0 (by decide)),Z2076,Z2076⟩,(R u126 (zu 57 1 [56,61,41] (by decide)) 126)⟩,⟨⟨Z459,(R (R (zp true [55,59] [16] 1 0 (by decide)) u56 56) u120 120),Z459,Z459⟩,⟨(R u28 Z1426 28),(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R (zl 62 0 [60,58,54,46,30] (by decide)) u31 31)⟩,⟨⟨(R u95 Z753 95),(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),(R u95 Z753 95),(R u95 Z753 95)⟩,⟨(R u64 (R u28 Z1638 28) 64),(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),(R u64 (R u28 Z1638 28) 64),(R u64 (R u28 Z1638 28) 64)⟩,⟨(R Z2486 u128 128),(zp false [17,23,53] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨Z161,(m.conC 0 (by decide)),Z161,Z161⟩,⟨(R Z1037 u92 92),(zp true [14,31,59] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1967,(zp false [3,29,54] [] 0 0 (by decide)),Z1967,Z1967⟩,bk49.2.2.1.2.2.2⟩,⟨⟨Z344,(R (zp true [21,26] [16] 1 0 (by decide)) u86 86),Z344,Z344⟩,⟨(R u87 Z1232 87),(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,bk107.2.2.1.2.2.2⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [7,19,59] [] 0 0 (by decide)),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨Z1497,(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1497,Z1497⟩,⟨bk45.1.2.2.1.1,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(m.conC 5 (by decide))⟩,⟨⟨(R Z827 u78 78),(zp true [11,37,47] [] 0 0 (by decide)),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1749,(zp false [18,20] [40] 1 0 (by decide)),Z1749,Z1749⟩,⟨bk113.1.2.1.1.1,(zp false [18,29,39] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 33 3 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1768,(zp false [20,29] [40] 1 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.1.1.1.1,(zp false [20,23,29] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z166,(m.conC 6 (by decide)),Z166,Z166⟩,⟨Z1042,(zp true [14,41,47] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1976,(zp false [3,39,57] [] 0 0 (by decide)),Z1976,Z1976⟩,bk113.2.2.1.1.2.1⟩,⟨⟨Z356,(R (zp true [21,62] [32] 0 1 (by decide)) u86 86),Z356,Z356⟩,⟨Z1254,(R (zp true [25,31,59] [] 0 0 (by decide)) u90 90),Z1254,Z1254⟩,⟨Z2155,(zp false [6,24,29] [] 0 0 (by decide)),Z2155,Z2155⟩,(m.sepC 59 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (zp true [7,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u95 Z1503 95),(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u45 Z2312 45),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 38 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z957 u23 23),(R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u86 86),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨bk107.1.1.2.2.2.1,(zp false [24,57] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.1.2.2.1,(zp false [23,24,29] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z192,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z192,Z192⟩,⟨Z1104,(zp true [19,31,47] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1999,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z1999,Z1999⟩,(R (R (zl 53 1 [52,55,49,37,21] (by decide)) u86 86) u120 120)⟩,⟨⟨Z382,(zp true [28,41] [32] 0 1 (by decide)),Z382,Z382⟩,⟨(R u28 Z1318 28),(zp true [26,31,37] [] 0 0 (by decide)),(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨bk43.1.2.1.2.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1541 u62 62),(zp true [47,59,62] [] 0 0 (by decide)),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨bk45.2.2.1.1.1,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 47 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u28 Z994 28),(R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1876,(zp false [3,6,39] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.1.1.2.2.1,(zp false [29,33,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z258,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z258,Z258⟩,⟨(R u95 (R u87 Z1179 87) 95),(R (R (R (R (zp true [21,25,55] [] 0 0 (by decide)) u56 56) u86 86) u90 90) u120 120),(R u95 (R u87 Z1179 87) 95),(R u95 (R u87 Z1179 87) 95)⟩,⟨Z2049,(zp false [5,20,24] [] 0 0 (by decide)),Z2049,Z2049⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z403,(zp true [37,41] [16] 1 0 (by decide)),Z403,Z403⟩,⟨(R u28 Z1415 28),(zp true [28,35,59] [] 0 0 (by decide)),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨bk107.2.1.1.2.1.2,(zp false [9,24,29] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u126 (zu 61 1 [57,45,29] (by decide)) 126)⟩,⟨⟨(R Z692 u16 16),(zp true [11,14,41] [] 0 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u95 Z1611 95),(zp false [6,29] [46] 0 1 (by decide)),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,20,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 54 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1016,(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),Z1016,Z1016⟩,⟨bk109.1.1.2.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(zu 51 1 [49,59,19] (by decide))⟩,⟨⟨Z309,(zp true [14,37] [32] 0 1 (by decide)),Z309,Z309⟩,⟨(R u87 Z1197 87),(R (R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2084,(zp false [5,29,39] [] 0 0 (by decide)),Z2084,Z2084⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u90 90)⟩,⟨⟨Z483,(R (zp true [7,11,21] [] 0 0 (by decide)) u86 86),Z483,Z483⟩,⟨(R u28 Z1433 28),(R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨bk107.2.1.2.1.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩,⟨⟨Z810,(zp true [11,26,59] [] 0 0 (by decide)),Z810,Z810⟩,⟨(R u95 Z1659 95),(zp false [17,20] [46] 0 1 (by decide)),(R u95 Z1659 95),(R u95 Z1659 95)⟩,⟨bk49.1.2.1.1.1,(zp false [17,29,33] [] 0 0 (by decide)),bk49.1.2.1.1.1,bk49.1.2.1.1.1⟩,(zb 23 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 35 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,47,62] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1774,(zp false [20,51] [40] 1 0 (by decide)),Z1774,Z1774⟩,⟨bk49.1.2.2.1.1,(zp false [20,23,53] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z176,(zp true [7,11] [32] 0 1 (by decide)),Z176,Z176⟩,⟨(R Z1065 u23 23),(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1984,(zp false [5,9,17] [] 0 0 (by decide)),Z1984,Z1984⟩,bk113.2.1.2.2.2.2⟩,⟨⟨Z363,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),Z363,Z363⟩,⟨Z1279,(R (zp true [25,37,59] [] 0 0 (by decide)) u90 90),Z1279,Z1279⟩,⟨Z2178,(zp false [6,29,54] [] 0 0 (by decide)),Z2178,Z2178⟩,(R u64 (R u28 (zu 59 0 [57,63,27] (by decide)) 28) 64)⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,28,59] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1517,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1517,Z1517⟩,⟨bk109.2.1.1.1.1,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 41 3 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R Z962 u23 23),(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u90 90),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1849,(zp false [29,51] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.1.1.1,(zp false [23,29,39] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zp true [11,28] [32] 0 1 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1108,(R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1108,Z1108⟩,⟨Z2015,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z2015,Z2015⟩,(R (R (zl 54 0 [55,52,50,38,22] (by decide)) u23 23) u56 56)⟩,⟨⟨Z390,(zp true [31,35] [16] 1 0 (by decide)),Z390,Z390⟩,⟨(R u28 Z1322 28),(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨bk107.1.2.2.2.2.2,(zp false [9,17,53] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R u126 bk109.2.2.2.1.1 126)⟩,⟨⟨(R Z617 u92 92),(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u95 Z1599 95),(zp false [3,39] [40] 1 0 (by decide)),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨bk45.2.1.2.1.1,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 13 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 48 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u28 Z998 28),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1882,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z1882,Z1882⟩,⟨bk113.2.1.1.1.2.1,(zp false [29,39,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z267,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),Z267,Z267⟩,⟨(R u95 (R u87 Z1183 87) 95),(R (R (R (zp true [21,28,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u95 (R u87 Z1183 87) 95),(R u95 (R u87 Z1183 87) 95)⟩,⟨Z2054,(zp false [5,20,53] [] 0 0 (by decide)),Z2054,Z2054⟩,(m.sepC 57 (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u28 Z1419 28),(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨bk43.2.1.2.1.2.1,(zp false [9,29,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R (R u126 (zl 61 1 [60,63,57,45,29] (by decide)) 126) u128 128)⟩,⟨⟨Z696,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u120 120),Z696,Z696⟩,⟨(R u95 (R u87 Z1615 87) 95),(zp false [9,53] [40] 1 0 (by decide)),(R u95 (R u87 Z1615 87) 95),(R u95 (R u87 Z1615 87) 95)⟩,⟨(R Z2457 u16 16),(zp false [17,20,51] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 57 0 (by decide)),Z141,Z141⟩,⟨Z1022,(zp true [14,26,41] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1943,(zp false [3,23,29] [] 0 0 (by decide)),Z1943,Z1943⟩,(R (zl 51 1 [50,49,55,59,19] (by decide)) u120 120)⟩,⟨⟨(R u87 Z329 87),(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1215,(R (zp true [25,26,41] [] 0 0 (by decide)) u90 90),Z1215,Z1215⟩,⟨Z2093,(zp false [5,29,57] [] 0 0 (by decide)),Z2093,Z2093⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1473,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1473,Z1473⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 0 1 (by decide))⟩,⟨⟨Z820,(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z820,Z820⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [17,24] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,29,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 27 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 37 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z906,(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z906,Z906⟩,⟨Z1781,(zp false [23,24] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨bk49.1.2.2.1.2.2,(zp false [20,29,33] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z184,(R (zp true [7,25] [32] 0 1 (by decide)) u90 90),Z184,Z184⟩,⟨Z1096,(R (R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1096,Z1096⟩,⟨Z1988,(zp false [5,9,29] [] 0 0 (by decide)),Z1988,Z1988⟩,(R (R (zl 53 0 [52,55,49,61,37] (by decide)) u56 56) u62 62)⟩,⟨⟨Z372,(zp true [26,47] [16] 1 0 (by decide)),Z372,Z372⟩,⟨(R Z1305 u90 90),(R (R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2203,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z2203,Z2203⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨(R u28 Z573 28),(R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1522,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1522,Z1522⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 7 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 42 5 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z971,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z971,Z971⟩,⟨Z1858,(zp false [3,5,9] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk49.2.1.2.1.2.1,(zp false [23,29,57] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [11,47] [16] 1 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1112,(zp true [19,41,62] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z2021,(zp false [5,17,24] [] 0 0 (by decide)),Z2021,Z2021⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨Z394,(zp true [31,38] [16] 1 0 (by decide)),Z394,Z394⟩,⟨Z1327,(zp true [26,41,62] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,20,24] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,bk109.2.2.2.2.1⟩,⟨⟨bk45.1.1.1.1.2.2,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨(R u95 (R u87 Z1603 87) 95),(zp false [5,20] [40] 1 0 (by decide)),(R u95 (R u87 Z1603 87) 95),(R u95 (R u87 Z1603 87) 95)⟩,⟨bk109.2.1.2.2.1,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 51 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1002,(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1002,Z1002⟩,⟨Z1886,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z1886,Z1886⟩,⟨(R Z2650 u56 56),(zp false [29,51,54] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z286,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z286,Z286⟩,⟨(R u87 Z1187 87),(R (R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2062,(zp false [5,23,33] [] 0 0 (by decide)),Z2062,Z2062⟩,(R (zl 57 0 [59,61,49,41,25] (by decide)) u62 62)⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [41,62] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u28 Z1423 28),(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨bk43.2.1.2.2.2.2,(zp false [9,53,57] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u95 Z1621 95),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨Z2483,(zp false [17,23,29] [] 0 0 (by decide)),Z2483,Z2483⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 58 1 (by decide)),Z158,Z158⟩,⟨Z1031,(zp true [14,31,37] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1962,(zp false [3,29,39] [] 0 0 (by decide)),Z1962,Z1962⟩,(m.sepC 52 (by decide))⟩,⟨⟨Z335,(R (R (zp true [19,55] [32] 0 1 (by decide)) u56 56) u120 120),Z335,Z335⟩,⟨(R (R Z1224 u23 23) u56 56),(R (zp true [25,26,62] [] 0 0 (by decide)) u90 90),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R Z2100 u120 120),(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,bk107.2.2.2.1.2.2⟩,⟨⟨(R (R Z510 u78 78) u90 90),(zp true [7,14,31] [] 0 0 (by decide)),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u95 Z1494 95),(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(m.conC 3 (by decide))⟩,⟨⟨(R Z824 u78 78),(zp true [11,31,59] [] 0 0 (by decide)),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1742,(zp false [17,53] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨bk113.1.1.2.2.1,(zp false [18,23,29] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 38 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R (R Z931 u86 86) u90 90),(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨bk107.1.1.2.1.2.2,(zp false [23,53] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.1.1.2.2,(zp false [20,29,54] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z188,(zp true [7,37] [32] 0 1 (by decide)),Z188,Z188⟩,⟨Z1100,(R (R (zp true [19,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1100,Z1100⟩,⟨Z1993,(zp false [5,9,57] [] 0 0 (by decide)),Z1993,Z1993⟩,(R (zl 53 0 [52,49,61,37,21] (by decide)) u62 62)⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u28 Z1310 28),(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨Z596,(zp true [7,35,59] [] 0 0 (by decide)),Z596,Z596⟩,⟨Z1530,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1530,Z1530⟩,⟨bk109.1.2.1.1.2,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 8 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 44 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z990,(R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z990,Z990⟩,⟨Z1866,(zp false [3,5,33] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨bk113.2.1.2.1.2.2,(zp false [24,29,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [13,21] [16] 1 0 (by decide)) u78 78) u86 86),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u87 Z1175 87),(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2044,(zp false [5,17,53] [] 0 0 (by decide)),Z2044,Z2044⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120)⟩,⟨⟨Z398,(R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u120 120),Z398,Z398⟩,⟨Z1400,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1400,Z1400⟩,⟨bk107.2.1.1.2.1.1,(zp false [9,23,24] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R u126 (zu 61 1 [60,57,29] (by decide)) 126)⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u95 (R u87 Z1607 87) 95),(zp false [5,29] [46] 0 1 (by decide)),(R u95 (R u87 Z1607 87) 95),(R u95 (R u87 Z1607 87) 95)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 53 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u28 Z1006 28),(R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1890,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z1890,Z1890⟩,(R (zl 51 0 [49,55,59,35,19] (by decide)) u56 56)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u95 (R u87 Z1191 87) 95),(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),(R u95 (R u87 Z1191 87) 95),(R u95 (R u87 Z1191 87) 95)⟩,⟨Z2077,(zp false [5,24,29] [] 0 0 (by decide)),Z2077,Z2077⟩,(R u126 (zu 57 1 [59,61,49] (by decide)) 126)⟩,⟨⟨Z471,(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),Z471,Z471⟩,⟨(R u28 Z1427 28),(zp true [31,38,59] [] 0 0 (by decide)),(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨bk43.2.2.1.1.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R u95 (zu 62 1 [58,54,30] (by decide)) 95)⟩,⟨⟨(R u95 Z758 95),(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R u64 Z1640 64),(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,23,57] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨Z162,(zb 60 1 (by decide)),Z162,Z162⟩,⟨Z1038,(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1038,Z1038⟩,⟨Z1969,(zp false [3,33,39] [] 0 0 (by decide)),Z1969,Z1969⟩,bk49.2.2.1.2.2.1⟩,⟨⟨(R u87 Z346 87),(R (zp true [21,26] [32] 0 1 (by decide)) u86 86),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1233 87),(R (zp true [25,31,37] [] 0 0 (by decide)) u90 90),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [6,17,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk107.2.2.2.2.2.2⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,21,25] [] 0 0 (by decide)) u86 86) u90 90),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1498,(zp true [35,59,62] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 2 2 (by decide))⟩,⟨⟨(R Z829 u78 78),(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1752,(zp false [18,29] [46] 0 1 (by decide)),Z1752,Z1752⟩,⟨bk113.1.1.2.2.2.2,(zp false [18,29,51] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 33 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,41,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1769,(zp false [20,29] [46] 0 1 (by decide)),Z1769,Z1769⟩,⟨(R u113 Z2521 113),(zp false [20,23,33] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z167,(zb 62 2 (by decide)),Z167,Z167⟩,⟨Z1050,(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1050,Z1050⟩,⟨Z1979,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z1979,Z1979⟩,bk113.2.2.1.1.1⟩,⟨⟨Z357,(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),Z357,Z357⟩,⟨Z1255,(R (R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z1255,Z1255⟩,⟨Z2175,(zp false [6,29,39] [] 0 0 (by decide)),Z2175,Z2175⟩,(R u28 (zu 59 0 [58,57,27] (by decide)) 28)⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,26,31] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u95 Z1506 95),(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 41 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z958 u23 23),(R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u86 86),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨bk107.1.2.1.1.1,(zp false [24,57] [46] 0 1 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.1.2.2.2.2.1,(zp false [23,24,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z193,(zp true [11,14] [32] 0 1 (by decide)),Z193,Z193⟩,⟨Z1105,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1105,Z1105⟩,⟨Z2006,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),Z2006,Z2006⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z383,(zp true [28,47] [16] 1 0 (by decide)),Z383,Z383⟩,⟨(R u28 Z1319 28),(zp true [26,31,47] [] 0 0 (by decide)),(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨bk43.2.1.1.2.1.2,(zp false [9,17,23] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R (zl 60 0 [61,62,56,52,28] (by decide)) u62 62)⟩,⟨⟨(R Z614 u92 92),(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1545 u62 62),(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 47 2 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z995,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨Z1877,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z1877,Z1877⟩,⟨bk113.2.1.1.2.1,(zp false [29,33,51] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z261,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),Z261,Z261⟩,⟨(R u87 Z1180 87),(R (R (zp true [21,25,62] [] 0 0 (by decide)) u86 86) u90 90),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2050,(zp false [5,20,29] [] 0 0 (by decide)),Z2050,Z2050⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z404,(zp true [37,41] [32] 0 1 (by decide)),Z404,Z404⟩,⟨(R u28 Z1416 28),(zp true [28,38,41] [] 0 0 (by decide)),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u107 Z2241 107),(zp false [9,24,53] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 (zu 61 1 [53,45,29] (by decide)) 126)⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u95 (R u87 Z1612 87) 95),(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),(R u95 (R u87 Z1612 87) 95),(R u95 (R u87 Z1612 87) 95)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,20,24] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(m.conC 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1018,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1018,Z1018⟩,⟨bk109.1.1.2.1.2,(zp false [3,18,39] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(zu 51 1 [49,35,19] (by decide))⟩,⟨⟨(R Z321 u23 23),(zp true [14,41] [32] 0 1 (by decide)),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1201,(R (R (R (zp true [21,55,62] [] 0 0 (by decide)) u56 56) u86 86) u120 120),Z1201,Z1201⟩,⟨Z2086,(zp false [5,29,51] [] 0 0 (by decide)),Z2086,Z2086⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z484,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),Z484,Z484⟩,⟨(R u28 Z1437 28),(zp true [31,47,59] [] 0 0 (by decide)),(R u28 Z1437 28),(R u28 Z1437 28)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩,⟨⟨Z811,(zp true [11,28,35] [] 0 0 (by decide)),Z811,Z811⟩,⟨Z1665,(zp false [17,23] [40] 1 0 (by decide)),Z1665,Z1665⟩,⟨(R u49 Z2505 49),(zp false [17,29,39] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 24 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 35 2 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z883,(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z883,Z883⟩,⟨Z1778,(zp false [20,53] [40] 1 0 (by decide)),Z1778,Z1778⟩,⟨bk49.1.2.1.2.2.1,(zp false [20,23,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z178,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),Z178,Z178⟩,⟨(R Z1068 u23 23),(R (R (R (zp true [19,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1985,(zp false [5,9,20] [] 0 0 (by decide)),Z1985,Z1985⟩,bk113.2.1.2.2.2.1⟩,⟨⟨Z365,(R (R (R (zp true [25,55] [16] 1 0 (by decide)) u56 56) u90 90) u120 120),Z365,Z365⟩,⟨(R Z1301 u90 90),(R (zp true [25,38,41] [] 0 0 (by decide)) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2200,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z2200,Z2200⟩,(R u28 (zu 59 0 [57,51,27] (by decide)) 28)⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,31,35] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1519,(zp true [38,47,59] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk109.1.2.2.1.2,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 6 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 41 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u87 Z967 87),(R (R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u56 56) u78 78) u90 90) u120 120),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1850,(zp false [29,53] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨bk113.1.2.2.2.2.2,(zp false [23,29,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.1,(zp true [11,37] [32] 0 1 (by decide)),bk1.2.2.1.2.2.1,bk1.2.2.1.2.2.1⟩,⟨Z1109,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1109,Z1109⟩,⟨Z2017,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),Z2017,Z2017⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨Z391,(zp true [31,35] [32] 0 1 (by decide)),Z391,Z391⟩,⟨(R u28 Z1323 28),(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,17,57] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u126 bk109.2.2.1.2.2.2 126)⟩,⟨⟨Z618,(R (R (zp true [11,13,21] [] 0 0 (by decide)) u78 78) u86 86),Z618,Z618⟩,⟨(R u95 (R u87 Z1600 87) 95),(zp false [5,9] [40] 1 0 (by decide)),(R u95 (R u87 Z1600 87) 95),(R u95 (R u87 Z1600 87) 95)⟩,⟨bk109.2.2.1.1.1,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 13 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 48 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z999,(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z999,Z999⟩,⟨Z1883,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),Z1883,Z1883⟩,⟨Z2626,(zp false [29,39,53] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z270,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),Z270,Z270⟩,⟨(R u87 Z1184 87),(R (R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2056,(zp false [5,20,57] [] 0 0 (by decide)),Z2056,Z2056⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨Z429,(zp true [41,47] [32] 0 1 (by decide)),Z429,Z429⟩,⟨(R u28 Z1420 28),(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨bk43.2.1.2.2.1.1,(zp false [9,29,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R (R u126 (zl 61 1 [60,63,53,45,29] (by decide)) 126) u128 128)⟩,⟨⟨(R Z697 u16 16),(R (R (zp true [11,21,25] [] 0 0 (by decide)) u86 86) u90 90),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u95 (R u87 Z1616 87) 95),(zp false [9,53] [46] 0 1 (by decide)),(R u95 (R u87 Z1616 87) 95),(R u95 (R u87 Z1616 87) 95)⟩,⟨Z2476,(zp false [17,20,53] [] 0 0 (by decide)),Z2476,Z2476⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨Z146,(zb 57 1 (by decide)),Z146,Z146⟩,⟨Z1025,(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1025,Z1025⟩,⟨Z1955,(zp false [3,23,39] [] 0 0 (by decide)),Z1955,Z1955⟩,(R (zl 51 1 [50,49,55,35,19] (by decide)) u120 120)⟩,⟨⟨(R u87 Z332 87),(zp true [14,62] [32] 0 1 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1218,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z1218,Z1218⟩,⟨(R Z2096 u120 120),(zp false [5,53,57] [] 0 0 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(zl 58 0 [59,56,62,50,26] (by decide))⟩,⟨⟨(R Z507 u78 78),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1489 u31 31),(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(m.conC 1 (by decide))⟩,⟨⟨Z821,(zp true [11,31,35] [] 0 0 (by decide)),Z821,Z821⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [17,29] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 28 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 37 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z907,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u90 90),Z907,Z907⟩,⟨Z1782,(zp false [23,29] [40] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk49.1.2.2.1.2.1,(zp false [20,29,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z185,(zp true [7,28] [32] 0 1 (by decide)),Z185,Z185⟩,⟨Z1097,(R (zp true [19,25,59] [] 0 0 (by decide)) u90 90),Z1097,Z1097⟩,⟨Z1989,(zp false [5,9,33] [] 0 0 (by decide)),Z1989,Z1989⟩,(R (R (zl 53 0 [52,55,49,61,21] (by decide)) u56 56) u62 62)⟩,⟨⟨(R Z374 u16 16),(R (R (zp true [26,55] [16] 0 0 (by decide)) u56 56) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1306,(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),Z1306,Z1306⟩,⟨Z2204,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z2204,Z2204⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨(R u28 Z579 28),(zp true [7,31,59] [] 0 0 (by decide)),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1524,(zp true [41,47,59] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk109.1.2.2.1.1,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 7 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 44 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u87 Z980 87),(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1859,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1859,Z1859⟩,⟨bk49.2.1.1.2.2.2,(zp false [23,33,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1113,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1113,Z1113⟩,⟨Z2032,(zp false [5,17,29] [] 0 0 (by decide)),Z2032,Z2032⟩,(R u87 (zu 54 1 [50,62,22] (by decide)) 87)⟩,⟨⟨Z395,(zp true [31,41] [32] 0 1 (by decide)),Z395,Z395⟩,⟨Z1360,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1360,Z1360⟩,⟨bk107.1.2.2.1.2.2,(zp false [9,20,29] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,bk109.2.2.1.2.2.1⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u95 Z1604 95),(zp false [5,20] [46] 0 1 (by decide)),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 51 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u28 Z1003 28),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1887,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z1887,Z1887⟩,⟨(R Z2651 u56 56),(zp false [29,51,57] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u95 (R u87 Z1188 87) 95),(R (zp true [21,37,62] [] 0 0 (by decide)) u86 86),(R u95 (R u87 Z1188 87) 95),(R u95 (R u87 Z1188 87) 95)⟩,⟨Z2064,(zp false [5,23,51] [] 0 0 (by decide)),Z2064,Z2064⟩,(R u126 (zu 57 1 [56,59,61] (by decide)) 126)⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u28 Z1424 28),(zp true [31,35,59] [] 0 0 (by decide)),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R u64 (zu 62 0 [63,60,54] (by decide)) 64)⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1625,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z1625,Z1625⟩,⟨(R Z2484 u128 128),(zp false [17,23,39] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨Z159,(m.conC 2 (by decide)),Z159,Z159⟩,⟨Z1034,(zp true [14,31,41] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1965,(zp false [3,29,51] [] 0 0 (by decide)),Z1965,Z1965⟩,bk49.2.2.1.1.2.2⟩,⟨⟨(R u87 Z336 87),(R (R (zp true [21,25] [16] 1 0 (by decide)) u86 86) u90 90),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1226 u23 23) u56 56),(R (zp true [25,28,31] [] 0 0 (by decide)) u90 90),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R Z2101 u120 120),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,bk107.2.2.2.1.2.1⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u95 Z1495 95),(zp true [35,47,59] [] 0 0 (by decide)),(R u95 Z1495 95),(R u95 Z1495 95)⟩,⟨bk45.1.2.2.2.1,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 0 4 (by decide))⟩,⟨⟨(R Z825 u78 78),(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1746,(zp false [17,57] [40] 1 0 (by decide)),Z1746,Z1746⟩,⟨bk113.1.1.2.1.2.1,(zp false [18,23,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 29 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 38 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R Z932 u86 86),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨bk107.1.1.2.2.1.2,(zp false [23,57] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.2.1.1,(zp false [20,33,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z189,(zp true [7,47] [32] 0 1 (by decide)),Z189,Z189⟩,⟨Z1101,(zp true [19,31,37] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1994,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z1994,Z1994⟩,(R (R (zl 53 0 [55,49,61,37,21] (by decide)) u56 56) u62 62)⟩,⟨⟨(R Z379 u16 16),(zp true [28,31] [32] 0 1 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u28 Z1311 28),(R (R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u90 90) u120 120),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z602,(zp true [7,37,47] [] 0 0 (by decide)),Z602,Z602⟩,⟨Z1531,(zp true [41,59,62] [] 0 0 (by decide)),Z1531,Z1531⟩,⟨bk109.2.1.2.1.1,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 8 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 44 5 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u28 Z991 28),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1869,(zp false [3,5,39] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨bk113.2.1.2.2.1,(zp false [24,29,51] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [13,21] [32] 0 1 (by decide)) u78 78) u86 86),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u95 (R u87 Z1176 87) 95),(R (R (zp true [21,25,31] [] 0 0 (by decide)) u86 86) u90 90),(R u95 (R u87 Z1176 87) 95),(R u95 (R u87 Z1176 87) 95)⟩,⟨Z2046,(zp false [5,17,57] [] 0 0 (by decide)),Z2046,Z2046⟩,bk49.2.2.2.1.2.2⟩,⟨⟨Z399,(R (R (zp true [31,55] [32] 0 0 (by decide)) u56 56) u120 120),Z399,Z399⟩,⟨(R u95 Z1403 95),(R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨bk107.2.1.1.1.2.1,(zp false [9,23,29] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(R u126 (zu 61 1 [60,53,29] (by decide)) 126)⟩,⟨⟨bk109.1.1.1.1.1,(zp true [11,14,26] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u95 Z1608 95),(zp false [5,57] [40] 1 0 (by decide)),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,18,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 53 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u28 Z1007 28),(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨bk45.1.1.2.2.1,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(zu 51 1 [50,59,35] (by decide))⟩,⟨⟨(R (R Z298 u78 78) u86 86),(zp true [14,28] [16] 1 0 (by decide)),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u95 (R u87 Z1192 87) 95),(R (R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),(R u95 (R u87 Z1192 87) 95),(R u95 (R u87 Z1192 87) 95)⟩,⟨Z2079,(zp false [5,24,53] [] 0 0 (by decide)),Z2079,Z2079⟩,(R u126 (zu 57 1 [59,61,41] (by decide)) 126)⟩,⟨⟨Z472,(R (R (zp true [55,62] [16] 1 0 (by decide)) u56 56) u120 120),Z472,Z472⟩,⟨(R u28 Z1429 28),(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨Z772,(R (R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u90 90) u120 120),Z772,Z772⟩,⟨(R u64 (R u28 Z1643 28) 64),(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),(R u64 (R u28 Z1643 28) 64),(R u64 (R u28 Z1643 28) 64)⟩,⟨bk49.1.1.1.2.1,(zp false [17,24,29] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨Z163,(m.conC 1 (by decide)),Z163,Z163⟩,⟨(R Z1039 u92 92),(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1972,(zp false [3,39,51] [] 0 0 (by decide)),Z1972,Z1972⟩,bk49.2.2.1.2.1⟩,⟨⟨Z348,(R (R (R (zp true [21,55] [16] 1 0 (by decide)) u56 56) u86 86) u120 120),Z348,Z348⟩,⟨(R u87 Z1235 87),(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [6,18,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,bk107.2.2.2.2.2.1⟩,⟨⟨bk43.1.1.1.1.2.1,(R (R (R (zp true [7,21,55] [] 0 0 (by decide)) u56 56) u86 86) u120 120),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1499,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1499,Z1499⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 2 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,37,59] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1754,(zp false [20,23] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.2.2.2.1,(zp false [18,29,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 33 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
